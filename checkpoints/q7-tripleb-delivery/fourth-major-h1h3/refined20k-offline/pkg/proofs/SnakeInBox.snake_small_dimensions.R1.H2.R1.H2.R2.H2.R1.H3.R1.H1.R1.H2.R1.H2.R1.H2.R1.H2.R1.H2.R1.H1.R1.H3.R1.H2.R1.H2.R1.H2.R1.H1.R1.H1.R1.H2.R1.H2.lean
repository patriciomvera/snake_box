import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c698c7)) (.fork (leaf 0x10ea1b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762dc59833) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b452825) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1be35c4f85f)) (.fork (leaf 0x10e195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1ef)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f636c6589b)) (.fork (leaf 0x10d18f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2f45682d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc39867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x117197) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021f43685d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc78881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb5d64234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x16e27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c4568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4d893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a232462889)) (.fork (leaf 0x10a16d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15a2744680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde13c1780f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622b4558a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1be35c678c7)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xf61cc35863)) (.fork (leaf 0x1722d44c839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x20220438841) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb9d6c236)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b43584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x103133) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4b88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x15226444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda19416825)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc728e3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61dc39833) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10115f) (leaf 0x20238440861)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e460881)) (.fork (leaf 0x16e2d459893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xb7d68236)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1d439863) (leaf 0x123816))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1121a1) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c456831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11a804)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43b859) (leaf 0x128820))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x112a23)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c668cb)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744a815) (leaf 0x133836))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2ec5589b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x5602c)) (.fork (leaf 0x1e62d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xbcd722e2)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1181ef)) (.fork (leaf 0x1822844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x11718f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b62744d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422644b889) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021fc3d877) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f478881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d895) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xb6d66234)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc32855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1131a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c434831) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x109145) (leaf 0x10ea1b)) (.fork (leaf 0x1622b454831) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b45582d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x12622c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x4e01c)) (.fork (leaf 0x1762d459833) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x13a844))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xbbd702de)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a473869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619431843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1762744d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1722644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1da394668c5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1cc29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde1ac33863)) (.fork (leaf 0x1722d454839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xb8d6a236)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1962ac45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14620c11803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c71863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746689d)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x20230440841)) (.fork (leaf 0x1822e45b839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c17b) (leaf 0x12a824))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b448831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb4d62234)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e27c4780f) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469893)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2b45582d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1b235c6a8d3)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3646b897)) (.fork (leaf 0x18624c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10714b) (leaf 0x5a034)) (.fork (leaf 0x1762dc59893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xbdd742e6)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13224444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fe37c6789f)) (.fork (leaf 0x111195) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x114a27)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x11218f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d2394718c5)) (.fork (leaf 0x13225c4a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc29833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629c51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fa3746689d)) (.fork (leaf 0x13625c49883) (leaf 0x132834))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45b839) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc60881)) (.fork (leaf 0x10e1b1) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xb6565234)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a473869)) (.fork (leaf 0x17e2844f81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1111a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1021c434851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc5a899) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x102145) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b232462889)) (.fork (leaf 0x10c16d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f89d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1181d9)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc59897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c678c7)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16a2744c895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a839) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xba56d236)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b633c6588b)) (.fork (leaf 0x108a0f) (leaf 0x122894))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15a29416825)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1ee3cc738e3)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea39471865)) (.fork (leaf 0x1422644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x124898))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10615f) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x1422744a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xb8569236)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374668c5)) (.fork (leaf 0xf61d439853) (leaf 0x123896))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea35469855)) (.fork (leaf 0x104a07) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c456891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c718a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb4561234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63746d89b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e31c4784f)) (.fork (leaf 0xe618c29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235c69897)) (.fork (leaf 0x14624c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x5702e)) (.fork (leaf 0x1762dc598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xbd5732e4)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0x19224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x73066)) (.fork (leaf 0x1e62dc59833) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x10613d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1d239c728e3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae33c63847)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215429845) (leaf 0x19222424809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22c454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da39471865)) (.fork (leaf 0x1722644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61dc39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021fc3d85f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e478881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17a2744d895) (leaf 0x139842))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11b806)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2d452895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ea1d439865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619430))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc3a873) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x102159) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc5a839) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea354698c5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c456891) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11562326a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12581a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14622c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xbc5712e0)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xde1ac3184b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2e45a895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134838))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c436869) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0xf61cc3583b) (leaf 0x129822))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d81b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb155b2b4)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d232463889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233448851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b22644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1ea3946a8c5)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45a899) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422744681d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb956b236)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce38c51863)) (.fork (leaf 0x114197) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43d83d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb5563234)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f636c6989b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b44682d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1ba36c6a8d3)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c63897)) (.fork (leaf 0x18628c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5b036)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11d80a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8c190827c87573e747d64301860237ca1c0c3011be10dee1808dee86f30c046f64377860237aa15bc2b71a0d0dd615b8d0486e70adc6814371856e34021b7c2b719fd0aee15d8cf886d30aec67b4367857633d21b2c2bb19e50d5e15d8cf0857f0afc66d4355857e33621a7c2bf19ad0d2e15f8cd4868b0afc66943378016332a19ac2ed18e50cce1768c7086630bb4637432f85da31b2196c2c118a10b961728c40864f0b9461f42e785ce30ca178c2e718610af661182f1057a3052192c2f118210c76579859c86372bbc2bf42e195e20b82167caed059d0596576816482c32bb40b040a195e20282024caed00910c5e4a28bbb12910c564b68942862318fc3208b16860f2c144038a0513790c0e08e8af68603379c0008de885ff33743408cde85fb1d3c3a887530eaa0a2445588ad162d0bee0e88afa85df0a6457d42e9811a022216ccc4918960b0e2bc8afc857f333c1518cd0857733b4677817f95f605fa15cccdd1696337a15bccfb055233f2083ccbb197232345a28c8e81f3328c07c8ca48017002c65a8ca3194a0ad400582eb05da32d40838c6318e6321400582ed058232d40838cb7193632746468c8f190231c417d8c60856b31dc5a18c78820f32946518c591672316a005c2fd020e0bb463a82eb18ce0ba462b82e5188e0ae415b82bb057e0b0c15a800b1f563ea45eb400b80162f9215ac2b517e50b0e1618bfc857f0afc60542bb8576306a15bc2b718550ae616c8c38820f0bb417582c105ca0b9c6448c8b18ee31e46398c6318ca316462d8c53188230cc08382bd0572304c60a8c0f1806053c60041079846307460f810705dd0bf617682eb0582327c6508c8d191e0be46428c7318ca0bee6288c49166a312a17ccc8f191a31dc59f8c7885e30bc45ff828b18010bc615c8c0285df185457b42ed98d20a9463542eb85820ba462a42c185d60bb416082bd057230946138c1f182630546078c03029a3002176c2e718690bae1728c4285d30ba417382d9186d0ba61728c4485cf30b40018c2e85cb30ec1478c3c85b30adc1608c28856f0aec15b8c1885770afc15d8c08857f0b0c15f8bfa85870b0c16c8fa91f4e2f5216cc00b17c50b0e15a8bf085830adc15e8c16856f0aec15b8c0685770afc15d8bf8857f0afc1608fa71f4a2f4a160c00b17c10afe15a8bee857b0adc15c8c04856f0aec15b8bf685770aec15e8fa51f462f4215ec00b17bd0aee15a8bec85730adc5fa82b905763e847cf8bcc8577002c5ed42b9856a2fa215bc2b705723e8c7d08bce8573002c5ee42b797d60ad65788be680172bb45ec400980122de400542b380122ddc00542b180122dd400542ad80122dcc00542ab80122da4005400780122d740054005800a2c9c00342a9800a2c9400342a5800a2c8c0034003800a2c84003400180022c7c00142a380022c74001428f80022c6c001428b80022c64001428995e62bbc589428595e22bb4588428395de2bcc587427d95da2bc4586427b80162bac004427580162b9c004426f80162b94004425980162b8c004424380162b84004423f95ba002a11dcad7001508de55f800a84672aec005422f9496002a116ca49001508ae4c3800a8453261400542279076001a111c839000d087641b8006843320d400342179066001a10ac831000d084e4178006841f20b4003420d9056001a105c829000d08263f88002840f1fa400142058fca002a0f9c7e3001507be3f0800a83cb1f7c00541e18fba002a0e9c6a9000d073e3538006839b1a9400341c58d46001a0e0c6a1000d06ee34f8006836f1a7400341b58d36001a0d9c699000d06be34b8006835719a400141a18cc6000a0cec6610005066e32d8002833316d400341978b66001a0cac5b1000d064e2d78006832316b4003418f8b56001a0c6c5a9000d062e2d280068313158c00141878aae001a0c2c555000d060e2a9800683031544003417d8a9e001a0b7c54d000d05ae2a5800682cf152400341638a8e001a0adc51b0005056628b800282ab145400141538a26000a0a7c5110005053628780028297001c28280048293001c2818004826f000c27f8000826b000c27e80008267000c27d80008263000c27c8000822b000c27b80008223000c27a8000821b13ac004410b89d20022084c4bb001103f625b800881f7114400440e1889e002205fc44d001102f6178800481770bb400240b985d6001205bc2e9000902d6173800481670b9400240b185860002057c2c1000102b615f800081570af400040a985760002052c2b90001028e15a8008813f0acc004409585620022049c19d0009022e0cd8004810f06640024085832e0012041c193000902060c8800480ff0634002407d8316001203dc14f000101e60a5800080eb02fc0024073817a0012038c0b9000901be05a800480db02cc002406b81620012034c0870001019e041800080b30204000405380fa0002027c075000901360398004808f01c4002404380de001201ac06d000900ce0358004806301a4002402f80ce0012016c035000100ae0198000805300bc0004027805a0002012c02b0001008e0028029000d00860028027000d007e0028025000d00760028023000d00660028021000d005e002801f000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xe2e1c58500859b2c0c1a8849b059a0ce223cce7f11c23a02227c6530caa2c5a226c6db0dae2c5a221c6d90dbe2c5a021caa9085a2bfa01dc845050500e6422894480372c2400d803b00722bd426140279ed63db426b8a81160500963af8759162d006e01380250086006c2518120803700ec01c8af51612006c4c0829c8037009c012804300362bec283436b925a249c144429d92b20daa0e6cafb0816110c08bcb4d03ad029e3b08b16807700a401d8b0b15f6144201ecd431ab100ee01d8af900521134023803b0086009c012803915ea00f42518117014e13d457f8121053a165c0e6429d807a009c01c8117008e00ec0218025094613d457f812115f2113c3ec8478839b2bfc57d8af9039a131405084ad053a14220e6c7b70f8a099c14c87d90399029e01380250086128c08b812100722bd401d8af9008e00f400184f515fe029c3db87c504ce1f6423c41cd8bd2179c0e68b810c5511e657f8027004a010c25181170242000c145859708f1029e57a8959091e029c2cb8aa912f62442090c12115ed045e08b802916162bec584850e8a2b2c241c884390a01144e47a8b0286c70dfc1b145119612143e1c8850d88761402285c9151716244a27ec7fb0512163c48544d18b8a252a25eca970979065657a8195032217e208bc03b15f200a422684fd008e00ec0218027004a00e401e84a315f6000c145811709a2141a284cafb03b62d3c20444d195f22bd426887bd15f9134657f859715522bec26884c5014212b43a2829d0e0e098a268c98109a102860508af889a32bfc2cb84d10fb214220cdc19d0335142657f8aa9041e24444858289103a066425c87468a0f2bdc14c8122822f13f457f86ff00722bd401d8af90f6e011c01e8003004a2aa428489810b7a1f342cb85070e8205fc0ed81170c4e18bc144820e8a132bec2518043004a009c57b81230531141e57f8af9098a02843a445058d5a140e33a866a88272c242098b6b082d06ee5848439037514062098b08855b3d541568f56896f256425b44ff96aa0992226c44d161113f6023802509e913ee149849289f321044a544f79e4a3c9c50a8a17051113462688b0889eb2bec0bd81d708762c22279c12315ed13c62df8af6823b2bdc59b811c813b02742cc8af689df39ec748447992da11e2275cee905563baa239cf7708e5128e2518b0889d32bdc14c811c8947128c58584cf00522bec2518b0b08760e4420944e796ce122226fc74b15fd12fe1c284828947009402384a315f60a7457d81db08122d3a251c4bf004e006c012804312f6128a25fcb090516000c0138025008e010c00d84a315f6166423c84d1052512de2df88411295128e57d8af7023a0a62158c2b11f0111ce1588f7e86d713542df8948821f137c581401b9612043c00d803915ea130a1b1c4950915073e10c822310bd044e1668112839b179c2f4862683770df42094113901e2c12086caf90d8e06ec362410b839e2be200dc01b1611029e0c98472814307340e086c2803700a401d8af9004a011c01c8af5021e044c2cc84b71616128c4ac898115f600f4085829d097e139c08781130b322604085800d002e0284053801b06d604341b1447388e60a22273c87910e6218a262c4c515f1042e0128047021e044c00680170b320284053801b06d6260420484dd02160d8a25bc28b13022bec2cc84d105260a7425b817f03ae10ea265caa5099513962dc8566839f073c0e286c2859f2d7c582880f059d043e57b810f008e009457d81db08122d3a239c473043a217a270c5cb159a252226fc33f16be0d02239c19308e5137657d84410811136e79283e31e4d135e7b5849f1ed9134657d84090875132e412890a899321845db885e897724a458b42b19ef60ac47be447995fe2aa423c8911041e12ea227c44f15e912fe25f8af6896f2bfc55484b6898b06bc0d986c2898713544ac8841095113064498a2b10c512fe3108b8d0c4512f65518b16897712e420f8747036a066414444b98e0a1c0c141448f891e2bd225bc74112161c14381881d050512be4208456892707e4131419b83361b12227c95909261edc22741db83b62bea256caff0e962e9c3a144a98b7e25dc4a344a3945e28dc5828385082912664488893162d124e57a826706061f14247c5fb171a17e223cc81d121511d60cb828887730edc5af83b8889b28dc2268b6d082911ce10b828888d705ec21d81dc88d3220c5db8880889b28bc51b844d1609117e57c86c310c607341f4445d901629ec4dc44598e0a17142b3445792da253222acaff0dfe2a9c3a0409d813a166c57f4453853209aa228c4851615113e57a89590b9617ea226c37d0831112e14483e9102e2222224c0910af62c0a21bcb0507660eec04283df050910b657d817b08760bea107c90b041e244220fcaff15521d0220ec17b07991046410890a881f09ac5ac8266881b244c5da8910881728f4204c1d515f5101e5618a79146a2b62202c009158e28ec54f8ade88072c2c53b8a9307ed100657e889111261c6c3918a7914ee2c5c3b383ff8eca0fa21fec7bb0f7e2c5a1fcc885176622221fbcb0b14d50fbe4cc899b05050fa644a888f05110f66267820104c50f26296889510c90f1e2578ab715fd0f1648c891b05110f0625584ad0e8d0efe093812905090e2e1c5899716090ef65548afe875b) (ReplayFast.packedGroup 6 0x34320e8c32f03a20b6419382f1064a15fa311c68315f914c6298804515e913f67a5843d1e99126e2cb8af7013a163c24d4207840e13f20a8c2a302ea0542310c0011092207c3fc438385460e0c0ab815081130a3c061809b0111140e151850289af2c141f084d688b30a3c22c42e7961629f44c98a68839f086411182e7039d048e57b804d0066048a30fc94517262532245cafd0e462e14390419f85520f840b981df02ba067a242cb0b09162d64242419b83362be208ec11d02410ee61dc8b0481830a94060448989122c2a240c481161518762458b0a8c331d2457f46178e8a2bfa30ac71f15f9184e38e8afc8c231c8c57e460f8e8e2bfa306c74315fd001e00387e68c171b3457c433b86762c0a304c0010ff1181e4dd8b0489c70acc27140ef81de2bd22fdc5fb15e917e62fc8af48bfb17f457a45b7854a16da302c8ef160510164ba8404863b027418e42c580020b12301c8f116050ece1d98b048c030a8c0a8433986722c0a19ec33d16050cfe19f8b0286870d0c581434186822c0a2ffc2a90d5503a60748af481e703cc57a40eb81d62bd2076c0ed15e903c60788af4806f0a2c01b41d783ae2bea179c00505e50eee1dd8b04876f0edc58243b5876a2c120e4c1c915f1070e0e18af880ef000c03b41c7838e2be220dc41b1611105620a8b08883310645844417882e2c222fbc2a30cd508e611c8afe847b08f457f45f5937a2c122f9c9bf160917c63648af88bdf1b0c57c45ed8d962be22f4c6c515f1179e4e08b048bcb0acc56c45d594d62c2a2e6ca671615171e38d8afc8b8726dc58245bd94e22c2a2ddca6d161516e65348b0a8237046c57b411982322bda241c483161516ae3138af68acf0a3c2b345358c422bda276c62915ed0fae3118af687cb0024276434f87ca0fac58a42e797722192022c0450a6a2be215ac34f056a330c6628cbb1972041c2d582b51986041c65c8cbb198a18dc57b8ca51952324c1738c7701aa31e22d5caf5025e2bdc6518ca919260b9c198cc770bba31e215ac5ab0662329465182b50662328c2dd85ab0b720b9c64a8c7b065e074416c832705e215fc1928c0d1656303a2ddc331194616ac57a8c8f192616e417342b5991a324c15a82e68b7331dc0648c788b6b3aa41b58eaa8b670bd417b827c8b632bec0ba82fa8b5f250c5dc89488a3f2c2420d841915a6147a22ec45d160911ae4bb88411111013e1c4827c806b013c01a846a823f047c57b457f8afe3082198c3311959009e0138f708b5b009c7b745ab866232ba16cc2d9189907460e88c5c8b532bf42ba85a795fa1d4c38f45a59b1e1d5c6c845a395fa1d4433c87228b3f3aa448e8eaa8073256401c8945108e0a0a2cec0050509166e6e682971b9516666ce8d9f1b1e36446c18b5b1af5160672b88971cb1156e3a08afe8a7b2bd40758b3b01d1147e4268942866f05ec1ea406580ca14f457b433387d2156c14441d983b22bea196c2970f9a2bec57b844700c60bea18fc17715f50be653c8a77162d0bb657f8597083d0a7e2948860852f0a5c14f8aff0fb22bda175c27304c90b06101820104f90afe2cb862085770d3448e8b0285730a2c28f407b9612106c20b802b00f50ade57e872317321c7a07cc3d5079a02dc41382e080f701ec057827c81eb2bfc34487510e89035e72b831f1cb1002e15c8581056e0aec1728ceb057e0ccc196800b05820bac1768ccb1972333463b82f901ea31e463b8cbb1972312462580d70bca2bd207acc5118ca03e463c8c77197632e462c8c5b01ea181c57b40f998e631846388c87193603e4658432d865a320419b8107192d0cce19b81070666326c659800b199916066848d128573349c69285811a2a0ae468b458185ca339c1b4837506ab342468842e586aa16041988cb305ca0ccc64e458199920cc46568ca3194a331c65d8b4719710cc61728c99192e0be4173c2bd18f90b9615e832d19050af619885810b320b94173857f0579166616c8c4e8b03074462f457f8afe2bdc60e853d183d15fe60e8065183d15f66ec80071bb515ee70980051c2915e6710884d1c4515a676f89731db9125e24b8b051e8628c47a044979e8210a47a14027804e3db42a18f6a804f2c140138f6d092e3daa013c027161515967c682b31f1d0cd67ca80091f2d0cce1968c87066a07441758c62865b0ccc2b282d9065915960e88c6085b3312457e8c4b05b2112457a45639c0a209c7034235846a2bfa2b0c2831092250a2afcafd14fa19fc38d455d82e6077c0ec41d595f6078c02b840883a3316404e8c5a80ff2bec0e8807f03a9132629789590991084e5828213041626da2adc80510d1156643188690a5a082c1444557892e294424545558ea61d441f4455395fa19fc57e8a7d0f821c822a8c5730e49153e3908afc8a9b19fc390454b8a8e1d9c24c45498e322bf22a3c76b0ede0fa224bc4970a862c12243c487161515163638af88a872a3c57e4541904a245229fc60115e901960328afa8a4f0f7c1f082848a4b032c066827c8a430e7c1ce827c8a3b108c2158b148a3722a445782888a3323b4581451793722c12287cf2514123c9a27ac94b172a2532214c4291611135e0ae83b889872c2420d8b630829118e14c840e88b7118c22d8262895b0f5c5a783d0894725a44ba8b168937048c1448005077d123e56685df1285))) (q (ReplayFast.packedGroup 6 0x4f665d8cb9027a050c14241c5838a153a3b1caf7053204623b0c755162d1d7e7508eb68ebb3adc76447598532098a16fc2df058905f60be816307d51d2e40b8915043a222a3a2c745078a24423a4c295092502fe05f8b148e8f0fa4144881711151d165c5858f0e3d1d0e40388648e8317a40c085ec8e7f3c74796473985760a1239bc6a10ad20ac4326835508e60dd239ac3db1629061e0b7818707d5118e13984628e671d4c144472f9ada360a396c6dd0bdd1cae4318bab10c91ca6584843b0a0111d657b85971222083c23a85aa8923124430e47278ea6183a392c57511ed1c8e33c85c68e431d4c2c7860e8e3f0f14144881712291c762b685668e37145c0e285e68a47148c15c471983a606dc30c471795f219e4245875109f62bfa38ac80b030721840c188688e2714ac318853e8e232c2421384c28e171c2c584470f8a5e28bc430470d8b26159a2fdcaf512be14bc57a85770f7a17ea385c4410a01127e548849f1605101e5818575080d1c1e2e381910a9d1c1658286bd0d951b163628afe8437086c10f82fa8e0710f422088808e0319f451285c28d4b1a2430c41c995f2070c5a481c8828f0fa43af86a4828b051c0a28b148dfb1abc35682828deb14a415c46e382ee1802370cb030ae22a3420346d7960a2a3440586068a071ab428144079606202c20346cd85120fa440c888a8d972c142f385f3100e19f414442198be6086428b431b8cfa184a048cb0301220c6a364c98d131e0a0a363c8010c111b162c5875309be2e6c3074387931a0e1a361c49f092a16ea360c047009a03c235eca05140e0a2235cc39706fa0e445828a7d0b71024604882c385862bd208bcafb022e10221c3c8030c41013e1c3804e86c70d8c58541c782ba071a35bc1ff03fa09f235ac1750c010e661cd839904f91ace0ef81e305091ac624a848c8a870a4c139826c893f150c24f8b048ba317442b346ab86ba258458146a99326265414146a78dd62bf2352c4990eb20fa2351c993103a1822203cb0312a61462159c95705661efc203465395ea03cc59980ec8c93023c07746479e0a3c6a1b9cef91daa0dca322ceaf1d8119067428e9e8c7f3a1474c463b9cba39ca31cce331c8d15f67198e4c8af315f42bc462b9b2a36aa314cd951b61189e26c8d7e8c4b35a46bf45a19ad2361225ac4b51ab10d161a28d348b37346c69a4583868a34ba2bdcd1b1a5d158e2b186491d61158e1bb86471d350dde1bb86451d0d0dde1a586411ce90d2e192859b1cbd0c96192857b1c910c962b1832506960ddc6fe45638ac638d2192c565064a18fc6e145658a0a18ec6d6450589ca18e46cb44e589b218ac6c044d989b218a46b544d9896a189c6ad44b586de18946a2436f868a0dbc69842e9851e00441d682e8868b0ab41a28d1c892f15b414786f90b2613921b6c2a3132a1c2428243578fb61682157cab90b0505b6157816c85ab0db416a4169896a05a2169c4d905a5012e26c804a857b0af432942d9857a32a416c856519810ab615e8357092e32aa013c2ad004d192e32580268c9f0ab432746a18c96193a34fcf231e651a767908f328d373c8c79846999e423cc234bceff1e211a5677f8f0e8d273b341bd46919d4e3af2347cea51d791a367538eba8d0b3a9475d46839cf63a4a337ce531cd119ae72a8e688cd3394c73546679caa39aa332c3711c7d0c066db83008cc736e418046619b1a368232fcd8b1b4119766c68da28cb735846ba400b8016354232ac00b1a9d194e6548356857b194c15e8c7e8ca731ec64a43359f0a0cd21bacf8306690da67c28f8886ab3e0c7c442b5856a34e2178c2b51a6d002e15a800b1a750b961788d1e856b194c1aa837506d20ad41728ce88ca70bc4691465185e2348219acf8706690ac67bc82b0804f3da4013464f9ece009a2d6cf650b5919367b185ac855b3cfc156464b9e7a0ab22bfcf3b0afd15a679c857e87033cdc1c0437b9db60dea1bcced906f113ae76b84eb0ad23b8a275c4eb1ddd192674b86479d06191673886419cb6166e722857b8ac638c21b8ce0306e10d9e700836686cb37fc1b245799bf60d2a2b1c3770af215ec6fc85631c1115ee2bd8e168af315e471243019b920c02197cdc7065d0c9e6e283268afb370419243778c7e0ddc2be8dbf0b36373a2bec57d1bb918fe6d4863b9b2618e66be862b9ace18a66ab86279a821896696836f868a34621abccbf05b10d162b2862506de0d5c6708cbd068918966848d0a8acb329c24bcc7b1921074660781d0875730340e8433587560cd42b28f92866b0cd47cd43ab8756125c2b28f90892f0cd47cc42ad855a3d4c24b8f48855b0ab47ae457f8afe3d4424b8f468aff0ab47ad438187023d3c24b8f4487030ab47ac437b86f615a4773437b89d63bca1bcc3790ad23b921bcc4eb1de10dce1b985691dc10dce2758eec86e30dc41b985631c210dce2bd8e1e86e315e4716436786ce0dc42b18e0e86e315ec70e43678af238aa1b2c36506ce158c70643678af6386a1b2c5791c510d2e1a583650ac6382a1b2c57b1c310d2e2bc8e2686030c041a5859b1bad0d2e2be8de4865f0e04197859b1ba90cbe2be8de2864f0dec193859b1ba50c9e2be8de0864b0de4192859b1ba10c962be8dde85e30bc41b982b519ca0d9a178cd091a1d0b6616c837106ca0d2c67142d99a12) (q (ReplayFast.packedGroup 6 0x176446d47ed884a1fb22cccd9f0b3235e46c148dd84d22cf413141fb83f207ec2e648db92e216ba3dac97d0b5d1db66c7876d1b21070e57c827303851a061f787b482bf057c3408af88187030c062827c91b3203478547b388820bea2f2c7b3145a179246bc43b0799235621d83d491a717842ef828291a32c0c165833c8237046459d811a919f027448548cd92da242a465c6ff11932aa453948c792b60d0a19ecb0306862ccc19e44498f9a156a161c449058523163798a7f14e522c64588afa91871bfc5538a72918329fc2e348bf9042182245eca7d14e5158618a896d10961582411c993116d08f6410882284732bfc11e8b37047122ee57d81d7165a07622f1c5e30c461e8245cc959128922de42286c69047208c1e6454192da1502404cb0505061aa440448b592b6254c19d48b385060fbc41088450c111b062e585e30d8122c602b88af85420bea456c98b0f6b2a9453946238b9617643da8af482bf057c3118b04819303242ee8af6843b1604730418390d2060c10e82888e1b174c38648ab896616ea454c6ed03f62bfa451caa70b9901be075806f01d922864208959128d227e095812d162912fe5858495097d1f9626a84cf0b710d761ae884109e91e0608382ad1022328a051c9770bb2250a04ac0a3012a102239bcafb02e6077c0eb43ab8e6e0eac3f24737960a0eac78f869f10d61cda172c2ff1a562bec57c8d170faa0b946998d468ef70eac3c0469387561cda325c3ab0c9513f63bd869286e713f43bd837287030eac1c044eb8ef613aa328c2ff0ca115e639a857886cb1cd41b2450585fe07442828db086cf1cd41b346658e6a1992178c2ff05e1227617f82e4868b074417f8344856b0bfc15a437783a21cd417f83771d310c9617f873503a20c92313c2ff03a2189a272c2ff03a213921a5c1d105fe1cd41a58e728b07074417f85828acb0bfc0e885649137074417f85051b5512d617f81d109690dbe17f81d106dd0ab617f81d10559041e17f81d1020d136617f81d109b2361232dc00b0cb51a861d586a0804f0eac013464f8756193a2bfc3ab0afd15a61d585688d2f13f434b469589fa1a521bcc77b06f10dee3bd8ecf06f5226627e8efa901b13f477e4113901a044c58148878ba6250a442cb05050a149c16583b4910705ec11e47718b32358c6b6476d8ee21db4144487f95fa1b9443ec753056d21e651e85008f4303c459480ee8c0b207c3d046038c0a2eac3014877887605dc17d487596121104280444988922bf2439cb0b0dfe2aa42e64637997618dc65c4871852609a2435cf2d1e5e143c78a8f1890bf3c9440c8f2690ab074417f8d2b0969210e139826a907b25b44a7483b908e254c4a2483995f60a4c41bc17b03b120d637586f315fe07ec419c29304d520c67258e2f1c6d20b669e87d50db22be23efc60d173e156a376c6ed15f91dfe3a9858b0c2d19563d78afc80170bfc32a877f1a5214cc416800a8eff0bc400545338faa345227ecb091dea0e5c77b42ff99ba13f466e8cdf0a660bfc57e453382be2be227ecb050c46337a1d5c4fd161107460e887df15ea14cc1d547358e6a1dfc581477b9da63b443bd896515e920be7c58334905b0b9415a45918ba616442b3482b818e0a643c7482984f21d9c2e3420d841a0874489405580aa006c01b4819944a288c144481586b20d6c58a41c783be071a409c95b0c3d118e06384628e031c045824811997604bc65c480f80ba25dc57b48099002145a3b5c5d30bae0a0a393c76b16051c8606e80d906751b2e3908afe80bf017c365420b842e082c48a471395522adc30e46cb807e00da0c2c16b030a0faa2d5c95b1295059e2d581670a69088e58282890d96201c11188688c632bd4318852b0e2617f65c185fc8c6b2bfc2c587268c6718cc31a8b168e271c4c57a480590062e0c18dcafd0ea20c6a401cafd0ea219f42a747fd946210a458247f785921fda10ac863042a21823fdcafb00c22bec223817b05f51fe63e182668383171c0e086148e472bf43de87228fef0b7416247f5817a0d4c14247f384e6099a3a1c3e90e860a223f8c3e90512201c43447698ed221a23c8c8950f210c6618c82848fdf12ac24647ed88422c523f5c29304c51d2e485874b122a063414447e995521f9e2cb890a8fcb3c7c34f87370fc73cb426d47e19e323ca20f8cd3d03e234fa309cd2b0af50b6657e87530aea0af657e8613172e1852083c2bd020e0b623b3c2730ece2bf23efc3ab008a07423eece371c951f6e69e86d51a7d1f667928a251e4d1f5669e81e71a7d072657c82850d6601040e447d3851609f21e8c3d116c20f523e8caf90cf21b542f647c99236163448847c59e0e3c62168cb03101a2bb416847bf86aa0dd23dbcd651ad91ed60948af68f4f0a6413347a58c1e06d42ad47a395fa19e43dd854e8a33144c0c985188f431ffc304479f83ea07dc13e479d910a2ec444347918a5a28dc395478f84e6099a3c1cafd0ea2050a3c0cf1509b61a6478e8f2d0e6d1dfe6fa81131bed1dee76886ab1da51cd66fa880d1bed0f761ee87348eef24540c6890a8eeb202c4e147739b1e1db46c8476f84ee09c458a466d8cda17da3b0c74f0ec11dae4028869043a144a3b4cb7f10cd1a9657f87510d491d9e33f8af88ecb09cc57c82790a9a2bf20a1cafd04f209cc2a7867915f1) (ReplayFast.packedGroup 6 0x36742cc85a50f6d261657e855509150cce1f483330a5a1caa4c1c3f107e60a121cbc397161121c64388b3d0fd5260669e86dd1a7d1dce3b98afc92ff366c6b1862492f33c04783497592a6210427a431992e225ca06bce571cb2035c18c49738ed60a0c423894a92df182c5bf85ec82bf057c57e40b181622bea3dcc95312a91eb63d687b9162d25ae5668115022217842b04969800a0a224b3c08107ad259634b857a92c702141dd44778b2614d2058c0ad016211dc39448c3959a230a4b0c17b11ad238656688e092ab25b427c494f813220ba4a3c6f70df20a0a28dce570a3639624a0c68b0bed24fe2eb8660927b111c20e493995f60a4c21649379b7a09fc6dd42b5856a34ac6994643960a19fc40585178b862f1c28b463d8c7a190c14446078b2e23aa05ac0b3016a0d0205ec0bd01760d0220ec4ab08390ba606182e88be72c143038bad0be524d657e8a7f0dd60af2480cafd14fe1ef437b8900871b0b041c68600925f345c2cd8af91a8e35243ea8d290af513fe27f826683830704144492995fe2a9c37586a50e661862490c2970526183a25dc9210975249629488648cc325c44a1465d8cc219746c78d911b0e35ec5ad8d78834f098c46e81a6901b2c1453e85168e2f2bf453e87068d2f2bdc6518331020d1a5638b8afc885310a458244fd89fa1a5a1bdc37b0d2d0d961bd8694864f0c9c1b242f185e2352a15ac2b51a991a5e406869686e32034786436786ce1cd41b88e4091470d9c71e47c386ce38ea1bccecb06f1170606a85c115ed1f0655b84b315fd177606a85dd15ed09fe3e08afd0f8609fc57a47c195f21f0457e45db81aa176c57b46ed96161bb445148f792be23da455c4ab115520165548aff0966220a3bfc77f15fd017e062805e8c0b20fc302427984e609e43b385e88ff3201457e47b18f621fe248fc50d16110cde255833685d3003417446038c062c0a2c3c6e90ad6161c2b3491d8dde19cc35685f68ba31bc42c2856b0ba10b3e16782d0905b20b469f459b8ca2166a2b7c2970f9a103a22cc56f0b2a1162324c64915e91f963f28b08923316ec489c4d51611047e57b8099023d1f7e3ef8afe8b7b0a5457f4433954a16f20b6c16d0865243653f85ba920f2aa42dd439587260e5413e49058de616e2481cb0b099e120a47bc57711ed219e295886691ef202c54688f6920319cc2e345cf954a0fda067c94b09ea099c2e780cf15e923fe764837891f7018401b48f98cee17da214c3b50776057c21485e88fdf07e43f748f58dd623221c7c0f1167a03a21c6c38d071e09f20e5cafd0396171a479cafd0f8219fc0e5882891732bdc02e850691330344069827c82432bdc08f8b2d024121ae27e86948ebb1d742cf8b02905f2bdc08f8b2f09e51ece75984eb91323b1427547a1943a3c9a3c0cd3d088634fa274caf700c613a23aecea906a63aaa34fcb051e023c1c78f869f0d420ac441784730c9a21ac2b446e392da16ba322cea10eba0de22aece57112e39622a4c10d07d1127e72b8b651cb1114e32283728077211c01d43dd80c62bea1dec7b315f5094e24f8afc834f069c57a424b8b8a15b4374832c84131e8457a41cb973e15220a0c3dd0276050429341c795fe35e42d281ab9b063662064caf5191e1e02039cf2d0ad100b601681ab05462c241f78afb08760e5c3548b05084e106c26a84cf0832213406481c704a6092c0398b0915f610ec1cb86a9160a109c20c884d083613540d1407384b625b44a6895b00de01cc1048afc80e72bd457d82850d660104039850880df256c4a9806e80e700c4076406f96062bd4037808f007e1e8403981cb021d096e2ae8afa84132c141ef83bd11f1072e056806904f9071e3548b0516120e5c57d802d034206ac21d84270836135420c81c70d522c145848397019209cc4218453052e0a4c1768af6838f2bd442681a281932c2421d84270836135420c884d034e2bd406480c7128606e64bb8af6834f173c45c41a3862a2e3c22b402d96120fbc57d843b072e1aa458284270836135420c884d0506000410481c7005a096c0dc8af50dc61aa45828b09072e2bec21d84270832213420d84d503722bd430f895b005a133426382530496069c0e5897103451b8e421829315fe25c43f4425b8d520fbc584839715f610ec58284270832106c26384d5099a0a0c0008209038e00b457b829903aa096c57a884312da068a0e5c04103c6072a0dcc5bf12ee250a0d1caf504e62134582894d12b6068c29381a70772254c58141a782ae06e40d380eb0a12014c015827c84b72c2457d843b072e1aa458284270836135420c884d12da07264a68b8f128500b6584843b084e106c26a8419109a00b412d88f515ea173c4a1897715ee034437141c796122bec21d8b05084e106c26684d5098e1064426896d160a109c57d843b129a250c5c78af5019209cc0e381a303920ef4479895316051b8e371827c91f316ec53f849f16060b2c1dd48f58a4a096c371c1570dc5068e4ad895316062bd41398b05011e01bc3d0813b024e04e457b83dd0772068c41c88f4877b23e425983bc91f323c40bd83bc91eb1fa457f48f3960a072416583df07762bf441a86c291e30f3405b83d491df2c1433d851691db2bf43a882bc91d72bfc0b387a508e90cb62ca8566863f0c7c196434f825604b41a783be91c3)))) (q (q (ReplayFast.packedGroup 6 0x202c4304a69870a1c42533c0c70fe5299672185810c75298e002810894c3155430b49119ada071a2c5c5971221137e58586eb132106e606381b8866b162c26f42b185620cd252fc9111762243a52ec0650e05048604e8120944f0b0451640c1811e0302301c629144e0c9a28cc5750c05144e28c81830a25296e7598378945b031c5164a599146393a28dceb506f1035e06b851a811307fc044472592361c9252bcb8b09bd1dee36488b70505113e65d844f197106e62ee81b88ce316fc3bd41b98372252a2fbc5a112fd0dd633885f686ab0d541ba4a53838e27da50cca190c5238da528cb6f090528b61398a2c949f041c2bd4a4d9c9e292e73289e694933a5431f4a199c9e399434186851431051665d81451971286672589e7142a3a8450c473392da25d2331c57d0b0228521c1c3831e510e3600a801107190ba6008801305d10d9e331836686030c041b346658cc619921b4c3010cc90ac6158836886ab0ac41aa46838e661a0a523c7331d1d279e3998e8c85e30bc44f342b5856a279a197cdb5065d27866a489e0885328c42144a4394862c2a2dec6f30b79272e4e58b028e9317743a44877872e135420d45e38b96178c57a428184fe0a022a3c98f0a8d1bee43b8afa8a071bec4c7868b0a0505860af816085c3209c170416582be0592522c8a7114a1d8231eccbb197218f409e444995fe165c22442c585ae0b1244dc3bf060515e644d85788f531b943d44a379b3218a24bfca3712fd141674a8e9c864f14141934a43892a0eb41a546e795fe1a2c373861693e73adc4f94a418b8a17241414a3f82b20a0a39fc6990e7d23de1e288f68ac700f42d043818ad20e042b14a3d8212185a0f2c1e5162d0b9617289e0925f24bc4f049e99cc627a24f6c8d913d928de5138d98946b13ac1bd81d08d2f1a5c064882b191928ce084860e942732ec65c8a13027928c658283bb16920ed2516c29904d928a636286a50511035e15480d6944f16946bd462b8c5615e231ec0050c79091e46e840f019a0b02122c2a1023103ae6c78d910eda091c122859c80a7014c0754a2586e23c72315c5ad0c55151e3738546941f345c57c8afb1a561f545074a1f8a4a0baa10ec21d13d128767258a14827f04fc0a04a199d6e3a2447f8e9d06f61ecc0e84a179b660cba4c1cf2513063c9a2c8cd4713c115c62b88590942b39844f44a13855218f2507c57b0079187e4a9861e8b231ba42c84a0d8d12281c505c67d14131d442ff4a038d223adc43589f391fe27ca500c03d1add16b601e862488e70e042d6847293fb38e472549fb89d638dc7598e4b1d3a27e673089e91d1127de6d7832693eb00f46b78d828acb15942bc49f38d32236439fc73f0d2527c629588629397202c53d851893933c9440c8f268a8f1a2c47c43ff8a8e0ffa4bcc679091518ee31c863a926f1b9c37482828c07246c301411b82362bda35acd8f0d6a36422dec8a90dd616f4131480f85262bfa3dfc29711b9072e57e8a8d0cfe072a3a4c5cb0b7e1d2457b477b92ee252a2b1c0270b5a158a028c2a50511006e00d80508e6b2a343fc44f1901e0174278894a8c9b25b44a54563856211cc3df43ab8c9a11ca1b9c5bf05ff25c44a541d193960dc41d5877b12f1035673780d5139224dc1b9873503a20bfc2b18ec08d3f272c34f49ef93960eaa42ac9c901aa21524f6c9cb0ef51a4e4e586928c7739bc31d450581aa272428246839cde1a0a277ce6f09dd0d1606a834486ef39bc06a89c9126e0dda313c0d51392189a272c0d5139213922c1c0d50b05159606a89c90ac9226e06a89c9113512d606a89c909690dbe06a836e820f0354083403d939200f226cc9c901aa136232dc9c90cb5002e4e4800b1ac235da158c9cb056111ce4e5847293d339bc73b49e79392357a4f0c9c91ab91cce7378e788c3b25ec29c87468a9725ec29d888087ff152c1ff849880a3014401b434b961618745ab848282131d4439940bf876e02fc1d98109076d0c964e48e6f01aa0c9431d89cd069520664c182a51031276e33b880c93b3272406a8583007a14cc25a41bb961216cc0dd49d78c4a18a6314832693ab21040514905961629f4482404d8062013428449d393a22bf24dbc80b136d2746585890c939b127c72149cb9ee61f047ba45999b1216620e2c1d303891ad63ab824715fd055e0ab86b49393354c4548d548ee32bfc6bd8d870ee10e0e78c8eb30705271e46c8f1c938b212442582828caf04bc32b49c38c5615e24e0c63f08a526fe6c782451b2118264548ba909aa21c220bc0d515ee3294408836e86631ff420b42ad85061822064c0d5055a032206acc7718f20cc406a8af692ff35bc6c1897e937b1f0c72749bb8dde1bc414142ad855a041c31b8ca493732c241c284cf0e2126de58189530a25240e454890293672c1414282cb086d26c657a81291341169e1938d991b5d021e0438284870713ac78341c18b4e07021a1c157076501c619d8071068505e60bc8382864f24dc1934579926e15e2197c937065d198e49b8662860324dc1804325926e0c921a5c937069526b655486eb0b99240657e8577120126a61498262934b1d6457d49a3899e21c24d0caf50082194a4cfcb0906fa26762138418932f1a2c0bf88d715f512de4bb84b693232c2c53f85d493132bdc0318762930f2c2c56685cc8f6f) (q (ReplayFast.packedGroup 6 0x2ec47884ab115612cc12984368b0b2bec21d88368acf15ac2c2856683ff07f40ff85b287d70fa41fc418d832e06341f54657813a2c82301ca7d1316114a178c2f11a7a0ad444e8d171a2a2d4c69f44d995ee195c57a442f8ffa10ba024c04915f112ce2598b0a864f180c57e40ff896a0c9a07bc0f701fd12d625a84d8928304544a04a9795822bea3adca971611096612c875a948b2af457d4903948a2c22363c98d0d8d22fe4c688be83a71bac48141b7836e074a4cfc43b133d26764ce8b08936f2b7458445b18b622bea3d0c7a115f50afe15f8af68a33146458144e7936e2c0a1c6c00f0719120658584e709010226191808894af2bfc52b86188c370a5c30d43eb87d62bda02fc2f700bd07ae0f58ea8886710cc5854b4f803a005c0f84b4d8046007c0f843cd815602bc1e649ed960a3c0c4f64b4b8f3e1faa382c49909460fe22abcb05131629f438243c7878e155a1bcc3791d663ad42cf8e810c7d2d263948afa8a1b2c242dc83970a192d1e4c584328fcf2acc3f34b45855216d2259c4b311562d0e5e485cc810f076459d808695272a4c5854b41954a245251fc3d716a20f4a0cec19d147d2cfe36e85448e730b2c518424182260cea0f5ceab0eba1ce201ecc8f15ea328c57b803d10aa34f469f87db03d618f20a0cafd14fa1fe209fcafb0532075209cc141027e04e4293410587d201944444101808a17a207fc1270202041408180ff024502f60938648816b02f405a83d280db01d40368240967b1b541444b3b83b200cc17d4b3982fe0bea439c87316152cde29a812f0c592cd65858acd10e7241c5e48872966729f42ea4b2f858222643ac4089811a0222596c7670e2d2cae4b68aa5104a1dda594cf2d1e3a236447f8b278a0a3ae2592c7fd08290d2e1298a7d0695259e2d985149047259c1e6423d88760e444698b25047a208a592c5e10bbe1aa45ca83c7117a2bf253dca7d15f924ae2798303013a25f4554890a824701fc20481230509248e491892b162d0c660988111022a0c6245fc801117d18c657a89590c61114e45481f907ed0dde58586eb154e0fda06ac37708a603544e5c59f1d01258e4b1828491df2c0c4a98b0514f628bc4db89cb11dd2c8e4b6850a964325b42654aab850a149c55548cf919e13ca58fceb509d5195602280f08b8f0b0c32a85c6917b1bcc45e441192e21042460c8c115f92c7657d86b3050a05cc45d4b1b8bc2177c310c3ef0506188258cc08f04111c662d9871886872c14213834316092abe53e86a914e510de5828427086d2916220899c915b29f445647cf8f9e1012453c1d702fe045c452caff0f9a1f7a02dcafb0882016a0e2c707038a0a22228c4511615185657d844100c616c21acc84106650bf645388a505f9070657e8615148a070209dcaf5011e0d6409d80e892ff194457d8d2b1a662aba3dbcd6d0ee236243db41eb83d62bea04fc065013d136606486511a6616446b784d912fe2bf2589c52f145e1b3a588cb090726247a433c89510cd180e27286028af335ec2bc424592f6163448b409b95ee026c1224b0f872e0e142ea4b0d95ee329440885828eb71d6c0a34b0796120df421d841a960338bc53246c7903e1b1a486c39111ad162e4b8858a83e334f469f8afb03e2243230dc09d0c360462579caf700c60a643da830295e32c2c552898695df22a44d486a715fd2bb64be85ae80b7078c02d811695d70a543cf826295d325642e58954862f0c5c4a688499092234a0c7c18f0322001a573caf7078e12ac57f859708e9190e3218b04914f1d8445382fc8f5317643d44451895611424b1c52705b60f5a3ffcb0b14f61aa42dc43f58ffe1da204bc3f507f6227a040caf7077e0a1404b882e80fb02041da808300fa07721d9c96307650206045808103b925061f7894095cb1f44204409f813e0bea55bc20f0211031614b8ab6806f031401b47a182e21e82571c17b15fd1ea63e687a895c3011c0ee4633943618ca56fc4ef0d0911d60b3847495bb0e7c54b4adb8d66077238cc05f04f9074e0e98a570e312b663ed898105112b5e4b88a9e8b630a842d84ad5909a254c27a48ef901629ec53581830a521aa44774ad180da0a12321ca8d0c852b262cb8afe923b0a9429346758d16247204fc09f03ad190e5828a2f0c850fae2768b9107d511765828a2f0cea265422e4ac19552010c1508afe920f2c2c37f8906957f05ec46a490d83d60a12169cb0b0de624320f4c1e916290b4616982d0817702ec0598abe853f211c14f4abf82f60f4a55ec2a108592aee4b885d90b5d1f8678a84db0fc12ae6040808b11752ade0bf82fa956b2bfc1508234955f184c2998590955b3cd42b44aab82e623523d0c1eb03b518363068617174a2bfa298c7a11e49012629880488cf72c1433d8a070be90b4e16982e295472c1433d85c3036e074c3064aa18b26242a11acaff095605ec11a488395fe12ac4414a9f92a600ec4a541ab9ada06ac4fb46138b36184c4f042bf8f9a0afa44dcaf700fe226a54dc8271215253e57b8127129d0f460b983e107a119b6343866c952f110428045f79ac635b42fb8afc8c0b26643024a938b762f2c2dc411f95ee049c08f4a919b320cba526c7c314992a3e032846895071f1c30c4a818b2e183a21ec43d161129c657a8c8f082d29be732868294db270c2d28afc94d7) (ReplayFast.packedGroup 6 0x99c5778af904fe2bf429486f50ec2019429b840b05f601fc0bf8617093619e436a860a807b025c57f81cd001225ac0128afb053228ec51c8af5018e212c44880d902b6054c18a8955159e215c533826715de2bf42aa803d16560fa206cc00910de212c0f0809715fe0734004896b004a2bec14c896d147628e457a80c710962a940a786a703f6163c1f4824515fe0fa434488910532031c5618acf028e09e4533826715f209fc0a18afd0cf2036417c4245929a215c16b840f0b9a27720fdc82512da2a9448541e192aa216415c40d983de182a004c96d1612025c57f802512d6073457a80c7109620945528111022a07ec00481fb12da2c2404b81cd15ea00944b5884b158e2b0c5678afb01b22c140638825154a0a6457787590f1e099c57c8afd04fe14a40f082450ffa2c1a0f0c88d1116019429d8441077a104c03c8198801324fc2b0894d02aa053c4ab895112a622344408b03112a225c42b8afb05321c0c031892b025604b40f08009080a01fc1df86a71216031c552849b0c360c2c187854105760b5c20785cd072e262c20c8b0505961fb41fd82f283c30a64031829504f22bd457f8825018e0a640318aa5018a1024135814705de224c1f481470daa0c140f086cf0cf22bf2182cb17142217fc33c8afc85df2be4421846311521bb430b83971316186c582830b13390b5e13f827302190a560bf83bc84f3223c44a892915f909ae4498aff12da163c13581ef04b2078430b8545115209cc168426b8b1e12ec48b424591262bfc2a2810d07d2163c365891703de12ea0ccc30b0b6601644c440d9818e2bec57780c7104a03644c58aff018e20945528893048a163c48b819909760bbc307826703c22cb2122c89504890366446814d15f60a643c7826701b22be2122c3e90d7a1a244ff41fb92da2c2404b802512d6073457a80c710962094552815b02a6056418a8955111a2b1c5618acf1126214c42b80af11520914412888d111e22544408aff154a2bec14c870300c6104c1de8afd061605fc494855503f50916582824515fe031c2c78917033212ec177860f03de299c13381e10ece17ba122c98b16ae0fa20fdc61b0c2d02be063875915f5025e584896b004a073457a80af012e0a54063884b104a25b4088811510862be429481fb09aa09ac2b0894d04fe05540ad888d10ae043459583e883f7073457a896b004a031c05787eb15f5025e057802512d60a540e68af5018e212c4b68111022a2bec58488331352210c26a84cd15f224fc2b0894d0a5205540ad81fb12a62c0c13b827f087a195c412896d154a091457d8295018e20bc4a780631312048c18783050a820b2c04b42459112215c0868b2b07d107ee58280d9945e09e2057c025052a195c0e68af5018e212c552828b02220454454879f03f2180c57e8b05161202bc26a84c7099a24fc2b081fb13a2055458189dd059220944b68aa5111a220444b882f165615041f482a9077e0b5c04b40af92d6009406384ff015e25ac01282951612299c063828b03ee2a943018b05009e195c425882512da09fc06c827f15f214a4584828b0f3e212c412896d05ea222c440815902aa255442b810d16560fa206cc413164a036457c8529161204340ac84ec81b3036459583e881b3223444580650a76036204bc2bb012e0bca0e6c9590b92255206cc313023102be4b58afd004a0a544548b0914ce2be41598529018e0a2c0fb8aa50c062c14027879f0cae212c412896d087a28e451d8b2115f60bd40568267083609fc3fe80af15fa2be415988a911220ffc01e8b2b07d102be1fc872b10c601940ac853b12b6141c0e6854501b21b640878923122900f613f8af90cf2050c2f786d105f1009675f896b1b4e1604425882512da2a9414581310222045457b8ca3127e1dac25b89730a76041c5638ac3159e2a7c57a895116123cd43288e81056a002c1228025087a28e457d8d2b12fe35cc32e8879007a2bdc18682f516b62bfc2cb89170a6a0a5c3e580c511ba2c5c45482370c2d00f6721888907d238bc1b4866f09de29d43b9887116b607e430180af1ac63d7c5828f0308361edc2138a1715f234543e1857b1c9e00f473285f713ce27dc71b8e4b142a3a24751869110d61f9c6bd8625138629943208eb911fe23644f78b5d1e0d00965848af70a762094552828b0a962234449885310ae0fa45a88025161220945528b5316ae1c441be402595f20e2c57d8af7061a0bd44078b5b004a2bfa1c5c413071619ea5aec4eb1493292475a4a7595ee2bfc344802490f32c2457d8a39087a25b4552887908260e2c5828a7515fe21c4301c60315f929d657b85970a6a0a5c3e588dd162e22a423e8a7507ed009601285970a6a185c14b88a911b92d6e3cf8870901f2bec0bf8689101e0bea5abcb05140e27fc0d785f496a70e5c4c58711160909161228af689db2094440844115f50916122858d032e13b25a8c88108822bea590cafb13522c6657e8add887a21e4209838b08fa2ccc5824ac188fa1732170c6af0de90b462ee879304d5029605282d105c129465858a51090d07264a181c9129a17744ad84368e732c1414285270e71156e0bf817b0ab52af657c86fd0bd121d658482f710e920de584843b0722106a39bc0650e6d0776150806303b912ce582842709ad10de57a83bf16320a1205dc02102f6))) (q (ReplayFast.packedGroup 6 0x2bf46b185f7033207e2353ca7d11551a4e1bf87ee8d0f2a9453945178a2e2c1232bcca5096e323a314c78b0f1a250a30dc8d30629181e4b6881d121510ce6c38d9c84c3390c2c08a1c84bb2c2c0fc82c684af17743dc424f827e2c7211ac5210e1501464c0805083bf05c40ef826a834f12045818974810f021c2ed80c70c162bd2069c539034d021e127825704ba0984069860715fe2bec57b89710e5221344708433058e2c0a035caff02f62cec441823500d6021a30cc065085a2c22303c6070e662c0a118c17f046211222f3c5e715f5181e2ed860715ea182e4ac89548c0f182c12e826101a6077430382570bb6031c57b82f30892019457d817f05f610ec58443ed87da2be21eec3dd052905be0b7888a8c17182c2ed8acd10820c52107c59712e2083a309c9710fcd182e12e826101a60b1a303c6e515f9180e57f87cd0b2e1e922facafb00c62bec0bb85e7888e0bea2cecaf90a5e17ba163cb0b09561202162c2c705890dd634383748adb079c36a8af881a7034c57e4513900e0a22069c0d3161113b6032843d05f5138e2f38b990be9034e06986f316161bc437787950bb60e7c1ce889915ee25c44e28942882319fc36740d396120e445858acd0d71034659c88f8809f10440278b0b070a2c22027c5db009e032c0688af515ee2b344b889591291013e208804f159a2aea027caf701a6013c58444d7937e18f225cc9bf0b3a1db2246c43d0835114642c88570bd110ce4a980ce8823176c2088af7018e2bd44ac895488232384208884d04c2097412b85db049e10cc208884d083d10ce57a80c712e22c2c4a180cf0f2a1e344a98b0309021f04255860715fd107e4ac837283db07b458a441587de0092208c261169110162b6870c87db14bc2f443e78f822aa424440ff90aa358c31280c90c2617dc57e862901fe1ad43b6800503e10d3e3448474838728bc2e141b5869e0f9c1f6889e835f06bc0da4041850a1acc02081c287f72eb443141b5836a153a1dbc299018e09dc136438b899e20da177c6b505dd08b6440822d11110c4e57d805d14890c3e26b815b004210da182c5db12850bce57b897b057d0bbe2d2876d15fe000c4df828485c3044401d82e085af22943df87de85972c242d9870a857319e45044279961216cc280426b95f6076459881da84bf165c559841080a31f6c02881f084b70b04246424583f22bf46b18910847b09dc27142378b6a000c0f54087810e05cc14241fb8ffa10f420d40a5814a2c2a0f2c6a9120907863fe84c283bb1f045548480839b254458b41c7806a2bea0cccaff1af216944eb415d96160b0425f40a58d5229f42dc4035814a109c01a8b0682b7135c39c411f84a612544834035806a2bfc3c9879b099e2c2c08f8aa913a5047e58180a506fa047c21384d704a2176c2e585d915ee26c4267803515fe1e6c4cf884d120e094c39c802112da072208fc5e10bbe133c585879b0d522bf448240a58f261e6c58280a51606047c26785df0bc21ffa08fcb05006a2bfc3cd8873014a2c0c582803515fe1e4c3be884115fa2a34401880b12a6144c3fe88368177213428840a5960a00d457f879b014a133c43940a5814a2c2c08f815b014a172c57a85d915ee38bc57e80351ac632940838c8f102225fc6b681c715fe16942ed827313620a647b08d790876390c4b685811e6a3afc4ba8e810175047e2e58af50bb22bdc5168203040216cc28a40bb820e194415a8d7112fe1edc19787c30cb6197c1b3866f1d2a34ac12d89d903d6189450c40a5960a029401a8aff0f261df43cb879b0bbe178408f86a915fa29f455788f90cee02ea08fc23d02f62bfc2f085df0d5229ec5ca88ca81771cc42a740a5960a00d457f879b10e500d63c9879b006a097c0fc85e10bbe2bf458580a5084e2c1a052cb050d5229f42dc4077884e2c1a01ac15b03322c141be829308761e4c3cd85d90b962bdc57a80350176176457b815b03322c141be842702f610ec03b85cb15ea176457b82930bb6007c08f897d0e662c0c1ae843680ef1acc293828503ba28fc0ae83b70772029201ac1e300ae04a4020803500ed06660cc8b0b0f36177c2f086a9120a2bf20ccc5db099e150c3a48af482b7176c0ad84cf033207e42a1874915e906660cc8aff0f2e2bf45828547104a177c2f0877a8333056c57f8ab30f261e2c57e86a50d9620940cc41a7912a0fe20ccc385084e133c20a89b90836213421e83e912da222a0adc7930bbe2c2c2f083ef15e105664a98a6a82ab0b2c15d833882872c2c24a837f08a1036657f84b9155223aa057ce891d461a44435869916521a4a04bcaf7052e0a4c5648534807b22a45604025954a10cc5d185cc8013212c4b68aa5026204544b58025039a2bd4063809715fe2c240048afb053200f4057876b02aa1a9c1fc8063077a036457d829900c60a5451d8a39104a25b4552893b12ae25440a18afb05320c2c0ac84cf0b9a27720accb19034d050e4c4809d122e185c20f823703c9036622b8acf11ba01e457e819915b902be06c803d004a25ac0048afb053225b45848a3b1472025c57f81cd15ea031c4258aa502b6056418a895507f22b0c567895100c602bc577829515fa1d8456e86170c320c2c30d40d9804a25ac0048afb053228ec51c843d012e2bfc0e68af5018e212c552831512aa2b0c567895114ce) (q (ReplayFast.packedGroup 6 0x20dc3fe85550f5b202c4a988688f2725b44a1469f91b213ac34f47638a5e2564431474b88762b6a39fcd831521014e0338052820f041c4f08d2b149d196e13d8a010e7e3452180c65b06010d5e31286450cba0b6c1ab47098c4a191432e877106ad1bd63e686f481a3263c06846ed8ea61bb21a2c31d06891bfe73389e68d8f399c52346839cce1a0a35ace65148d199e45186668d2f228c72846818f86199a336c7c31ca10cbe6cd832e8cd7366c4fb42f185e235c2328c2f11ae5002e178800a856b0ad46b84645856a35ca312c2b50015168642a85a08b372154312427b90aa35ba064c0c90b3509be0648650820f041c2cd424384de090c13d849910821da220ac415161512d64b38b08864f12d4193406b80d62bfa2fec80f15f517965348b088bb72d1c58545678ba6159a1c5c38b161102f605e8af48af32a242f240978532025a168c8a905a10b8608a82e0804b0094585438f871e2bd22bac58f0ae915162fe8afa8a7f14fc57a4375931e0dd2272c971154100f61cb803c897320fc36341b7836e2bfa226c99f1611102e42288be87c7210441e43b393160dda1a1cd33059a1642180c65d068508a634b8da7045235cc1808a171ac61eda1abca1706010d0e3c98300863b041c32842db95fe35e42d28432859b1ad45a78981097104ce37281330d5a19cc4a0423b856a08a60058d730cb9082e57b8ca510220d12103c37d05b5062e56988751485026e272809a82ab3c0c346886b0c8a27b2091c9590b962512081c96f15f1029e57a86ab01dd028648d818b14bd003600685cb15e900be427885d09e9003658484cf154a176c1f1838502062b342ec896d0a821d244248b1b062e02744ad88df16061254050885d0bb60f8c05385cb154a15042ec81031636044c566896d062e256c46f823b001a2c0c24a82290416234c42487491656177c4b58b09070a209457e86f30cd61a0453b8a79005e0b0c0478329126224cc1ab831d10b6168c10387cf000611342f7815f076a149a050c8df1606044c412833d00e20aec1a4835115f62bdc42981230986018c22080a082472bdc44583f9087a123403280a1912e048a017c8df160612540898af7070a0554166833906920d4c01783b3084a10844298afb112e028403280631111028657d8af705d201fc21f889e805f2bdc14283bf000603c4144802f10b60ba426280a115f60a5c1508a5684771ebc57e4233877e0ba2053caf9001b0f8c584842702060e1441284cf001a2b342ec85df0bc225b4469884916362bdc1f780010226123405386f315f9029e0538681136a0d0c38c888b10a612ba081cb0907c6003455285db0bb22bec56684cf1082115c37f82a3159a25b42a08749013a0e1426788410e1204540998681045208ec2bc85b304662bdc4cd8b2b104a1ab4336868707d228e451d83f90f5a01943b18507020628ec21e848d03f6109c07b840b000a110c2a282888dff2be421388368d0f05bc3a54579899e14421f1cacd160a2bf437988ac85d30c0c4be88ce814f094c343409b94da15e2008caf700c6026a006c00d16061784552828f07de2b344628afc801b21044b68825051e17841f785d915ee022457f88c304a62c24046800d00220eb41f18aa512162d0404e88e504660ba423e8afd11062c1405388a5051e22cc08988b509e9029e57f88c314f2094c37f87cf06ba0cec0898b1b0d1619d40538af91142222a452caff0cea1c4457c48a1884e12321f1c4cf16110eee582848d13fe0f8c1dd489785220a9c3f6488f90ca218c08988b491072b3457e86ff1159128e24c84a311151eee3dd80068c372b3430d406b95f60a4c0fc806a90f325c427a47eb8fd62c2a439c59712e2242a2a2c52d0a891dce3fe886889af1dcc26b45b79d021904524416f82de22022bac5750ea6246c2db41cb95fa15d40e5474395fe1b943e686c487e33c947938a2307e2014457c873f8faa2bea31cc5dd0b96098a222ca1513d2273431c43e586c211141f246cd95f6018c22386d085bb0b7449e43b99e2a3a843488eb910d623fc0e888d909d61cfc75987d90b69020e04183b88a6f0dac00187f4829b0fa41fc8537029a1b340fd874290cf29f452840a795fe029c54184988d3f3c04783869f15a627ba34bc2b505e222743288d290d2e3452425cafb03b629740ec480f80c613722fec023003e006421d8b1c82f31e7c0bc827c8a7f17f429f46d7960a19dc36b452995f204c40888a2f0a522af2035cafb15fe10ec03547ef86aa135415843bd95f6018c1de454d95fa1ef42a647eb87220b1a01fc52504fa16cc01f88fa8f7f240c582479b95522a023cac397123d1e4e3db8a168f1f358c3db477d95f6102414c41df83be2bea3b3c9db160902de5a281ea80d72bec19b841d016e01aa3a4c825119919ae4c588bc85b70b6c1ef8a3e8ccf199c33589cd1c9d1cc66b187b68ce32c2422082788af703242bd42598b2e25ec31641998332041c65280c9191e21044ac8670833324bc5078198828f125458240a79126224412c80a7028d1bb63a885550dd91c0e01586b684631f0411846f592ee176457a85970e662cdc3298b028de3172c4b688a08ddf0fa4376c9f10fe11b4657d817b115d1b3e5828807140a138a1fdc867112a14ac1fd42459b4e09144fb46b39a6616422fbc32f0489138e2718b048333) (ReplayFast.packedGroup 6 0x3afc24d8f611a5619ec71c8e4b142a3a247518b270d2223fc1bd8b091e6a20dc58084270b6e3c0434f457992ae15e233dcd630ac919d632287310bed18f64e4885f03c6230c19a45839426160a19ac753066914ae16e86b6890f2d3431e4387870e2bfc3a1853b0ae21af414186c90dad104624388ca86db2be43d7856d0cf617bc01742398f5e28bc20840fb95fe1b942c787530a55027e55985950e91024e584809f01f62bfc3f58841159a29f4379839108762bfc0bd84ab00ca115c18a88e1115a1a8c30d895b15ee2afc4788677156a08e4150809901260a143a58af90b8e0db436088b681f72c0c4b68974813f1ccc04f40078f561f1c3a78006813f2c0c24d8b090fd6027c5818af9145e210446480fa8937210435188a70e350ede37287cd0c061b2c144820e827719d41dd40fb87222c0c0ee8af90cfe1ebc0b18af500ca04ec1db8af516060e440ee86e501f50ede21d8af90f5e1b943c680c705321e6417d807f15ca126c2ad40fb87222c0c24084a7094210ec4b680c7076e0a6441b850905f603ec44f8507013a156c3c5894291930e440ee896d0dca2bdc3e688e10bb2180c2408ae6813f2c2404f48a7932a186a39bc5df0f25123e3fe8836813f2104581896d013e1fac4b5871b091e1aa204fcb030722077421d86e515ea1cdc4b68841013e25ac3518995091e0a0a04fcb030722077421d86e515ea120441b84230856027c57b8a2c8e6f1c6c2408837084610ac04f8af714591c6e3728a7d159a232209dc6e50f9a180c3658289041d03fe6478af5102235e407f409f80ca1f342cb82310a72180c04f87370c6a229c14484fb03c606b40d4800502760a12111ca8d10161c6c4a987150e4a088a465c5f30432071244bcaf91a2a1f6c44b48c596162a944c848c380ca05fc0eb48bf9ec202ba2c3c587050522f64b28a00888b111474448b99a661392352caff15661a9245bc06502fe076a3a6c1fb0e8d150e0fc80870a851c1e344874c8aa304242a841af835e1c1c14448b3843635ea457c6f3159a22b2455c7db13e90b4e1698e8109de3d7c16981551d02292a2a8c5510511229650a86c69133257444888628dff10ec37f48838b962b3409b483f8b96182a418ce2f1379207e061808087a30f444b147e79ac61eda2b0ca590ac11c862d382cd0cd5198e6bd866315fd19b671b866c8dff0f2c17d41ed9d523aac05b8351069207b20b5ca010ac5058e0b581630bdd19b634b88828cc7358c3978662865f35ec6c18aff15220cbc1668d630b59198e33582cd0b4d02be74080ae87db2be433f83ec8c4328bc3b14613931e23e2279caf70132049c2794605907e1a8a2bec80f1e0d158641886fe89f7129c2508b14840f10e410344e99c5e15f433186ff015d07960f28b0a89130b6c6b287b687c7021c27443c39c6e19b21ddc283104222da0e1c1c316090a1e2df88da8503134c4a1416995f62bfc189848882cb1ff45834151801e1adc0a8414792f61f9a09bc95907c504d671c857c82630a5c3e68262812b2bec04a81310526133c0fc88dd15ea13ec2ee860a826304d409b800d159a158204ac131026a04dc40f80950c0a1dec0a38b02812b2bec0988135026e18844cc881f000218143bd8095001a2b342b0409595fe044c55384cf0c261d2457b809d0532025410083d911ba17743058af4812b2bdc14c8b0508760e442678b2f1132017445c826304ce025417d807f08fe1c840bf83c307760ed4518842502ca0a040b48286879f0f3c5b783d28f4f031c3d3486784a6219a351c8010d45228e408834509ca2a442fb8d83145a345413d48a19e4a28847934897949e16b2441ca4b0dfe183e4e68e4a8c1b09fc3d7826486e725641b94033907200cc49c452b8c1e031430643ed95f228bc1f645138ea61d4442088370ffa256417e886310d214ac28947bf872e262c3df40c981922784695857a8cd7358c57e85a70cd616946bd85ac890f094c53e848690b714b459f4855938607c42d6480f89d608dc759477595f6018c14c807e8a972bdc65186370b0513962c88533020d07862d685330b350536517877480272bec00983970e522c244c58b0b099d004e584814d15fe21340f0801313c627744b6888100ca29120a6cb0913162c2c2678397178e279400981e1109a2bec584843b12da203c2c785950d92278c4ee888100ca2bf414c8409029a15b4505448995fe1adc55a41e1901e122457f885b0a962c0c42a884d09ca220c1cb81e0910705640a787b890b71654364485589ca0e5c3948afa8a9713941cb8855101e122457f898b16161654364828b16120bd4160854a90ab1ca457d454b931613941cb84810796004c58483bd95f60a641de4489901e0e5c272898b00262c2c2558b090a2a213417b82f503fe0b1c2448b0304a6254c27388fd15aa252c2ee8aea89cb262c5858b09099d004e4f189df15ee004c27286c880272bdc4c58b0b0026134c4c6898f0ed6203c5c485ae80272bdc009898f072e262c407898d0ed6005442a4013931e2bdc4c6876b101e262c1cb854b0026215614581111616165c56b8aff16061adc163454b93ba278c584885505160e5c13e8b09108e152c17a850090ab10ec57d42699612133c28084c305ee0bd40de82c104d2021c13648498c8a1dc241ecb0b099e0972407c9df0e911f3e2bd85ac8f87))))) (q (q (q (ReplayFast.packedGroup 6 0x148207fcaf7161201ac3998b03159a2c2c569839110ea03fc0fec61501120b7207fc0ff0f31076e58486fb0bce046c13c817f013a01640ee87de81ff1b940358af700c62c242208acd16162b4c57c8a2f0cfe1ebc3a081fd1a2a227465281070c8a0b6c57b85a51af22b345858ad315f21ebc1f68c8f11462c246958a2f0cfe1d0407f8b9500d61b940818e2f1c6e1a5c3998e810c4a19741b3866709de082c420896d072221d478a806316063d845658f350af23afc14b87c70df60eb44aa895108a2034c13a86d30a621b7c117878103b622341cc817f102e13a408482891e02163c24a87130c2d07f628a8087077a0a64185817f1136298c52b40d38dca19fc3d78761162e2a142a7406b95a62b2c5ca8af90f5e19fc517857912da21040fe806b03fa21044b68ad315962e5457c87af0cfe14a42bc86e50f9a165c1028ab30a0612e441280d30b72161c2358707089508160fe8b09159a2c2c1e08733160615941c887990f9a1b943998b03108225b45698af9145e19fc3d783ed0bd21d041058045010e1bd4126860280d701ac25c88250d221bf43c385930b7225541fc862d10b217bc10284991532242a035cacd16162c241c8806a8c6b2a7431a460383ba18d4301844a83fb1ccc581884112da2b345698b9516122be45178af703fa21044b68ad3172a2be43d7867f0a521b9435c8ab30a0612e4412860b0b0e0a0c10589550b2a22242aa845107d21e1c38346b995ee1ccc5818d2b159a2c2c5698b0908760e4435c87eb062605ec25586b7079a140235cc733159a2b4c57c87af1d7e38bc272879883fb2bfc2b288250b722224440895510a62c2c1c889cf00261fac18984e303fa290a348caf90f5e19fc412884112da2b4c5ca83ed0416222422884f88acb2c2c5698b0908760e443f5831302f612ac35b83cd0a01139674085811c86345444e8625194a041c322865d05b6199433784ef1af2169457b8f6116163cd457c8a2f0cfe0fb43a08c8f01fe228c1738e3704c23a247518b270d2223fc27e81d109d616dc5328399169e02dc272439995ee20446528d630ac90b761cc82dd04f90afe57b8971057d1a8e4588ab905090f0657b8971057e133c049cae901250d8e2678a26857f2bdc2ec82be846f172c305419f9d023c547b08e89015e3a8c5938f010d2223fc51a8aff0f9a165c3728b0b06c63a543e083c11d3a180c3ab8eb3033e08da34fcaff1af2169439f449d8b02390c4de8a6f1e2a2c1426d8f031ec238dc13083f1015e167c74a8154886b1ff420d403180621d2a212c421086a106a1adc52d111d055e0fa8156864f0c9c71b423d884a12741ad823c865f2a442d2832e8cf71ff41ac4675873e0542334ce2f1c861604526435992a60d62235c3ff08d518f657b8811194a2c340f0461d9c6e0982307cad3106d17b6032842c8b8f214c42b84e28af32b142bc45b9907e082a29cc0610a4109563ed898104a9135e57c87d51a2e17dc5488a2d117a360a1f8c6b50c1e1b1a1dcc53111422c5a1dbc4d706dd0ebe02b850885cf390c52c82e686d7360c13d84871401087671c8e4b04390cd658585bb0d721f0447842e78b02292a105c093161629f43798acd0b7214341738995109a186a049c20b012607e2156c5010662104c1cb86ce8417082c0498b09072221d428a82f5058109564b481f084172bfc2d28c8f04de095468a80c90c8a024c39886251af2197c33a8367041634ac2bd8af90cfe1ebc5c0853b0a72390c58487cd1e6a22a457a8511106e213441886690b0229bc1568511109a22a454687c30a9d0ab67408a4b11c20ab43a18ab30d4a1d1c4f58448855b213478a8f611d0216043fe8e2f08760e447218ebf07722c0c57f8495075e0e9c1db8b03092a2be433f87af0bb22bfc3e688a908da13e44a1835d07aa12b44ab8951159605fc413833514ae2c8c3a881090ec20dac10b8747067208bc16185c70bda1c344d586ad05590ede38983b687733c0474a8ea107721a4474e886b1d1228547258e3707e20e1e57f85a51af228046c18a371ac616b212ac20b0a722c2457f87cd012622a441b87fd084e095400986cf156628a212ac0931152082c57f87cd161214e421d861d191e09bc6958d330faa16442d286751c8620c41c38e810b02292c32287310c4a35e432f83670cd213bc41b84271e0238bc79a8f1504aa066471b8e4b142a18f212ac0650362142412a463d9d7e238445f461d8c7a2bfa1c3ca8d041614e45848aff0f9a024c4548391106e21043e187fd084e254c405838710d221bc2cb8a5707821c940bf861d0e022352105c20b15ee2c240328a448417024c1058b09072221d428a82f505810fc65a783f1016e27ca272ceb31d2a3a7211acb09040608d2105c73301261a7c517867f0f5e2bfc105869f00ca20dc0d88b0908762bdc3be420b9a2a14a40b1849b1d7e3d847408e43194a323c57a826f0416139432282db0bee38bc4de85811496189432e83670d0229bc57b8d2b01fe38dc7258a151d123a8c3488b2712da2bfc2d28d7910223cd447f837b1d2a3a7433d84eb0d460742360c96d0d47140c4128ab3121616543bd467b9d6616dc05b8b01169e19ea34fce43012632946478af504de082c272864505b617dc0cc8a590b021ccc7408a4b0c4a19741b3866714de2be43ea8d1715fe16946bc8af71022) (q (ReplayFast.packedGroup 6 0x1d3c003812f010e0472057c00b1a2e2274322865d1c5e0b6c33285811c8619bc3998e8109de2bfc2d28d79005e2c2c420848f1ec21f542bc8087145a135c0cc883115d238dc37a80ae823b194c2f582b681a72c240178545087607540f58d2b001601ac68b889d05ca191432e8acd16162b4c71782db0cca1604721866f0e663a042778b0312da1e3457f86e500ee3c0442085111e6a2b2c5ca87d50af222ec284817f0056295c1d687530a261d3c3aa87510896323c2bd8a010d3e26f4334873316062bfc2d28d791c5e00bc5858841091e345c7b087d50af23afc51681991c6e0984057819f04b214c418840d195fe1b94584843b172a079c068896d15a62b345858841091e2b2c2bc87530a261d3c3aa875105fa082c225879d030208bc0e6886281a3295c0bf88c311760bca057cf151d7e390c13087331c961b1c74080af0d1a3a243ec8531114227244358ea3164e2c5c0a488ff12a21bbc0e88c8f09d60e6458085b680d700bc5668b0b15a6150c035840b172a00bc5848acd16162b4c2dc82e113762bfc1e08ab30a06161c141828f0b2a03d4051805f0882018c290841b03620542051c96d10820faa035ca2f005e2c245668b0b15a62e541c8843b106e144442081b100d622a43728aff058e1ee4581406b80d61aec35786ad0f0e056458180a302f612ac08b80d1058d028e5698acd161620dc0d881bd037e2c24420843b145e2b2c5ca857915fe0f0445d817f14ae144c17e886510c620044ad82830a7a0b0c196406b805e2b4c5668b0b106e06c4584843b107200bc5848ad3159a2c2c41b81b10722210421d867f0f5e2bfc1e088bb02fe0474584843b005e2b4c5668b0b106e06c457f83c1117605fc1c88841145e2b2c2bc86bf014628bc5848ad3005e2b3458588410d7e0564581883703622bfc1e081bd037e0a5c0f785fd12da1ebc5658b950af2182c1ae89550a7a254416180d310fe168c03540a394ae0a64289874f05fa09a4105879d10c608bc051411d962608e4105852d0f1a295c14c87530ea209a44b6844a81a30f34381406b845e1b6c3a3402f80d605a40178175005e2be409d840b01a21ab4469896d0b5d034657c8b0900d61ccc581816315fe022430a85b300c600bc3d7867f0a5204ec20589bb052628bc08185e9010e1e8402280370a420eb413e82c5077e034455d88d315da04720bacaf7157505a65858b3511c22bfc3668af681a3018c22080d082c700bc57c813b0a06102c469896d0b5d05460eb840902fe0a5c3ef413b961201ac3998b03005e04ec0fe8af7157504ee09d802f12da16bc3cb413b9612133c017884112da2be43d7806b16122bfc1e083910e662c0c09d8628806f018c17b803682772bfc3d480631612110414c87290616076a051c95101a501ae0178af90f5e19fc29488410e6e026457c87af0cfe00bc420873700d6102c37e852913761b24141861302762bfc149896d104a27ac30c888081332c2c37980a480d7210401780a315f21ebc33f8a2f12da21045848391087601ac20e882701fe05ec25588f1066e00bc39b8af70542054435686d10dfa161435188b100ca0004152809910320c5c444844b02d2216436a84c5057105460358b0915ee0a8457c87af0cfe28bc4b68841072210ec20e8827005e17a40a88859095d054630c888880d700bc42080a3005e25b403585af0f2d03fe44a8163111101ae5848d2b099e1ccc57c8aff0f5e126c75f8e2f09c900be5668ad3172a2be40358733160603fc4b8840d15fe11442058205005e1e1c37e85b908ed00be1028af90f5e19fc5668ad300d62c243998b03081a2bfc22880ff161628bc2f48045005e0e5c1cf838502a22b345698af916121ccc5818aff08a228bc33f83070f5e0fb410587410a52102c4dd8971161607fc17b85b3075a0a3c20883bb0f820dd4144858d031a2094487415182a223ec066415196122b34585838515f228bc33f8397060e0e7c1ce8ad30f5e0fb410587410a52102c4dd8aff12e22c0c29086b7075a0a3c20883bb0f820dd4144858d031a2094487402f95a62be43d783ed041628bc33f85e902062b343998b0308a2102c4b88b0b15962e54294857903160a8c00a8175136e054414184c3109a0ec401788790b26145c4a88535150a0a5c135418b95a621d457c87af145e19fc3a08529159a2c243998b0308a2102c4dd8b0b031611ac1d685b306960a3c36488ca84d7110c1354205959a2b4c0358af916121ccc581840d15fe114420580ff12e2110458587af0cfe28bc0318615011216cc102850108261bf408b82ad072e174416e836c840b2be4584806b0e662c0c5668b0b081a2bfc04486150b66018c517867f0f5e17a4022820508d72b4c58484410a0111465858b0907221fac43a852a881b03fc5848acd16160f04372806b0e662c0c56983910a2221d417a823196160ef41608231090103fe57c8b0900d61ccc5818441159a2c2c5698acb145e19fc3d7857915ee018c07f8aff0c2a02242d981fd0816114437e8501022e0ab429082dd006e01142f786df0db21b54144896d0b121032228caf90f5e19fc5848acd161601ac3998b0315ee03fc57f80890c2a16cc0318a2f0bd201141028b0908822b4c13c440d897610320fec31303f903fe07f8af90f5e19fc29486c086db0db414442dd95f214b43964205806e) (ReplayFast.packedGroup 6 0x191416d84cf16162ba46478f351d2a2bfc2d28ca5063a35e40db8af71022001c5828e811e0601dc4518d151c5e0d9c0f5866914e2047427781bf055221ac71b82611d123a740e388ff04463c1c58f863f14ca34ac1cc407195a608e2036caf71616001c5828b09070a2c0c24a843b01a20a840bd84ab066e22c4189852712da0d74047807106420eb435b867500da0ea419c40d196162c2458180d302ba0c8c2678b0b15ee12d40bb83bc80e32c0c58584950286034403841e983da000c0f4415d9616001c5828b09070a034c581824f02b908d60c58234856f05d41aa424f85ea1fda069c96d1af2329418e8aff0b4a06dc6958f35161210ec0038b0509b63c5457b88111d7e2c2c781884104d213d432287e712b2323c586865b05521a7c1b381eb01822b4c2c08d79063a2bfc2d281b70d3e0d9c0f58e4314b229bc74a824e8187109c30781c880370c841918385075a030c25a85b308ce006c06940c19e6a0302154cd791b062bfc2d28af71022329451b8d6303c105765858385099e21d40ae42a780fe0a12134c107017a345464784270c1e048a104c127011e0a94078820904ea01142a4410180061ebc75485b5065219e42f1810101e102f60838533017905ce1e9817304d1093e7178d2b1d022c0c57f8d790d3e16946c18669037e21ac34c818b056205d42b48f2d138e23fc3af81bd1d523aac3ae8e9d069a3a240f882611c6e28dc313824f1a2909ae58189150eee0ba4074827b04d50a46783822284f72c0c0478353021d09d604781270caa223a135c06511120fa41548269850a0d34468425983163cb411ac23506a9090e72185811c5e0c7415a81b11a2a041c3db86650cde13bc6b687af029619e405b8d2b0d0a293c4358563065e19a43af88ff03a2067c1aa818d0ad23cb40e68f0702ca16143d986d51d3a16747448c8f064e09820fec86b0cd21a643af819f11fe271c0fe423d8eee1a1c38f8791091901ce039817484730ac411ac56902e908b60c6835484473c0c58281cd0fc615a40ba8355004f009c0e884da84173c1c0e641eb9c861604337415582aa0a220f4cea91d5607ac1a8834903d1077e0df8e9d10d606f434c88ff033e271c1588f2d03bd04863a283c512fa2ec4090890e840b1a644e3819f03fb3cb41aa81df8ad206320edc8e711d21da20ebc3710d3507561b88f1e83a3236434d41cd91b23c7a0e3cea31d7106fe750868e837b3a8475c41b78c4a197a005c00b0cbd06c6312865c834f002c32e419f9ebe1a820c7cf5f0c9d06367af83aa83173d8435041819ec2193a0bacf610755003e0078b0482a32a4c19a4117822e05420b4cb59046901060208af882c7198c57e41598b8a1c720aac85b15f1054e13a8242827f131c11e405585ee015209dc11d0b4104a637c8566823b032413d402f805e0f52079cf6115fe16946bc86250cbe191416d86650cde13bc0aa8a4b137a1a7c6b18d6c81d32bdc094805705d1034e22383d081a30b2435b40c19c5e127205ec3450b2102be277868c81330d1c06040939c5e1872043cd2b149d017e4bd888880b70fe4276888a805f1f0454d8a3e801f19f40db85c2800f001c0078af71575003e58480af005e003c1508007010e22bc58580890126016c0ef844100be18542fe85b30e3214841d682c5050a0efc04786f1108210640d681a901d203cc3558098812700bc0078087000e024a057c733160502662ee894481272094205884112da0a842bc8585148a079c03283f908d208b44488a3b139e27ac1ff86e30bc2234c4dd86770c2617fc3bc87850146153c3088a85031e2c5a043c02f000e003c420873712da151421d817b1162021c2f0809909560e4447881c8810f25b42d7400f800e003c57b8aba801f00bc0078b0900be2bfc59a8391099e0d8c17a8728802b129c15383e4801f001c00a8aff166a003c58484ce802b2bdc55d400f800e1bc457f884112da1b94105800f08160fe42aa801511a6151c345878514ad003e584802f0a8a10ec57f8b351e2a001c3788c8f04de1f546958d330b22191416d849b1ec21ccc7408b031082160472185a5001635e432f8ebf1e6a01dc7808e2f0cca19bc2778273038e021c516813f128a17dc0f5895b0cd202f44c18a031d2a3a82003cacd161600bc0038ad30a85001e0078aff057e001a035c9590ddd001e0178b09172a2b2c5698acd1616003c003801508822bfc559806301f6179437285790026123c367884100d60a8c18f86a505121a940098aff156625b441283e9111a28e44f58a570fbe1d842ca89510776218c0a9852280d72b4c5668b0b005e123c5ca8acb001e001c00a85e5002621041118b030af22c2402f8b0b075a12d441b842b08460e44420851108822bfc559806301f61b944b68825061601ac5858391052e1f3408d86ff00b2069a035c6a507d2223451c89eb14ae11243b081db05560a9c14884fb0922147200ac02f12da210441283f911022c240098077139e171c4aa4007805e2b345858ad30a86003c57f82bf161200bc5698acd1616144400382f5072221d41b1400795fe003c5ca82f3000d003e5668b0b15a6024a003cb09005e2b345858299000e003c00a8362800f2c2401785450f1a03443998b0315fe1b9456980771e022b345858837087601ac1728f35159634ac0ea81eb01a606a40d680af0f56))) (q (ReplayFast.packedGroup 6 0x226a00acaf705320054160825b04da12843b7889f06be0f8a006c06d159a25b4420801f0012003200fc06d159a1ebc014829312da2bdc420830511062c0c1ae8007160a00d400b801f00420a9404781270c9213cc21b838f04a2019418a804502ca1e5c2f4810d0ce60fa430d881d111100d603a802902f62c2421d8007160a2c0c09f806d0de62b343d7829312da2bdc420830511060d741be89430f2e00d4266825100ba10ec5828527147e2afc41387c1094a1b0c0258421113e03b40778045065610a201acca5063a2bdc408806d1106323c05e864516122104566896d000e2c141be830500520a4c581813f00ea250c01a8d15023a166420b87971d7e3a540418b03099e125402486928107136c78a81b106ba3a0478181651ac604ec197836703d613bc041862302021a1479a81fc810710ec0038b0509b62b34149896d15ee2104182837d102232947818527147e2afc41387c1094a12c43bb8f35084a095444f8243020a0ba2006c7371286003420a407580522c240038b05160601b43798acd0f5e0a4c4b68af710820c14441835d12861e5c01a8083054a023c0938649021e0e3c126825100ea01140b28805021a1b0c1f48274810721040368acd12da001c58286f316120df4581835d11062bdc18280290526250c0bd843b01061334128805d08762bdc5818b050a4e28fc55f88270f821294361826b025a04ac3f6804a81072c24420806d159a25b40038b050de60df4581835d15ee0c14014829302f610ec09f88b10876210457b8b030a4e28fc55f88270f82129425886c3084a227c135405d8c46015c57080ec8097020c4d9404982f610ec4b68af7159a2104182888316060d74058846f066e23c407c83e105c60efc025808b002e023c27980c301e20174024408b887605ec47886a280e32774547842c8053329457b881100da220c647896d159a210400386f316123a0457f8aa90052261c75f896b0e6e250c1f780351a2a105c74a831d017a191416d8d15023a1a7c79a8e2f0cd201c2040c75d04a901c67218581063a02f432282db0362199433784ef1a2a04746bc8d83160a136c78a8aff0b4a3c0c0ef8e8904c238dc51b8d6303c100a60368aff15521694652831d15ee20444418c8f017a191416d8d7912da2c0c1ae8b090de61ebc7408007160a133c451807102ca022c05883230f2e00d43c58d631a2a1b2c2cd813b1c5e19a479a8511146e38dc1308e890102023c093838f008a00a42f4827d02be05dc1c6408b80da2b345848aff00e2001c58284cf02ca35e46528af71106323c18e8811017a191416d85a511462c0c08f8aa912da2104182835d0de61ebc7408797006a1e2c6b18d150d96166c09d8a3705ce3cd47178e3704c23a2410480819a2a3afc584806d15fe01c40068007160a133c26d8f151d02329418e8af71022220c64780bd0c8a0b6c0d88d790b4a228c1b381eb09de2b3478182551d2a06fc43586991d3a071c47f89c71e5a15a432582b108e61f847838b1f0c7e2994695839880e301b45668841062901b603689710bb201c456985ae80e3020458480711616001c582838516061d6c0ff82c681032c24038806d000e2c140408aff000e2c140388b0b00da2c24267844108260bd41c288750dca2c0c118408196062c2c57f84cf0882104c17a838510ea165c3e686e512e2176447581dd058101c603689710bb22c2c0038b0916062104038875d01020a045858b05070a0972040c5811c863afc5828b0b1d022bfc2678ae91e6a3a5403f8c8f04de01dc7178d15019203ca038cb091616001c582838500da17644208971160601c4140825c80e3160472189710bb22c2c5828ebf15fe35e437285a50f9a133c3718ae909f22b145658c8f12a209bc0db807100fe01dc7178d150192191416d86650cde34ac2bd8a010d3e0e1c060407f904a051a038caff04aa18d43c0406d96122bdc038806d00c62912036c96d15ee0a645858b0900e201fc0458af7024e0a94010801f002e018c0368b0301a60c8404084dc81a72bfc03f808b16162c240388af7024e0a94010801f002e018c0368007160a0e14581849501a60bd416482df067a0d4c28540d395ee17f4040caff15661b9457b87af0b5e177c2ee8081105e0ba404e881b104203d414486fd11a61b7415186730e32040a045caf705322c2c0038b0516120e140388ad30882104c17a807f15ee17d4010801f002e2bdc40f867080ff2bdc14c8b091616133c03f8b0900e22c2c58183231616001c58283850ce22bdc2fa407f95ee0a640368aff1566022c03f882510820c14074407f95fe2c24585806d15662bdc03880630882001c5828b03092a01fc14288d1069a1502011c2a7004626ca045c07116062c240038b0515a612fc57b806308822c2c1c284130616046c02c82fb00f219c2041c1711096022c04140d18a661aca038cb0b00e22c0c5848007160a0e1441e4071800e2c1426d896d1c86329418e8af710222c2c5848ebf16063a047818aff1af216940db8e951e6a034400b801f00421d7471788410b022ba41348d2b0186323c3228b0d1a2a047415482db0d3e0b9c52c8e370cca07ac3af8a6f04c223fc3428e8909fa074474e818b0f663c1c0e682230fc601c2068c06d104a25b45858aff15661ddc12a8007160a2c24652831d15ee204475f884104d2) (q (ReplayFast.packedGroup 6 0x124c57f840f04fe22a40028037160a2a3402340498cf6106a023c80315f2072c33d8836806f001c57b8299018e124c57f840f04fe1d644548391000a118c57c81650d2a0d640a485750b5204bc1e38120806b160435a401f8b0229ba00dc0190f663c0451284db003500160038af70532031c58483d9099e1d64101803508fa0b2c5848035006e02540038af70532031c267849315fe32942318d15020e1d641228e81063a19143c785f705ce119423e847f0452199c27785a51af2103c13f8d6315f220446d38e951656027c004896d104a06fc1418673106e3cd4695843b0ffa293c280801f1c5e2134647858101fe38dc75f855709ee012c02482610ebe3a2447f8e9d06f600440eb8f0903aa1f8c1c08f290c8e00147814037994a001c57b84631a2a041c58480c7099e1d641228e81063a19143c785f705ce0a640028b051c5e38dc1308e891b4e124c57f85a51ac620446bc8af9081e00d423f846502ca007c647859b13862c0432081c714e2136c7818f150452199c2778e95037e18fc1b2851b0d32271c7968f3507023afc3f080111e0d00160038af70532031c584840f04fe00d42318af9099e1d64454855f0586124c57f85530ea219fc38b843b08ca11f423f896d071614043fe884d0aaa223c29681090896001440b8065113603dc49540359612001c267803515ee031c3ac820305320f642d98441081e1c2c0b4846108f600dc02a80df01b6039419d833f105e1dd405c8ad0806b32940038af708c634540838b09018e133c3ac82451d020c74322878f0bee0b9c114866709de3a540df8047104a0a644b68035160a0e144208f0309263cd47178e3704c23a2474e81c706ca01340fd816f1d7e012c027404d806a3c0c652800715ee118c68a81071612031c2678759048a3a0418e86450f1e17dc17382290cce13bc74a81bf05322c140238e2f1c6e09847448e9d038e0d941c284251e6a20945818841092a124c2078af9009a3aa4755875d0046012c496834d087e052c00183c901460a14089806500f9013e47f87b3002d013652d80171d7e1eca025caff15662bdc14c80c7016e03a201ac047104a001c57b8299018e2c24207827f08c62be451784cf0eb225b433f884101fe00d42c08f35194a345408382451d020c74322878f0bee0b9c114866709de3a540df849315fe143c2d28d791152358c4088da71c5e3afc71b82611d123a740e3801111fe0dec0eb818b0fde05d42b48f2d03aa3c1c7848f011a56012464789590e1e1bb44da8764809338bc74a8e430b3603544e18b4f160202dc4e04047994a001c57b84631a2a041c18e86451612133c3c780c70eb217dc11482450cce080c14c83d91e6a12d47178ebf093a3a040038b09099e2bdc063875904060a641ec84b5194a118c68a8107048a38bc71b82611d120c74322878f0bee0b9c75f8f350452199c277849315fe16946bc8d63006a011678a8da71d2a06fc74e81c7002223fc512837b0d3a00640c58f010fde010626d8072806b3454652808680333a5478a8e9d038e23fc4e3869d003208d2014c2dd1479008e7548eab06920d443b7401f81ce038c12084c880371a6412c40199e2a3cb47978f251e4e1f6478c83f30af9005e781829080233a0458187b3163e3aa4755875d0c7e0d3442a8b00800f1ccc003400d8e761cf44854007800e2c14006837d1611003600889710bb2003457c8007160a2c2421d84270a3d0056142815b04a60542008c007160a00441be8b08802300340038b0515f2004400b8019003a2c2421380408023003457c8007160a0044584842707162bdc566896d0876003457c8007160a109c00a8b0306ba1bcc00d85cb0a3d006e2598b05084e10ec187843704a6047c5718150802b177428f40119616003457c8b09000e2c1403b84ce801b01b456689d500da1bcc5668b03000e2c14584800d002a006c027801f15ee2b341478089002210542f087b4803f007c2678af113362664469896d0b5d007e1be8af700c611042d882ca803701b45668007160a1bcc00a8aa515ee00340318b0908822bfc099804f05320a5407d8775003e008c00d84cf15e22664469896d0b5d006e57b8063053213741be87af0e22130c3fe801a80472bdc002881b0465007e3cb87890f6a115404e898880371f440aa4015801a00543668af6802b2bdc0068063161201b43798acd000e2c1457f8aa9009e0054093850715e602743c5855b0779005657b800d00c601b457f8aa91612110407d8007160a2c0c566811f002a094457b8299000e2c14027806308820df456687af0eea137400d8acd009a011c57985cb0ca5006e01187fd15ee0a640038739054e2214002815f12da0b742d782890f2e2b9200acb0900da2c0c0038b05159a2bfc0068e2f15ee018c554844101f6095406b813f0532013c2d28ca5063a35e40db837d1082005474a8711084a345475f8123020e29c4647864514020b6c34f86650d023cd457b8063000e2c1437d801b003d00565848007160a01b41be884116062b3457f811f001a38bc57b80631552110407d825501ae04fc14c804f0b4a329418e8d79036e20441278ebf0246323c05e864505b6199479a88750e22109468a811d1d2a1a7c3408015003f2bdc4088ca5023a360c0318441000e34ac26e8627146e38dc34b82d31d523aac0f4834d06c2) (ReplayFast.packedGroup 6 0x3c223800711ba0a4c5848511106e0e4417a81dd05ae05fc00182eb143e17743008097034a230a001c0050b2e000c01a8b0510ce001c58488370ffa2c0c1c881dd15f219fc00c88dd05260b5c0bf800f0a220bd4426828d05360a6414b8971088e162c4398827079e243407e80e1102a01245828af90cfe05fc3fe8b0304fe09dc479876f009a06bc21782c30692074c21880b5008a0d02024c2650bba025c4a588eb08ea1ba40d98aa3100221740ce85f0808b0b5416740418afe013a00ccb05100e084c2e18227121d000e003803511ba0a3414d8293000a165c5818971001e111c1bf84950d62077424184a105ae1bac3f4817f0096209c00183cf00320f6c40a4035801e080410184b4803f0a5c57f859712161f2402587a5030e156200dc9c9016e0e0a00ccb0306fe125438988730b16209c13d852702e5003e00280071612004457f800f00fd00460fc89a2801f00142cb80071612133c1c8897b0022118c00f88a91612133c0088077160a09cc41b87fd0a222134002801912a6095c546880b0e2a1c9400787f08033001c58484cf0a22213400880050036091404985811c8638bc6d385a51af2118c651831d036e0da43378d63056a0b6c50b89bd14de22a403b8f01160a09cc75f8597072210ec79a897b1d2a2c0c7408669037e21ac744801908fe119455484710fd2162c41383d7121a208c0bf855b0c2e0a5c3a88247019e14dc05488c6803f0bac46e85dd04ae0a5c02481671606077403a400f8ade003a00dc00708c6328c18e87d51a561aca008ce43000e2c2426785811c5e369c2d28d791a2a22740db83690cde3afc0028597106e1ff41c8897b00aa323c06480110036004458280071b4e345444e80051612133c02a8c8f0192191416d8a171c86160471785a51af206dc1b4866f15f23afc2cb88370ffa0e4421d897b11520914060847f08ca2aa423887e90b16083c41383d7121a208c1d1817f0c2e1dfc3a8810906b2000c58187f50679006e00d88dd0bba031c12b82970092059c58181dd00e9006e0038da71a2a227432282db142e2be42cb897b04c618343ac81311ac635b452980c10dd62aa41768607009623ac296819b0ed500460038b09099e16047218e2f1b4e16946bc8d15113a06dc1b4866f000a015464780c90c8a0b6c50b89bd14de2be475f85970a2221341c8843b1e6a25ec74a801b0bba031c06682570372328c5818e811a5619a40df801f160616946d388a90402091416083ad1ac6004405480ab08ca2aa42388a7d067a22d41eb88230b160b0c4768536803f23740ee82970092059c03a401b95f219fc0038b09099e16047218e2f1b4e16946bc8d15113a06dc1b4866f000a015464780c90c8a0b6c50b89bd14de3afc2cb88370ffa0e4479a897b1d2a006c0038b0915f219fc26785811c8638bc6d385a51af2345444e81b706d219bc0028055191e032432282db142e26f45378ebf106e1ff4288884d07223cd44548245012600d400f8d1500aa323c06482450126358c4548af91d7e133c14585d700920c6416087b9081e34ac05680a91d0209fc2bd8e89008a11942af82c31169007e02b800711522c246d38d15113a00142678055191e032432282db142e2be475f8d79106e1ff4288884d04fe007c13f88a908fe119455485530abe083c2aa810905860d6a00fc04112a61a5400f40578f4e15bc02b88a90b2e25ec23886050fd20364176882700b9015e02089530f22202c3d6815300ae224403689848037098c3068759026201240268d631ada294c0498035037e01d4554801a80eb181c49b804a80db2a7455883fc80bb265c3b54041819209147218b09099e38bc4de8093006a3a0474485811b4e169444e81b706d219bc5378d631e6a0114695857a803707745818e7f0b3e006a008ce810cd2024c7448e951d3a071c47f837b16063c54721801b00823aa47558a25069a249c2c1801080af165c1078a3280ab16fc305404f83020ada020cf150d3a00640c58f0100820d5200dcf151d2a15843af88ff06f63a2474e801a809b06140be85ee80972adc490404992f6175c29d8096808f174c3c9400595ee001400380c705322c241ec84cf0eb2080c25a4005800a133c584401f839628bc38a87f0800b007c0038af7018e0a64002846315f220945848759081e124c454827f15fe00dc5598643070a25b4420823c806f1d444bc401f803e2c240038af70532031c20785bd000a29fc2498aff04fe1d6423f8463006e011c582401f800a001c57b8299018e124c57f840f04fe1d64454846315f2013c652800715ee118c68a81070452369c18e8645018e0a646b187b7142e07ac5848759048a390c52c801f000a167c74a86850096116c236849315fe103c13f88a9072210ec78a8af909b6024c05d858102ca1ad434a875f009a001c57b8463000a031c3ac88a90532103c13f869509262bfc57c81cb0091013678183650d3201242d48a8715163c0c26d859f1d2a2bfc2d28d791e2a358c0038af70532031c4088ca51b4e0a9448d85750ea604bc050848b1562057c0268057060625f4285882711ae05fc52b81f309321cac2978c8f0b36270c5808e8b1d3a296c4e38f2d03021fbc0ba857f0fc23c1c75f87b2809f2c1454681cb100628bc1ac404d8a4e2aac25680b30769012e0038af708c6031c14c8b090eb2)))) (q (q (ReplayFast.packedGroup 6 0x285c33480c310d635b41f784031e6a12bc5618ac7194a2bfc6bc8a530b4a024c74480c511fe009c0688b01138601ec57e8af516162c2457d80df115221044ac896d09a20004552800900ba2c1403b407b95f2345429784c1016501e657c87bd0a5e21044ac8a7d145e19fc2a6871708bd017603c8b0a80032bd400f8b0b0c1617242e0884112b225b42688f35161212bc56384b715ee3afc7408da70b02390c57e80df115232341378afb1a560a6421d87b1000a358c06786450f6e0c046b68a170cde19a427780c300ba07d40fb83131272161413e807b00021ff40d48a4115f219cc297876308020b742ce82150ae62cf202ecb0b15fe294c55480931d12031447f837b00ba01e653e86a907ed019e420806a807315dc546831b11ed007e01c8b08802f007c00b40398072037c10082030b662d6428a403995ea256401c8913095d00e601c80ef15f62bdc22080df077a01e414c80a70826019c02c80a0812b094c39c404b9616262c2e7403995f62bd457e8b05161629f406f88a901b61b3414c8aff0bfa03dc57d8b0500720a642fe86cd15fe018c0258441161629f44548095152e035c1fb839710ee0b2c0d4806704cd03de57c852f145e19fc3de859d05ba15b42a88807039e070a06dcaf515fa2c1404a8af715ea16fc582895916162bf406f88a90632101435480da81eb2d543fd879e80e734ac57d8af515ee18dc03940f38faa1f3a078cb0b01e21732076cb0b1552244c5a1808880732c2c53e86f3159a256401c81e509c216ec484815881bf2bd407680df11062c2a078cbc90b7503b657a80ed15f6182c4ac85c10eb2244c25740ef95ea02b457d40ed95ea2bdc2df860a81b72c2c57a8959160a29f43188497050e0dcc18c8b0915862b1c426884501b600ec4a3867707ee17cc54a843906621d9c10c884f051218cc29f40e99616181409b85c90b8a251c0524095961629f404a8aff0d9a2bdc4b8829d1611039e5858a7d076503963d989cb01a1038e0a08afe81bf039406f84d310822bd44ac80e315f5039657a8af71082107a071c2990c721932070c9c31602034206fcaf50de2037c2678b0881bf210457a895909522bdc4a285c11349036e57a8959025218bc01d853f0cee2144427880c81b3143c58240d794fa092c47a80390d51035606288fe81a7136c78040d18c822d72062c505038d030e74a81be80e73234651807303c1030603b8b0881731e6c57f40b58b7e04da059c44f0b3502c6554858a815b16fc46d891316121104209884d06e5029e5848441014d02a615a81b08073045408885c90071029e2d9841281430c34185811880e732342a58af4803f3c1c0ea80a1003e062c78a83550a1e01ca051c21d1d1102860e8869d0a1e3c52013cf03160a3c1c0ea87e30ad2063401387ee812b2c2c375808881172c2c4d6408996162aa448c40878ea6064c15e408596162aa42dd408396162aa44c8407583c601d203ec1070cae032203ac299075d01b62bd8657149d018613786570639017678a8b051e06136c1024057831a1fba014cea91d561d741a6892703e200a2026caf7194a204409d404b853217d2022c1f5135100fe3b58660806b08941e6402985de18aa00fc68d0f6621ac783869d1e323cbc11a4011814e218a007c2d906b1001606880c88007007c0028003001e001c584801115fe097c55985970882133c4b88273009600fc17588dd05ae0334065809702fe148446184c304f20694300401f95f20014001800f000e2c240088aff04be2acc2cb84cf006a2c14517867f003e174c2eb804b0ed61b2413f82a30d161b9c36782d70212080c12482dd059614e426e401f806a2c140028003000e2c240088aff0b2e133c4b8802911ba0a5c14c801e807f2c24267820104060b2c1ce803e80532be433f8a2f0006001c584801115fe2acc0028597001e110426788a90402080c16585b3072e0e7429082ad0a4a018408b804515f219fc5178aff000e0a643d383dd00510116022856f018a00a613f8028806b000c0038b0900222bfc55980050b2e003c22084cf08260bdc17a82c111ba0b5c14b82990d1600d200cc01908e9011657f859712e20112025caff0bba1dac2b7868b0fbd01266bd8849068610ca022c167160a2bfc55985970d8a28a435e881b09c6085c487403595fe165c4b8825f0ed6007e57f8ab3069e1f7a001c003099e2c2200cc7cb0fae2c5a001c007006a000c57f89a31611000e0018035000a25c40078447000e165c46e829705262c242888837072221343fe89531296177413282eb04fe2be400c8035001e14445848391106e111c00f87c107ce0e8418483d6803f000c003803511ba0a4c14c800512e214444268953129617741758af9063220dc3fe8597003e181c49b4019960a2a343d687151016072c10682890e022a8c3e0830907ad000e01a800700922c0c01a800512e2003c22380070b2e000c19088dd052600641758a1f0bba0e6c0bb8601012e077416b88c3034a106a00cc007006a2c0c001832311ba00144b8800f088e00645848837096a0e440bb860103ba21cc41383cf01c2021402282650bba21ec04b404995fe268c584404584ee10bc0b681608033001c01a8b0300060c8c46e8293000a165c007844706fe077416b887302fe209c1e7883703760e943004003800a165c581803512e2) (q (ReplayFast.packedGroup 6 0x2c2439780ef0b4e0f0c06a8135138616b431e877f04a902fe036807d02c500de138827f00062c2c159884101ce2a9c584813f0dd629fc01b89d112a60b6408685d5161e2b1c1f4867b1456076c3b48877118224d4089843f02be1d8415580be821b1bac53f800e821716cc3df404b94fa012a050cb0b12da002426585af0312105204ec96d0996027405040df8b02390c75f807d11fe1cbc06f80ba80832c2c5548040820b2c244de85610fba160406a40ef8cda04142d3409581da02242598094813721ac047c75f0135019e2c08e431c5e227405483690cde2c2475f807d01dd004651788411e4a1f644c189c9036a0a9404788950a5a019c008410580fa1cba007c783001d040e3b283ff0f5903f64a984ae81df03bc06a40d994b6036206ac09310d627e406a80568147390c05189fd018a024c07e40ff9c861c843ee80b280ef01dc02b40fd90d6026a06cc36500af271c0e8805681371a6404d40bb8416036204dc09b11fe03f43f740b38b0227e202bc0b30176015a06cc0ff09b6036205eca250d3a026c05e82b0820323fc74e87b306f6034a07fc1d701fd034e512869d01360d5405ec18d016602f406987c481fb03f40c640ff813602cc11640fd938e02ca07dc2f1034d03e6061865081ef05ac33540d78ebe03142cf80d680ef01dc0628e9d06f103ce6b180a881b7390c4fe80da81df06ac3ee40858aba0212071c1350889020e2cf808281bf169c4fd40a39c86028a06dc5811149035e74089f881273a54049400584de001457d40c395f60c7445c40bd9e5e2ab205dcf2d031d02ce7968aac81373cd40cf40938d0606fa043c4ef037d0216537868481071a0c346407b823a166203bca151d15005e450801680e3278c0384075810e2bf2024c04915fd00de01b8afc80e71094584406b83c22bea027c36703d5010e03a8afa80832c2c3758b3280732c2c53f86eb0109007e57d817b0779006e0fb883280332c2c55486eb01e1005e57b85310fb20062009c0bd15f5000657a823715fa037c00081f915fe005c3a8801f0b02390c6d38e2f191a09bc6b180a906d219bc15a82db142e26f453785a51af208045ac88a915ea2bec6958005048a38dc04983f10072007c57e80df000207e457d8b09002e2d644548af5003601043528aff15661a244128afb0ff2281c5068a89150a079c0f78841052e004c28489ff00ca08bc11f870480832c1403b401b96122bec00b80df000207e45ac88a915ea01dc5828f011d7e038c00d403995f2345429787bd0fb619e401b857b0a9e2c0c74085ad01863a244e180c5160200e441286a512b221044b684c1052e094c57c86790f7a14bc5848afb0722144421d88370ffa167444c856d03de076428483cb00ca00ac23483ad047e0be4242403995f214bc79a8f15017620dc3fe8ebf021623fc0688f2706f6075c5128f2d0ad2013c52a81a280373c5400b87d91c5e007c7218da715fa037c00081f9191a09bc6b182b505b6285c4de8afb1a56001412280931c6e0fc457a88a915fe1cd47408e89018a160405483690cde29bc06188ff06f61a640a585a51af22d644e38f2d00823ca478c8f0701a22c0474a89c31d3a01cc03a801a802f00e41f48001002e037c5ac8af51082010c57c87630ffa2bec1c5404396122bec03b40399e6a007c2c08e431b4e38bc646826f01be00046b180a906d219bc57e81f9056a0b6c50b8aff16b222a457a85730b1e00e457c8d150a5e1ef4064807b048a010c75f895912da12742fc88251566065c48b404395fa00e457c80df000222a457a857303f22bfc3a982bd14aa009a01cc001002e2c2406f8b5900ee2bea00bc0df00022bf40fc88a915ea2c1400b88410071005e4208e81002e007c06f800116122bd45828b5900d60e4201cc95f15fe0fec01c40178106007c2c08e431b4e38bc646826f01be00046b180a906d219bc57e81f9056a0b6c50b89bd14de2bd458286691e022bfc2d28d7916b222a40a4807b0b6a1ef457c8d170332024c74480171602010c4e140179e6a3afc00b4043991a010a00bc0c511fe030c1b2864101a2005a041cb05003e037c000847d15fa07e457a8b591152020c420806a81072bfc554807b0d9609fc14b840f0b82182a035c95912da01ac1fd874c80f715cc43e404395f634ac079400195ea0004489802792b212ba000cb0b15fa000453f8af50aee257c06f88a9004e2be429785fb0f7a240439182bd032a0fa442083f51481009e0008b0b15f62bd44af8afd01be22a4584804300022c2c57e80df11522bd404187b908b2009a021caff16aa07dc3dc8257108217142e484ff005a264402184f10b0a10ec1ca81a90835009e2e4802c8003037c4548afd003e210457a8959161625b42688001154a002402e8f0307de100c79a8b09095e2b0c5638825096e329475f8e811b4e16047218c8d04de2bec69580051ac619143db8301142e19bc33484ef018621ac03d802715f62bd45858b0912da25644208001154a037c45484d100122bf402e8b0500ed009e57c8d150a5e13042bd844f02761c840498e89018a23fc01380d11602026c41682cd0e0a128c4e18065087a22cc0f0407b9d7e037c4548afd003e210457a8959161625b42688001154a002402e8f031d0216047218c8d04de2bec69580050c8a2c2425b8d631b4e0c0433784ef0f6e) (ReplayFast.packedGroup 6 0xcc740847911c61dca019c1070e5e169c1e18ebf161203bc04380d510d604d402b89c311fe166c3af8a13069a3aa2016c97710822c2c4438aff0116236c2eb802c8017328c68a810715f222ac005402996161bac02080ed072e1ca2010c0cb04e60bac3f98053052e025c0d688c305d900266518d15149e225c004401189aa033a006c011001a0084582400d8006001457b800d005100961c48156801b00140018b0b19460044584800709aa21c43048ac7004a369c060831d1ac60ad469580c30ee2285c6bd81f505260032014c8db0bae236c2e98414803f2c24220801e804b000c5858aa7000a2bdc2cb8748803f21c420981f503ee16ca008c00515ee2bfc2cb800316162a9c3a4400b9946041c1b58af68013328c57b85ad090e01aa002c0c71612000c5858007001600245828a7d087600cc0bd896d000a1514139882b106a13540a888410391001658480c70006002c0048b0500420c4c00280251d7e131c2668d2b000e358c07d8da705e22be468a889d0032012450b801f009e3a546bd867f087600cc41c8f151e022104517806901d2323c2bd816308ae00a400889c904fe0b72012c17b161210ec0018b0b14fa001c5778b4b0a1a1a9c1e640059a2a22740048b0515f219fc584800b0042007c721843b10720c4c78a8003161629f47808d2b000e358c07d82f1018e369c26a8ac3158e18243d38b4b0aa620a403c827f1c5e0e4c5178191191e3a542c0884105ba0da401a8103000a15ec337885f1af601240b18e811d7e285c013402180062c2c53e8b09004218242ed40098016031c14c8b09000e0024415884309aa07dc01b800b1612031c00382990012210c0fb81f5105613540018b0b004a042c4b68b0900e100de21d8313006605ec1be8545089a05e442680ab12da07241ef83d28053009c4a98e80804f390c52c8b0905ce028c04380290135002668a8af91a562c24003800b1ac603ec17880031b4e38bc1b48009006e3c5400f8e430b0201a433787b7142e26f401e8e2f1612002c01b801f1c86001c6d38d2b1ac60bc40018d15001201a43db8a17137a03ec1b485810cde21044b6893900ca136c1be817b087600cc78a8af90b4a00e400c8e811e06292c75f806d004e035464787dd0b4e03dc02687db1302165c225891d005d00f66bd8e951d7e02fc03680fd0fba3a04452809301ae27e447f8e9d06f602f406887b3005218ea01ac17b161210ec063829911ba1ca401a8b4a806f002400180a080132c2409f800b0532001c26a88dd0f4e09c401b800b018e001c58484d5008a0a6446e8003161618245638d15113a2be46958d6305e2369c0048d7b0092285c006403788760c4c019817b06fa2c1c394879f00e60f3405582210962129410883d3113e1fb404c85268043012c585400d83ee029c4128b0b154a34ac07d8e2f06d21604721866f108225b457c82b31a2a2c2421d803302f601c402d88c508a6100c44a88911d0229f43c08ebf00da01f407580b70cd23c0c0b580af01fe21ac06280ba8013002c063800716121354022829911ba07dc053882500062c2c004884112da1e9c13f8609158e2be4159821f006e016c42588911126008453b82f9088615544488895013e2cac03f800d07d21eec2d185eb09b2024415786588043225413f8b0b06ee1e0c0e083ef0ad60fa2005cb090016000c5858aff0dd6001c41580ed160a109c044825309aa2aa40638299108600f4021854502b62104010896d0391002e0018b0b15fe1bac2d28aa91af234ac14c8b09000e369c57c8d150102358c6958aff0b4a35e40038da71c5e01647218003001600e47408d15113a01a43228489142e19a44de806309b63c5400c8f0300cd02065828f0114fa03b4073804101e219fc4ca8e2f0f4e3c541cb8ac3158e09fc47985530f06358c39488410e2e1d3c17e82f103b6188416d8e81191e285c064872f0b4e19b41e1808115f22c14517867f14fa17f42fa85b305ba0a3c0848809100e2492040c08112a20ee4033408195f228bc22f852d0fe101a606180c9194a02d464740639616027c0048414801734ac57f800700b2210474a8af900062c2c58484d50f4e358c0318f1509b605940868e8115fe16946bc800b000e369c71783691c86160433782f105b6285c3348087137a345457c800316161bac75f807d00ce1cbc78185a714fa01044d787dd0f060f2405980d70b6a0402031c0071b4e34ac6b182f105b6285c3d38aff0b4a35e40058e2f06d2016472185810cde3a5468a8af900062c2c0738b2b00fe00dc7818ca51d02041c334872f010e169c3ee80d706ca38bc68a8af90176020406f405995fe2be40018b0b0dd6018c7408a7f01120162031cb09077a05fc2208e951a2a2be40018b0b15fe1bac5548d2b018e0a6424f806d00fa027478a84db00b2135407680271e06323c6b18e2f15fe16946bc800b000e369c1b48d15113a19142448a170d023afc584800301de0444043875d0135016614c8b090006031c22085f50eea018c585800711ba1e9c2098165014e0c2c086808d00d201644c48125016203741df834d021d02765858b09014201fc26a809d082502ee2c08e2f1c862274359872f0b4e1f744fc8ebf00da23fc2d680e1017504467178aff0b4a35e400580071b4e0da468a889d0c8a122450b86811d7e2be40018b0b0dd6))) (q (ReplayFast.packedGroup 6 0x29fc20384e70016003457c89530dd6001c4158af715520c6402e400f909a00ec19887950ecd0036581845d007623ba005c95310162c2c3758a7f1612002c26a87e50ffe269c423883b029e2182005cb09161629fc1be8953101610ec3758b071082030421a81830ee62be414f87510cfa1e8c11582b30d5201740a68a1b097900260018b0b0dd600145818a7f0112000c5858b05000a2c0c4a98841001a030457c800702ca002c0028b0312a60024006c0c70bba0bfc57b400b821a13fa004c003161600145818a7f0a32254c3758007021a0ccc3d382670ea22bdc14b80b8800b00540048293000a2bdc001801904e6006c0038b0900120064139800b00062c2c00a8a7d000a328c18e800f01e635ec006817b08763c5457b8da709aa005c43880111e02358c0fa839316220ad4338841b10820f347178e430856108c1b984b1094a08441b48581028a323c6c7866f002610cc3978a17137a008200dc8db0bae174c16880a48033001c6d3800f000a328c18e8d15020e19143b88a170e12005457c867f00062c2c53e8d7b00122c24006843b1e2a2bdc7178a2f05661a046b1872f00323c0400e84d5158e182400d88711c8607d442089bd004200941cb83930be6086429284ff04fe008c0e24025800a2bdc584800d052617b4003887103ea05ec21d8003161614041e689610a4a209c27f805f07fe154a011c2dd107100862c08b0b0c0a3afc58487c10422114c74a8d8f132a169c3b587dd0f72229406b8e81010e035447f836513f23c9479387d901a63a741f9880e803b2c2c53e88db0bae174c05286f71011006e584800709aa21c40fa81f70ce20e4c07a4019802a001457b800316161814420801711b6011c01f85d70dee029200bcb09001a0df40028af712e2000c5858015001205ec21d800709aa1824438841b0a0207d40fb83a7157e28fc01787c10156164c3e9805c802b2c240048b05002e00940038273089a001457b8003096e030426a884d084e0df4259817b052610ec46d84570bba0b44421806f002a007401889a0802f001400180071b4e003c651831d1a2a041c3228771142e1c2457c800d160a136c7818ebf1e2a2c247178681002e390c00c84d501fa3a040828d2b017d006671780071b4e003c0028ca3063a345408386450ee2285c00b8e43137a000c58480091ac6003458284db06fa3c0c6bd817b08763c54438850103ea00645848b05001a0df4039843b0a0200240038871000a2bdc001801700aa323c7178da7001e328c18e8d15020e19143b88a171c8626f474a8d630e121a046bd817b1d7e3c5400d85811c86041c3978e2f160a136c584813f1e0612c42528211004605146c780850b36169c4e1886b0fba2c0406d807680370f343cf802b1271006627f82570a4a3a041e686690422363c0334017960a000c0028af7015a323c58480070012007c26a800d040e3a546b18da7001e328c18e8d15020e19143b88a170e1238bc34084db1e0635ec75f8f15093e03f47408017010e21ac02b88ff0ebe3aa4755892705de00ca00bcd6319460c7468a81070c8a1dc450b8af91af62bdc33680ef076e058a008c2930fe603345ad400f801e00240018b0b0dd600340bd8b090876001c076802910e207d40fb8225079a09f4015821a801f000c58586eb001200340028af716122c14007844d018212dc4bb884d02f610ec26684d504e60df409f85970cc2204c01785dd027226843248094801f0014651831d1a2a041c11d80071b4e38bc1b4864515f2003458284db16120df4781800316161bac2d2800902f60a4c75f843b1e2a2bdc4b88597005e0f841ef813d001e00345828b090876001457b897100062c2c1be800902f6165c01783df07c204f41ed8aa919460c7468a81070476001c6d38e2f06d2191457c84db1e063afc78a80ad003e3a54439820f191e1354266882700a20dbc03d803911b6258450b8e810bba089434088330046358c56f80f710d619b4047400f9c86210425b8581191e19bc03d8a17137a358c09d85a70fba229406a8e8114fe254c30f808900220594007400b8196006a004caff0b4a0014651831d1af206dc0018b0b0dd63afc584800d08763c5457b80071b4e3a540588aa912e2165c107800b14fa03b400c8029008238bc561884d072e264c4ca887706d20dcc3b58c8f129616ac4758d2b12a211e414b80f90186005c16d8a170d02358c39785a70cda021c004842700423c040828e43061a1bec338400b8006001457b8b09000e2c1400580c109aa00b2005c00d160a136c5848f0315fe001457b859700062c2c55480b11d2a1694651831d1af206dc75f843b1e2a001c6d38d15020e19142448a170016345401a400b809e12dc3038d2b191e293c00585a7004e210457f859712e22c2c55486eb1d0211e42b8861f09be238c4b988770ee6068453040279ac6009a004cca31a2a293c00585a715f22bdc6b1807500122b644e180e31d3a031447f837b01a61ecc0728ea9064a0aec5094035800e369c0028ca3063a041c3228489142e0d5c582800d1c5e1a040018b0b15ee02b464784db1e062bfc554820f10e602c474a85a51af23c54584849f108221b401a84d50c3e3a046b18032806b001c6d3800519460c7408386450912285c1ab8b05001a38bc34084db1e062bfc2d28d791e2a2bdc0018b071ac6) (q (ReplayFast.packedGroup 3 0x1354008400796120df4005843b000a2c0c4a980031616002457f829314fe001c4388841086a03044548af9037200441598267158e040a006c00d15f2003c26a80fc801f2c2421d80051606254c0018b0b00122bfc14980070fe6003c0dc400b9612002c26a8011800a2c0c07e400b960a136c584837d1e0610ec0028b0312a638bc0018b0b1d7e002457f8d7b14fe39fc0038da7003e210420d80c11c861ff457c8d151ac601842c087270f2201f415a80a90f6e1cbc3b68a17009e169c4de86690fba020c4fc886b1d2a167c74e875f01be3c5458481bd01b10026004800316161bac07680031616001400486e11606) (ReplayFast.packedGroup 0 0xafd00022bec0028b0300062c2c584800b10161b840068b09000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000884a000000040000000000000000080044010000810040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000884a000000040000000000000000080044010000810040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000884a000000040000000000000000080044010000810040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 59, 76, 86, 90, 103, 174, 205, 207, 210, 215, 219, 234] 0x4000884a000000040000000000000000080044010000810040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
