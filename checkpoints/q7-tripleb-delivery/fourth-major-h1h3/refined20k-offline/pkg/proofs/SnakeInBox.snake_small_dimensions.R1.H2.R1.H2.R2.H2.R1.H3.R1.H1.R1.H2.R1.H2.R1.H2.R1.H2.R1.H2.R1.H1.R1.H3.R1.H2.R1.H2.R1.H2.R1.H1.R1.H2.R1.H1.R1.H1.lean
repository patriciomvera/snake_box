import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48c57b409d813a166457b42cf9cf63a42166cee9030e3baa161cf770585047657b829902390b2e5b3848885931d2c57f42b385663e02161c2b31efd0b065018a01162d0afe4fc8b06857b2b2454f87d315bd0aee4078b04821b2be4363810d0d890ae657d844104f10ade4308bb710bd0ad64948b1685673dec0c58f7c85632c040fc826283b7076c57d42ad92ee251a155c89111262c5a152c883176e2202133c26716010a76400886084c7098c580428d91a20592145c18b0985027604e859b15fd0a262428b0a850f05a412f881711110a16048857b16050a0e57d817b08760652140c17b079909ae1358b5904cd09d613a87e684f728f413cc1d515f509d63b382718eca097a137c8851766222212fc895111e05a212dcb01099e0804131425389561202128c4af156e2bfa127c4ab095a1d1a125c1270252059a121c4990e350906191832102c508fe7ce8fac833b06746f9423b833a37c211cc19d1bdd08ce0ce8dec845b06746f54107820e341a113c1071a0908960838d028447041c6804221820e33fa0bfc17f19f108760bf8cf6843305fc67a421782fe33ca109c17f19e106460c88cda8423064466c420f8322335a106c19119a908260c88cd2840f06dc6394205836e31c20fbc1b718dd07d60db8c6c839f066c62841a1834231020e6c1a1187d069e0d38c328383069c6184197984607040cb8c148397070460841c995de15fa0e3caf30a7d05865768160838b18fc0e1c641162d06e65828807140a26f20d9c807140a20f20cfc11d15ed06766f380011bd106663a787510ea61d540b488ab115a2c5a0cac1d115f5064e04680888323333c0c08cd082ff33b4677817d95f605f40bf8aff0d1a2c1a0c7ccdd1696337a083ccfb030a33f207ccca301f23292005c00b196a328c652818f001606d40db8cb5020e318c6398c85001632dc64d8c8e831f31dc5a18c78820f32946518c591672316a005c1c3020e06dc63a81b518ce06cc62b81a1188e064c0c88195033206740c7800b1f563ea45eb400b80162f920c7c18f17e506760ce8bfc833306646054195832a306a0c8c1911855064e0cf8c38820f06dc0da819b0342069c6448c8b18ee31e46398c6318ca316462d8c53188230cc08381970326304c60a8c0f1806028c60041079846307460f81070371070e64f8c8e838307045ff816b180107060c98c028373185457b41b798d2060c63541b5833606cc62a419b836a06dc0cd8197032630946138c1f182630546078c03014230020dbc1a7186906d60d08c42836706cc0d3819f186d06ce0d08c44834f30b40018c2e834330ec0b78c3c833f06440cd8c28832306540c88c18832b06640ca8c08833306740cc8bfa833b06740cf8fa91f4e2f520cfc00b17c506760c78bf0833706440cb8c16832306540c88c06832b06640ca8bf8833306640cd8fa71f4a2f4a0cdc00b17c106660c78bee832f06440c98c04832306540c88bf6832b06540cb8fa51f462f420cbc00b17bd06560c78bec832706445fa8193032a3e847cf8bcc832b002c5ed4193831e2fa20c8c19103263e8c7d08bce8327002c5ee419197d6063e5788be680172bb45ec400980122de4005418d80122ddc005418b80122dd4005418980122dcc005418780122da4005400780122d740054005800a2c9c0034185800a2c940034183800a2c8c0034003800a2c84003400180022c7c001418180022c74001416f80022c6c001416b80022c64001416995e62bbc589416795e22bb4588416595de2bcc587416395da2bc4586415f80162b8c004415d957a002a0adca4d00150566525800a82af29240054155930a002a0a9c83b000d053e41c8006829b20dc003414b906a001a0a4c833000d05064188006827f20bc00341399056001a099c829000d04c63f2800a824b1f8400541218d52001a08bc6a7000d044e352800682231a8c003410f8d42001a086c69f000d041634d800682071a5c00341018cc6000a07fc661000503f632d800281f716d400340f78b66001a073c5b1000d038e2d7800681c316b400340dd8b56001a06cc5a9000d03562d3800681a7169400340cf8b46001a060c565000502fe2ac8006817b155c00340bb8aaa001a05cc553000d02de2a88006816b153c00340b38a9a001a058c54b000d02be2a48006815b151c00340ab8a3a000a054c5170005029e28a8002814b144c00140a38a22000a050c50f0005027e003850d00090256003850b0009024e00385090009022e00385070009021e00385050009021600385030009020e00184f90001020600184f7000101fe00184f5000101f6228800880f70de4004407985e2001203ac2ef000901ce176800480e30bac002406f85d20012036c2e7000901ae172800480d30b040004067857a000202cc2b90001014e159800880a30664002404f831a0012026c0bf0009012e05d8004809302dc002404781660012021c0b1000900f60578004807702b4002403581060002019c081000100c603e8000805f01e4000402d80e60012015c06f000900a60358004804f00d4000402580660002011c031000100860028029000d007e0028027000d00760028025000d006e0028023000d00660028021000d005e002801f000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd7e1af8f5106ca3d1a1afc2d51eb508ee11d83671dcd08ee1668ef2847308e41b38ee484730b34778423384660d9c7704233859a3bb2112c22504660d5c708423386d6387a112c3691c59088e111822506ae383a112c36b1c39088e1b48e2a8433086411183571c19088e1b58e1a84330da47144217842e08641ab8e0a84330dac70c421786d2389a0cec19d042e0df46eb421786da3792106c23b041a0df46ea420d86da378a0fac23903ea0df46e941f586da37820eac23303aa0df46e841d586da377a0e6c1cd044a069c6728218839b342468741cb8396088c10b820d19c5072e6848d0c838307d40ea835f039a07040e5836e85c71a0c57e4275872e2c1c4c88b0482a33d2c19b8f4c8247165c57b809d0b1e048a003c0070f5609d204dc18102ea0542044c16f0186026c04442bd83020b8a004c009057906ce00281b2884b2bf43918b850e411086585848b16b2121216fc2df15ed107e2408b0a883b122c58543cd879a2c1a20dc74915fd10663a28afe882f1c7c57e44158e3a2bf2209c72315f910463a38afe881b1d0c57f440b800e1f9a204c6cd15f10cee19d8b0283130624527440793762c12202c9f5160d100e4fe8b06880327dc583418b83162b021ffc00510790ff64f98b0687f727ec583418d831a138a077c0ef15e90fe63d18b0087ef1e7c58042c580020b121fac0030ab50fb60c3898887cf06040a8433f867e2c0a1a1c34316050dee0c3837a86830d0458143e3830a1aaa074c0e915e903ce0798af481d703ac57a40ed81da2bd2078c0f115e900de0b5803683af075c57d43cf879e2c1a1eac3d5160d074e0e98afa80ef000c03b43e188362c221efc41916110f7620b8b0887b706043354237846e2bfa11ec23d15fd0f5e4de8b0487a726fc58243d18d922be21e4c6c315f10f1e3658af8878b1b1457c43c393822c121e0c18d15b10efe5378b0a877b002456f43bb8f4a2c021dcc71b15f90ede4db8b048237046c57b411982322bda1dac483161509a61348b0084d709ac58043b38c4e2bda1d8c62115ed0ebe3148af6875b188c57b43ab8f4e2c021d4c62515ed083e3d08b0083ef1e745804045808a14d457c41a7841e07dc6618cc5197632e46478af5025e2bdc6518ca91926069c1c6cc770bba31e20fbc1f719460e3457a8c8f1926069c63b80c918f10bee75482fb1d550e9e17a82f702c50e9657d817503290e8e57d817103be076a1d0c9771082222208fc11f15ed0dbe1b78c2083ef07dc656436386c63dc21c7c3631edd0e360fb8cae86bf0d7c62641d583aa31721c5c1e715f50e2657e87530e3d0e1e6c787571b210e1657e87510cf21c8a1c1cea9123a3aaa1c0c97115ed0dfe002816686fb37340db8dca86f336746cf8d8f1b22360c5ad8d7a86ef395c44b8e5886eb1d0457f437395ea03ac59d80e886e317643ce4337947a10f458342a982f60f52032c0650a7a2bda14fc25f066e05a20ecc1d915f50a5e0db87cd15f62bdc22380630329094e0bb8afa840b094c58541cf8a5221820dbc1b7039e0aa457d41cf8faa2bda0dbcb01052e0a7c57f87d915ed06d6580827304c9066e101820102c506462cb8620831f0d3448e8b0282ff05ac28f410795fa1c8c5cc871e81f32bfc34487510e8903d645e88b902c9035e4a38bbe8017063c1b8810702fe06846758191040a073c005819b036a06dc6658cb9199a31dc64780f518ee32e462480d715e903d66288c6501f231e463b8cbb1972316462d80f50c0e2bda07ccc7318c231c46438c9b01f232c20e7c1cf1902323c64b4205991e081464d8cb3001633321b8cd091a25063e6938d2506e234540c78d1686e30684673821d044e08466848d10834308441b881f7196606841028c9c86e333240fb8cad194632946638cbb168e32e20fbc1a1192e323a0d3c19718f906860cb81cf1905065e0fb837106e606840d3836f032d0dce1af8c4e86e3075462f436f86de2bdc60e853d183d0dbe60e8065183d0db66ec80071bb50dae70980051c290da6710884d1c450d9e76f89731db90d965828f4314623d021b1cb051eda0c7c7b543619f1a06347c742079f2a00247cb4205839e321c10381d5036a318a0e7c20506c20d7c0e7436183aa31821afcc4915fa312c1428af486af38144138e06846b08d457f43558cfe1c6a19ec17303be076219ccafb03c6015c13c41d598b2027462d41d19ca239947338e571cb2392c5b28e42809f2bec0e8804f03a904fe5858a7d0dd629ba099cb05027e04cc4db4337900a21a219ac7530ea2097a198c89906610cce3908afc8663227c0b4432f9e4a0fa4793432d86561d9c155432b8ed61dbc12f43299b1e36443b98afc864f121c585431f951e2bf2032c06515f50c7606580cd02c50c6e1cf839d02c50c66211842b1629034e57b862501a61882189c9b916090c3e7928a091e4d0c1e584841b16c61052182cb01053209aa181c96912ea2c5a091c12302d2001412542ff8db21b7c58b428d91a60a3201cc03915e90bf6422816485f724b4493816885f32bec13d844305e72d340eb42f18ec22c5a177cd431ab10bb62c5874685d72c241c8843905c10ba6584839108760b82132c26516010b9e57d81db169e09e2172c9f7176627ea171c6750cd50b862098b0885bf033c06e862685ab3d540c48f5685a72bdc150812285a3)) (q (ReplayFast.packedGroup 6 0x2c2422082e0850b0a1457e456f96020a4c134456d9e5a3cbc1878f151e3115a6792854b1e4d159e0e085511a560d822b2cafb0526158e0bd81d88ac3392c7178e368abf34f428d86d915f11576159855b871e0b0c2a74559881a2e7c1ba4557960e0b9441282c114760ff2224c6ed15f9015650483f3160d002e2a884490aae34a42aa80550015155e0e6800a8aab146c68a455396123bd413a8ef68aa3337458282e319bd05460a88b088383070457a450f8a1e2bd22a7cf8b040d01560d381a08073015401c80368a972894511816885db2bf457f87530a960bb22a6cafd15fe1d4c1c4854b819e10422a4c35906b62c52182cb01018e0c1226cc4d91609151e65d812f197115162e985d702c904e60a681391219139e2738afe80bf017c2a1c03f006d02ee05880bb0759028e05180a1076115061d980af0761053e5828169097a201c0a7886889d32bfc2c584e88a7f2bf43a8867d066514f65188b048a6b0b7416245338c7618e458b44fb84be13ec0b4453184be05a440388688a5f15d414f452b96020a4c13145279a7a07c469f452582fa106a291cd2b084d148674e8eb285db2bf420a8b97082d08fe57f825f066a0bb20cbcc8f032d070611f80450381147e69e86d51a7d14767928a251e4d00ae077802b01d5146e69e81e71a7d14661f68b168a2f2be433c86d5078d14566b28d6c84cf0a641334105882204141ba4513910a2ec444341d380ae074a288cdf5057637da287ced106ba3b4a286cd8f0eda3642285c66d07b5141e3a785068a1319f450383b6892f2bfc3a88496828732ec65c813d0286059a088c1110665141e3aa8b168a0b3a8475b450396020a641314501816a02b41d644ff84be05a427ec817111513ee403886489f30f1405b83c689ef3c74796418f831e059a27ac36706be0acc1c782110586089a182cb0104e60c12279c75302d113c636e83c889df218c5d5886489db2c2421d82e089d7124420e44e98ea61042273c7530b1e1042272c52302fd02e64058861017221a2271cb0908820b820a0c169029e05041db44e18772038419944df960a12d425e44b989722bfa10dc21b043e065226ec7af09961ea226dc3370882220226cc67d144a0eda24bc6890835051e12f875f092d05160a381451629135e0fb8b9d07f113463e487d30581133606983a9017a12d2172c2e5160d132e35786ad02c9131e294817e898705dc1f344c181aa039c1d942bd8d5a0af225fc16904be206444544bd960a0f0c1e988070cfa05a20a5c3d302960c4a0e4c95112ae0b02048cb030122072225dc98d131e059225cc58b0ea612de1648b9b082112d65028a0702d102460488af4896306dc14983f885e72bec1798278851f0a3c1518b14895f07fc0fe8162895b1f243d583f8894b09cc13f83f8893f05d41f3439987360e640b1449d83be078c0b3449b852609cc136431f863e2c121aec35d12c22c0a24cc993132a059224bc2ab0eb2097a24acaf501e62ccc076448f811e03ba246cf051e3508ce77c8ed50465122e7578ec089130d5c74f44879d0a3a7a242ce851d31120e72e8e7283ab075472344439c66391a1b6ce331c990da61b68368887f36546d5443d9b2a36c221bc3631afd10d66b48d7e886335a46c2436186c23562104c2091a6910b668d8d348853082469744279a3634ba1bec36b08863ac21b5c357087e3a6a1abc357087a3a1a1abc22d086e39d2116c21706fa397a10bc1d506d639220eac35703aa085c1168dfc86af0d5c71a41d5872e075421a8dc2872f0dbc2188dac86df0d942168d9686cb0d8c2148d8086c70d8c2138d6a86c70d841cb8d5a86c308841b78d44844308241108d30832705bc00882410325082610982091a390abe3ed854483972b542c0416d855e05b20cbc1971952072c1b28cc08427065c109836119550b5616a836286cf0d9c1b144819e463cca23fcf211e6511e67918f3088ef3c8479844759dfe3c42239ceff1e1d11c6766823a88df3a9c75e446d9d4a3af2235cea71d7511a67528eba88cf39ec74944659ca639a2231ce551cd1117e7298e6a88b739547354455844a38fa0cecdb70339114e6dc819c88a336346d0444f9b163682226cd8d1b45112e6b08d748017002c6a844498016353a0cbc449032e31fa224cc7b1929081e7c28206844f3e0c103421d9f0a3e22108cf831f1106860d08d38839b068469b400b8342002c69d41a7839a347a0d0c4490422089c10e81a7034233a2224c1cd1a4511160e68d20840f3e1c10342b39ef20aca1b1cf6706c50e3e7b1838e85ab3cfc16a43679e7a0b521afcf3906bd08ee76d823a84733b6411c42cd9dae0b341b38ee2859b0b3477744439d2e10fe741843d9ce210de72d837d9c8a0dae1ab8e30844b380c11242239c02088a10ccdff04310da66fd821686af08b41b4836b1bf20d5c704436b86d6385a1b4c3691c4906766e4819c841b371c10641f59b8a07d21b6cdc103a908b621a822d06da36fc1be8dce86db0db46ee44359b5210c66c9842d9afa10a66b384279aae0e5e6a0836f9a5a08861048d18842732fc0e5420986ca0dbc110821319c232f4104436f9a12342a1b2cca706c331ec64841c1981e070211fcc0d0381081e11f820706c23e4a103c2071f3508fe11f836506c23e421b2c2071f310b5616a8f5306ca3d2216ac2d51eb9) (q (ReplayFast.packedGroup 6 0x2ad47ba46299ee609fc7ba46279cda23221bccd8906f104860db825707f1044609081108c4b1d5c1238afe8c47354c0fd8d548af32bfc6bd8d870af118862d68f1c8c3f21244258164887f10fc1b4461d890a122a30dcd8f048a364214ac29504e6031c267826c844317fc57b8ca50a8e088230ccbc11219185e29e83dc8427084c2ffcc7718f203222f4cd6f1b0617fa0fdc1fb0bd22c0230ac4b31c9d184e37786f102c91846095814507510afe15f8bb507f515fe57a81290c1108360fa8d991b5d0146028816683eb17cc0fa419d8be611346c4819d1b3a11546d98465041a0b3c25984691c9e172c73284771cf215fc28743698be60da2307c5f30419114e2f984528c1b17cc0ce42178be6085a0eac5f303a908b62f9822c89033c4c58382cd1e3a05442408f070a1e3c0c1878f2c8c17124424985e6831b124c0c6452b9602133c295460995ea010424a460796120e441ef422f880e052c0908168845308bc114819487b305ec1ec451596162312277cd9d06f20e1c28a429f84be0a7c29684ee8c0b0fc402a816684eb09d4584456f8aee2bf2295cb010ade2cf429546039a7a1b7469f450d8a1a2bf2300ce57114639622ffcd9b1ac610d22fecf011e0d045e27c8117078d17ee58383fd178e1012204c40916fe0f1a1c6c38d084d164e2c983b08b532c1c0bd85a88bef17dc58345f982fa1a2c57d8b07088e0f322fbc447050117d63aa84188be736f40a08dba834306846958d3286270edc5e383128be318f432181688bdf05f42df406d8b2e1502035c06b00da0d022f6c07900e60d022f5c95312b6168c038833a85b30b641624281960e12ac140400d8b620032203cb05080e2eb41e945e98dea2bf22f3c1e503c22c522dbcbbd121915fe7468f2d1d423c7475b85d50b5915f668b842d15f2351c6a4851b1a52109a29acaaf077913460db829308210ad649082b488a32a140c5444d88a211346c78d911b0e35ec5ad8d78871b2bdc651838d032d133605e80b3075d11d657b84d1099911ce58282c1162e2a14203447188e211d211dc23b08e9086611d847283eb07d410c41cd839a352a0d0c1a11a9911d62be8474859b15f47864225859a3abc7634223844614441128e4089eb088c71e44b3844638ea166c2cd0afd08e6765823884ff2adc2598afe8283050413f8af482832be43e08afc817f2bf45828af90cfe28cc27083c7066602fc0898140895b13d4580405f818a017a154c4ad1601064e58384ab05510036006819289870bd429a432f9e4a3c9c19785b684c7098c5804395872a130a26bc4d71601179637786730d5a0f6a2afc55f1a7d10b6222842c8bc706dc3e6826a891f123c57a4559836e0a54219c55915fd05b60b6843287270e4c1ca81628bbb2c2c18d83b48bb70c6c1624535872614d22eacec90471174603080368b9f19dc1ed45cd960e281440d84008193032457a45cb88e211ca1a9c35307062c0a08fcaf7023e2cbc16842af855e29122e4ceb30b8f15fc76282cc8adb287479342ff9a7a0bfc69f4117822e05a21a9cea906a63aaa2a7cb051e023c1c78f848106ce0acc2a782c3071e15b41af40018002132a2e2c20f174a0fda2e1ce57112e39622adce5716ca3962245c48b046512367848f1f09023c041b3848d05663cbc1af855a85fb211c17e45c180c62bea2dfc5ab15f513f64b684fc89a7134c5698b008b7b2bdc4bb83b081df03bc57a45bb95fe35e41c385b99b063662109caf5191e084a19ec33d15f50f561e6806f07a90a5e46188c702c9094e129829686f3367c1bc8d791b05098e1348b3d04c516de1f78b148b6b363c2bb8d908b6712542d8c0c3018a058a2d7ceb71e5a3b2478e82390b5b15f478545ab888206521e0c7b3145a0f022d4cb0708760f322d3cb0708760f521f8c3f114122c1a2d2c5e10bbe059208dc1191676046a2d1c95b12a60cfa2d0cb010bc2166a2cfc187162d166e041807f0b362c022cec7cd06e90a161428af48b371ebc26583f68b23164457d459995f6075c59681d887ff28641ff459180ae162615081948b0f176457b40ed95ea1ebc3da8af9008203b2171c2e31609032606485dd15ed11261bb8e6083f711240fd8afe825704ac0968b148427065c1098547194516162ea86af0a76131a2a9cafb02e6077c0eb44f587762e541d54151960a054478f84810ada13d20d3c5511a562bec57c8d170a36069c6998d468a1f054427a44718a1e11c2119c5530a1e08ca166c50f059911162a8844486d314441b442198a2208621b7c55103820dbc6d842238a22088a22ac51108a907362a881cc8b0715440d342098382154410441a18aa206821abc1c10a2215441ab8e98842f154428881c1042d07560e085510a22075221bc551038210da1b2c55103820d921b5c1c10a2215441b5422d83821544288822d1ce510a60e0855108510e5e2a881c1072d16060e0855106de36aa1b0c55103820d82110c55103820882109c5510382084a0cbc5510382065a1b1c55103820d8c6c2444b8016112a244c5510a220704244436782a20d9a16ac15105a90d7e0a8835e88eb154c23a44738aa611ca11cc50f047108ee2878ecf047515fe2a98efa8afb154c77e417982f20f9a2bdc17b047915e61bc8d631ad915de3b8876d02d103c651e82e081df03c459480ee8aeb10ec0bb81948ae7) (ReplayFast.packedGroup 6 0x17c0b143558ae20d521c0c06307010e9615083a48df305f42fd410d821a2bf237bc04702cd1bd62cb8afe8de31a2c2f246ed82ee15d4029c05303ad19461d480d30ca10eb61d78b910759169e583817b0b4d1bae0f5816687d30fbc1f48b1483d307a458a41cf908e073a374c2a105051b9e0be8194895b1ebc25646e38a461b862aa86568adb1f1c1dd440d881a10645d28afe862f0c5c420889710d114062b68f248177140405d83d08ca3280450186508dbb019403183b08db72bfc255817b04690f6625583d88af72bfc255857a87ef1ebc30983f68b7335b42dc84f68a4710b4291863c83231f340c8419f95ee013c0cf450b8d0e142a1edcd631ada0f6c57e46d787ee2e441dd46d19b32183a2cecaff1566167234dc4b30d3512de25b8afe8d9b1f1c20d43fb960e263c34583fa8d63210457f86e50d610cde19b8b0884432bd464782208d97399423346959d163a8474e86948d9310fc1c38afc8d8f2bf421b8387087d1b1629e86c390162182360c84110da21a2241ce4306ee120a35ec00504591ae627b858b9ada16ea10ec58b0591081e10e82068d6f066c09b46b388ee3a242878ea30b5d04d609a8cba8aa310f42a881f48d6325dc3e684b90d57097c25f853904dd1aa67598238826f031c09b46a7944e28041e1427d89ea393a044c1ff0111063613e818c8a6b2b2c4bc85348d4b2e2c164466b8b9619aa351cacb162d19b6167863f0cd919c633b840687b710c433242278ce20f6a108c211044d1a5675b8eb30baa1a52350c5bb09ed17c665d85f11971196e32d843d1c6d1a7e5b783b4826f09cc09b469d832e109a34dce4f0d33399431f46979d2a121232dce4f1cca119c234865a828b32ec0a28cb88c0319543208601088616d421f465b9c9618fc32a8ea10cb51a562e381508d2738bc31c4691960e2acc41285fa8d1f3a8c75b463986da0ddc32a4627891608943134453859a153a008c67d07c5003600880130019088e22982228c1b1834111445588a61152159c60d08a90876159821c84230acc10844678c72119a334c6391d1d18fe31c8e8c839b073431f41a1834218fa307cdb50c1d18f66a4863c86e30dc4580429583f20a52089c98f0225048606481208b0b210c2c245758aea2bea0b0c6fb131e1a2c15e407785c60582020c0410252078c02b807686d319a41b4440582fa10122cec68b057d091e65d8cb9048e050a15fcaff0b2e167207ecb050d1a2c1c0b484b5037203f415f468d960e281c34382be85af0b5c162419f8496067a33cc6790b8d16062c083688d07369427b46818dca1ea233dcd990879199633285e88cf33acc33ace951d39189e166823286df3a5431341f586de07d2339caff0d161b9c20c46479d6e191a337caff08660ec434585fd81520592194cd8f1b220ca42fe466d88d23a842e58eb70cd71754212cf13160e2c14780830f08490f1e23b83c685df0bbc21846699ac61602333c22d083112064f289df0865069e0d3863c847f08fc240457d8afa18f2320ce630c8119962a88d988cc72bec695851b042d194e65d8cb90ca6050a09bc29904d904d665c8135026d198625c849702d115461c38d7a848f00142f842459b1e3644122855081d7363c6c885b5048e09141bf4031806203aa1b8c7cd06e1071e03281c682271b9c089438f9cae3964300838e8c9f345c57c8afb1a56146c327465f96020c740da44498892190232ece4b0ca90676177819c8cb73adc74485d51d3a08ec2e481508cb336cc30746059e4a181479346579a8e18f232ace610c81194e0c285f08ca3071425a464f884e0bba0cecd6f033919363448a070c9719f43a883e28c9311bc75b85cb0c8f175421246459cca11a431c85cb1d1a189e23b8ea10c4d18ee1778d6e8c530bbc21a46278b5e143a27bcdaf03e904de09b8b14872f0e5c1b4442588ee16b41e3c4f70a1d0cae79286331e4d044e34585ce821b19e43d7810d078e14a40898613084909c619582708c4b2a6420144838886120a311c6e70dd205921f6c63b07d9046e08d8af686ab2bf454683548bff363c3128d908bfb1da458b45f3836e098a2a8c62502cd0ef64bf83bc8a231a240b4448d830605a20eac1d5090508fe24b823e8903221c5c0888a871f22740b4438b904a25ec2cb8ab30b6d0b0e1c782c283130e2c0c4437d8c5212020a8c629059a05442fe42338c5212320e0c6270bfe188c2f982330a2207042a8837d1d81067631386290339153e314854e8c8718a40a845678c4617fc2b3450f8c52143a241c62709050dbe2ff862306dd119e3138466859f189c16742098bfe08221abc6270bfe188c2f9835683ab17fc31181d4886f17fc311843686cb17fc311836486d7189c31185ff0be60daa214c5ff08510e5e2ff8623072d16062ff86230b010d862ff862306c1065e2ff819685df188c17743638c4617fc1b1444b8c46112a005c623001635846bb44898c4e188c2ff85f309110ace31482b2858718a416146418c4e39da31fc6231abd18f63118d5c8c73189c73c463792f618d629d8880865b20942014271865a09c415544f3961610745ab83b4845b1d4427942178c46189c2ff82170906156c116455d8c520b542ae46338c0a060c2a546318c4617fc21482ef0aaa0d82317c435087b10f40fa462b80ca06522adc55b1c8518a63148b071ee6)))) (q (q (ReplayFast.packedGroup 6 0x3aaa21ec61b048d0dfe30d837f0b6907b60f68b14827b04f404780e880b72bec0f1805a855b210415641f58ace358c21a82130a460f6c57e843d03ea17fc2da80050a4d0d5657e87af06a91eb62ea85c70f5308ec22947a780fe020430f896d11011e9633f876c84ef0a64063827704d91e8e2ad86548ee7392c32a87731cb11e866b184310f3f084c327403b80761272389cf1d08f21c4a0abc88102ae22223cecafb00ba1b5a3cdc4cf09a62c042ec84d68f2f151417e89468f2b0724338479395ee25ec0c840d395ee17644bb80d28f2301fc17e84c68be71c6c2f984328f172c241d384e28d632bfc35887cd092d1df658483a705c112b657d81d91662076a11bc6e50959012e57b859712e21f342ec83b2807b00f40258236891b147c24685268eb707e42c5cafd1ac6162a32dc1fb0de60812317ca8d0eaa24bc50f818a82e70bec001818e80a301440b981668bbf14f419b83e0877f0efc585457f84fe2aa4165454d92a22c5a28ac38f15f5108657f8d79070e18ba1dfc49914fa0efa1c7c38f11622c0a1c7cb0508422c143ca85df1af22bfc28a8b0708761e4c3be80c90f1609fc3cb85d9118a22c43ad8af7194a2bd46478ebf1ec23a043c882990a8e065c1398e4315fa358c29f854d0afe0e1c1c78e2f0dc635b42dd8f350cb510863ca85df1af22bfc28a8b070f261df406485d90bc2231446488b115ee329414b8af5191e3afc5858f611d020a642a3819704e60e443c88afd1ac615fc21083870cee0c7c2708e2f0dc614fc1c78d6d0b76390c583843b1e6a196a3cbcaf511b63a043ca85df1af22bfc28a8b07087603241398ebf0bb223143ad8af7194a323c7b087910532151c2bf81971c862bf46b18e2f06ee0e1c3718d6d0b763cd432d4795899e2314585479195ea176457b81370406080428a8b07074e0baa32dc197088a06846b886e30e2a183c259844b089e088c2328e95160e34ac19e8631031e10d432d45df8f261e6c3c881f90bc2177c57e8b0b160a126453e83be8f231e4458588c48f230324267849b15e914560648515099e1e440fc849b15e91e4657f879715fa2c1408985e1052d1e3e44a826e8f130c7c203477f9e26273c78a46c392a61b0a335cf011d4611bc33a866a8e8f3a24287cea308de172c23b87470a1d1bd657b81b705261bd41d847738caa180444e8e568ee305f42df46978d2e3ad2263c6af098d1a7e585869f064d1dbe0be817b06e91db657c84cb078915ce58482f70ae51dae584843b07220f82004ca3b00111d06032855283bb0a8403181dc8e572bd4125872b02cd00264c180088ac72bec21d85628e4f07f40ff83a684ff09fc55a8b068e13025404985470be22bda376c25f04dd036607b80d90759199607d84b4839b073469e81a10b06345c68a8b531a7d10be29e842e8aa32bdc138825f130613021b1c2fd0cc90d862a88afc821b043457c41f583ea0d841b146eb86c21d02374c6ed15f5057e0af86ea8daf1ba457d46a78e122bea1d2c72715f50d6e1d28afa8323064457b418d86b60632352c6a7160914262848b0487370cdc51f4179873607f40bc42cb96160b2c20f43bf96160efc5e1420f841e2c02044c3230111106e57f86a508350eb61d68af68b8b171458043cd8dae2c0202fc2f700bd063e0c78ea8802f006c00b8526846b083c034c1b70f9a08d2033c06700d20f322c3c43f090512c6150858709611c1626082df0e090c0e155830304dd1da6582898b14fa137a1fbc3f716011d9e0c282fa8df715040b4405183b200a402845fd9602015e26583f6809b015c37d404981fe17f201dc049007608da023c04d008e08da0c7ceab06a6063a3b2c0650329016e02d82788ec72bec14c8338891f049c24742d9858e0b623a5c74b160d00a60ec802903291d862ec897701ad083e1078ba103ed1d7e15f810902161d760be81948eb72c2c4624759876204bc3164757961623122edc5db02c5022604680888a6b1f3451d85348e970b6c2fb44b795fe141c37284b68e933a8c23785cb08ee0d9c10382c306be1d1e7968f1d0b5a1d162ea86758cea3ae21aac35515f91d0e18f8a7d09e50e0e1d382ea86af248c4958b1684a30944554841e83830d5c24581c107063a023a0c36309ed1cee75a85c68e632bec24e816702e61662397caf503be1274125872b811e03ba2b8c3a70ae11c9e0ef817103b11c8e42989468e4314f41ef471f96021eac3e383f88e3b075c0be82f30e372bfc3e684328e332bec220870882231384088816885130a24585470195f6110403183a4853f210414f41998e0222940cc413b95ea023c1ac813b01d11c5e57a808f0b451b8e2228afb1a5634cc37147159ada15e46c484ee8ccb05942a284c680a7019402943638426111469986571ade0d8c3328afc8e273cb416ac35f05a91c4657d81d907aa12722a8c3650aa11c3e6bd85808e172bdc652854708511bae3ad81468abb38bc24142d585aa15741618ad30421149e69e8d3f15f6149c375470983c6016c1794707904a25ec440462b8c562202382cafd14fa1052381c0dd01c2102a380c507114e0662340c5d90d010a262558288812f2bdc1258167012e047a37fc51704f1014e02981948dcf06dc3734627890a189a062c0c5006d1a063e686808dfb25f406b46f98df206521decaad07791bee24e81dc8ae3) (ReplayFast.packedGroup 6 0x35425a41d395f607c40e9456f95f60a4c0fc856e83a72bec15081d2803b2bd400f801d049616ca389c713161516061dd8b95075510f621f85810a1a10f234bce81090e1a5a04ac09511011d7e440888b00ca0cd40ca875b836e106a320caff0dca1f3425c43f19e4a3c9c51183f108022be428d8afa87732bf420a83b90f6609c2221c6550c82156c22146cd95f6018c22385888bef2c1c16e85f68d3f3c54750846f1d72172c2ea81510b5a171c1e38eb30a3a0bea27dca2f09f512fe12f826f0a6e028425f85df09f5190e53e869e828f2bfc0a386cd05550d2e7808f070a9e2b4c321434586960d142f3473183421114109402180c60ae200cc021003a006421d873081072be4041807f145e14a43b6456f95f62bfc583843b00dd135613f8aa50595081e10884d5040d027e04f856e8b7f2bec03185be8eb310ec584471387220b5a1deca3b0fa62b2c1de44638b5a1c4a01fc31d02c60e9c01f85d083bb06940ee44218e2a19621e1cd630e290c5657d827905e60a64210422f80ca0c541524205895e0812087cb05045e043c3dc83c282e305c457d41938ece063a037cafb160e064c140806f00510d5e1ab8ea888b7116c231855b1c9d193e6b187148afb0cd457e43db842615f432783da8e9b1d342b9862d0026162a316cb0908821df2213c213084d0bc62cb897b0c59057e0bd80e6828f224c448815f05e2051a3a6c00f002a162a37dc025095d0d66581808f068e0d641a0432584fe0c92355c9770bb22bd42cb88b10eb21254581458995f605ec2c446458966119472782cf0c891a0e2ce82968cbb2c144038a0507ad16e657f8d7b03f2358c6d285b88ca32c046d3875b09ed162e0cd8683095e162a300cd330cad16ee32c860f0eb636921ebc3d7160910862dd868287b72bf46b183db09ee10840fc8da488fb3d8423e8f5e87d31f3c283428b962a0a2c50483e9160d0c4e1898b04893f0db424f45c19b0e3672291ce4306ee197224fc7a30c01124658581f905ad123618d84e28803180c24642619c5e12cc7808e4306ee393c2328522827f2a9c09f425d8ca22bda12bc2cb160505c60b881df09590746165841f160622fa081c175093e06940ec40438086031c57a404b8a721e3a021c25704ba09843d8804b15fe2bec0218b0902062c140648841118a22c458182cb04fe10040e88b6309c5074657a8b090f6209841f080c904ae2c140818afb04ba012c57f8043108223144588b03059609fc20080cb0efa06040ba849f0b7e076414b8065098e0742200cb0715ee25c441288c7080216341d9890d0f061ddc07d849088032c1c41289710d56097c20087bb07411006583882504be0e8429c853b08011246071810687672bdc2c683b301ee2432200c16900a312ec2e64043918a22c416b8b0280532bfc0bd80290af61b6c021805087f701941418b088097012c4588b02864b05f411882be81cf0c9457d404b95ea039c025825d04c21ec42bf840104ae03240638af70f260afc0328afb02fa065421d8b0881cf012c12e82610f6215fc200825701922c241fd8af70f9a165c15f8afb01ce1dc44b886dc81cf039c58384010096097413087b10afe0fec57b82bf13b61a1c58243fb818e2bd2078c5c10ee1039e0738af7018e2bd2073cb0701ce097413087b10afe095c200804b12e203c4412840281e30afc0be80c9066e1edc3af819081cf2c1c025825d04c21ec42bf840102062c140648a0501ce031c57a40e795ee1f342cb841101a32bdc2cb87cd01cd0256059888a8097231412e82610f620b5c583804b1036025404582cb046215fc0818b0504ae0fec06880f109222bea078c96d01e2263c3a685fb0e7e04e446387bc81e32c1c40d8a050b9a100c39f80f10f6e04e437d43fb84ba09843d882d7160e012c5828a05059608c42bf825701922bdc4b8819107f51ef630f888a8e9b03c43db884d050d1bee426888887f714ec14b87b707f5012e12e82610f620b5c583857f0206032402580c715e9012e57b804b0f9a165c4b8854102d203dc41286188bd305a4116858f0e99124658487010f15039e025897101ce1bea200c6e515f9040e0818aff08021b9457e440184ba040c57f82610f6222c4581857f020a2bdc0638af4820b2bfc3e6859702090d8657d8063065b2bec0bb8325888e06520e8c1a515f1040e46281d10f622c14130825d065a07443d8826104ba2c2c58285df11622c0c16b82cb160e09fc50388250802040c1e9831f076a0c92196c32d11622c0a196c2d705962c1c13f8a070659074658587b1161207444138825160e12ac2d48afa83a31ef457a80c7191e1ec4130825d01923cd45848f611616084c22281a100162bdc4b88ca31d7e14345828e2f06ee22c44208b031d020b5c165849109262c1c2548d63131e263457d8d2b0dc6231c6b881650e2a113429d84c708aa1e4c26d8af91a2e193c6bd83e10a36108c2f481450c1e0d841cb84b31c6e18e423181d10cd23a24167866a8f7b1ec4130825d076a2322343c98f104a231c25d861f0c6d0b5e58584ab05950b1e16382d6844f1a1c11346d583ce1b5457c47bb82fa1eda3dcc80702d11ede032833703290f5e1e18b9907ad1ed64a38bc08d9f19fc36747b195ea03340658b090ebb0c6c58588c48cdb2bec25680470939186e3ae85ce8a473994336435786ae)) (q (ReplayFast.packedGroup 6 0x345c0d38d2b0a361a74364863b089a0de4159865909660b3c11a8d2b0d3a2c0404e83b105b6165c57f84ab0e4e05ec1ec86db00d201e41f2807507d61844147830b06f50ec628d8597095908d613a898d131e262c585803515ee0ebc58482690026134c57d85451712211c46480d7160602f475f823505b238bc7408da51602328c3b3856715ee3cd47b086af15f2345c0d38d2b0a361a74364863b089a0de4159865909660b3c2cb84ac846b26344c7898b161600d457b83af0026134c2a28b011712211c06b8e2f1d02323c57a816b1b4a328c3b385671d7e3cd47b082350d5e2be468b81a71a563c0428d869d0d9218ec22683790566196425982cf07622bfc6bd8d831ac618a427b843d0b8638dc31c86f51d1213d42484235813a131c58084ab095e05ec11a8afc898f165c57f43e992ee0fa205ecb010a8a02742cb8aff095605ec57e820f036e02f403444ad9e023a046d28b0115fe35ec3538d8315fa358c1228629041a10fc71b863906da1bd4744866909233a8c23786750b9617542d6834b0b8e120647d8e951d5614821d8c59715ed004e57b801304ea262c01a80150901004e57b8035131609d41d88013090305ac585859711622bfc58184af05ad0fa603f861f0c690ec64ee89e3161209a40b5827502c62c24423863705ea0b821d7c035131609d45848b0b099e165c57f849111622c0a11fcaff170e08fa1c0caf9145e0fa21bac2bb062509a621d8afa847b0e0436e41899612133c170830705ee0bd40de819b04d2010c13641558d9215e208ccb0b099e124205ecafb02f601fc584872702d612bc17e82d903f22c042d284ab098e2be417086cd0cda134c22e8af703b225c43cb87170939027e0c58929124a05a201dc3b10152083a01acb0913162c2c4f189e513be263c4ee898d178e09d401a8af7017a133c2698b0112ee151457d8619118e046434382971192187c29d8947076222340c880d912b606dc09c84cd15fe05a4255817b00760c34141403b95fa19f404f8b0315fe2bf457d817b095605ac26984cf03f612bc2cd82d9095a2be4336803a813f08f42bb83e30daa12b201dc6d515fe05ec255816b1606134c33e83e3013e15ec0fd845d095e166c19f82d900762be205ec03515ee278c4ef8119017a2c0a0a6c5d50d2e1e3a05ec98d131e00d457b854512ee1e0c584898b1616278c4ef89dd04ea18644638687052e187c29d83af0762223405e80f7029a05a40c481b713ca262c5e3827509222bfc57e822d0cfa0b8457d83e3061a05520c4cb0103222bfc389872705c1055636a82e6823325ec2db403593162c2c58480351602133c4f189e513be263c4ee8275118e25b445882970c3e2bf4581849115fe05540fd8203040203e420c8753031214dc57d822d0f1604620c4c96d04be22320aac0351602262c5858b09099e09d44ef89e515fa15644c788c70c3e23244b689e30f06277420f83cb0b7e18aa08cc13909f900d657d898f118e22c430f8b03006a06dc150848115f900d64c58b0b161227744c789df13c600d408c878312da26342d289e5178e09d414b815500ca02a42c48195081a0f2c16584cf09a62bf410786e5031105563d3888d0d9a15f4206411995fe1b5c36680650f4e0a5a01acafd13ca07ec4ef87650832278c30c80fb12da263c463861f09760dd457f898d0b4a2c244c58b0b13ba2f1c07c8035099e134c2cd87b515f2055408c4035836e1f3457d87831612278c4ee82750f220b8425f83a70616018c01a43e98a5218c20c4c4cf09a6168457c896d128e254408cc1b7066a255c44583e90042289c0c44035806600d408c47a38ed614f419a879f9016254c4344791836e2c242ba825300ca0cd4443476595f60a840bd878313c6277446384bb032a1b3403287a6898f1d94263478f8b5a171c1a54783961210ec57d444b9b061b42018c0350061065e0cb863d1a561a72210c44b08411dc62b386c9089a180c3b8470f8ace1b2422685790ee11aae3e686aa8c37263c30d42098ece082231fce670c7d19a6733866888cf399c23344f59cca19a222dc4f508b51bd627a8e50896712cc22d460f9b36183a27bcd9b09ed07360e68d708dc707346b9400b839a002a0d0c1a11ae11b260d08d728acf068400544318ace10c221ac567086910b62b38d6e8427084c2164445842611120cbc1970859040e0818afa80df01bc57f402980522bea102c205161508de11b8b0087070e0c584413f863604fa2b7c56f15fd16ae2d58afa8043008457d448f891e2bd21e0ca8907810ea614c86f4810302043c8422f866e08ba08ac065036e04541d4401980322bea113c98f044d027e043809e89df3694109844503421b8c364860d0cb213bc387463195f21ebc3d244ef9a562bec57b8ca50a8e18c21b2cda51a56073457f8d7906ca084c30686e309dd1dde69581cd034e1b246d2860d0cb21e7c3874421889a1082398c7311b4e1b246b9860d0cb2358c38a47718cb21832210c4210c1913be27786588ecf065c222470f9ae635bc1bc460395fe35e41c385c086ff17fc00b860306fd1b260058d73089913be6b98d8709dd0e4e57b8ca50a8e082209fcb0b04ea0e4c583813f16090d966bc8aff0016113c22683871aca35c20f8c36503e111267218e4b089110262048af88b670aac58b8a39111507c6364870e81ab) (q (ReplayFast.packedGroup 6 0x18fa16acea10b5e0b521bdcd8302690dd6750846b06c33adc2e585d508c50c9e25384a11629089675c8eb3044a08e43d443179b4a2bec57c851b034e18ec3d0813485fb38bc1b686390c7e1d1a04dcb0908820b82007c00f095e026a16ec43f06fe0da216cc8bf1176107a036caf712e217643e6806c84cf2c040638266858b0c7c321428f88221b9c20c42698a8e082403486590da216ec6d28d83026e345421642659e4a288479342218d960884233423f95f60ce40f181b70a4a166211ac6990c7e08862ad8e4a842710d421f420582821ebc13240e188221b9c20640cf819e0384206415b842618f4695842680ab3c04750846f0b962c1478a8e9d0cea1d242ea8f251e4e1474229805500fd04d66b18afd041a13dc1c38d7b0c5101ae2f6806b079d035e18f8a7d064d030613f80c10cca243206ac0d5018309fc2558402815710fc2938628814f08ec2e3803480ff171c0b98eb280eb2bec0318299009d01a632b8555032d00d6166854e805718a42aa843480272bf4006c8c715f600ac13a84ed1a562c240348aff070e35e425d898f001a187c72180131d7e00d44c58f611616278c4ef89dd131a133c2698b011b4a0d942d286e50b362be468b81a70a36160c3648e2f0c060ddc11f865908ca329430a869d0d9618ec6c1820d1c6e392c32a84f511623c047178d7915fe3cd47408e891d4611bc33a85cb0baa16b41a585c70d2e120c57a8c8f0a8e1b1a034c9dd13c612ec006801316121e9c03286d680572c240158aff109a003400989e313ba25b444080650dad00ae426800d006a2c244c58b0b13c6277c4c789dd131a2f1c01584cf09a62c042d28afd0dca1c7c4b685950f6a220444584bb12ae0cd447d80a908a2083c3e782aa805701a41e5898b161612ac01a85950976278c00689dd109a25b444080650b1e2c2457d843b002627945e3827515fa00ac58086e50ebd01a601a8595097605ac006896d16122bec21d88b1160621344c58b0b13c627944ee8275059607ec57e8069048205dc0fe875e80d309d45e389e5002600344268afb161210ec4b680350b1e165425d89e313ba2204032898b11622c0c57e802b16020b2c0fd80a711162c2c4ef841d063e1dac29e84bf0dae125c29f85090eea1c8a015c29904f212fc36a864a801b003458188b0801b22c44c6807f15fa00d403a8aff13162c2c04e80130b2a12ec0608b0107022c24015827508720f8421582cb0942129c211813505d601a465287671ac606846bc83870b82369432c83cb15ea323c00683a707ce06ec0d28d171a7a065c1108435085a0bbc21f867b1c721bd405540c1931600ac13a82cb0796004c58480bd95f60a642df407f95fa01fc060807500d232943b38d630342180c01a8aff13162c2c0098595131e38bc03f81fb097605ac0158b09131a0bac17a819b160236942d28659017a345c1ed8e370dea2bd464785470155030601a807515fe262c5858595097605ac584898d04ea2be41c0867f145e2c040cd82f505ba0c841ba82c481573a0403a8d7900d232943b3856715fe0e1c2278e2f0342180c22a8da50cb212cc1678b0113163afc79a8f61086a02ac21f863906da3a2431f8697090e3a8c2e38eb908de175411d82cd069502f6580867f0f5e132c1d58729066502ae6d28aff070e35e4331407f9d0200d403a8aff13162c2c0098595097605ac6bc802b00d232943b38ebf1e6a2c247b08f01015626944d481fb006a01d457f898b1616165425d816b1612263c4c680bd109a0bd40cd81cf15fa2c04294895112ae2a142d087af0b4a132c4328acb075601fc36740bd84ea00ac2768afa81572be468b83db05d6065c71782f50d9238dc57a8c8f03362bf46b186030a8e2c046d283870ee2196421a84b30dea10fc167863906da3a2431f8ea30cea11bc2ea82190b5a0d2c2e386630d2d01fe0ad8125162d01d613a802b13162c2c58482eb05ee0bd410288c8805700ac3668012805701d425d898d131e262c5858b09099e2c042d28013006a027457f807f11622c0c060802b03f6003457a402b8646134c58484cf09ae0fe40fb8af9028202ac00c87b512b62bd4061808d001a00ac05e872a81830c8c58484cf16021694269809d036e1ccc57d80c10b422bf2060caf900420bf43da8af512b6030c046800d0e5e02f622e85ea80ff01d44c7861f00fe06dc57f898d131e262c5858b09099e2c042d284d300d2329400980351ec202f43728afc817b1ed46bc8aff1b4a2c043b385671d7e3cd426b8afb1a56069c57c8d170a361a743648f010c76113471783790566254c32c8af5191e3a042598547059e1bac3638e370c720db437a8e890c7e3a8c33a846f0baa08642d6834b0b8e120203fcb09002601fc1b083a680ff01d425d816b131a263c4c58b0b1612133c58085a509a6004c13a8afb00c615d40b182fd01822bec16e8063161210e400c805b07be008439081ad035202f419082d902ce1ed457a895b00fd02f605e8b0281830e0457e40bd9016254c37e831680ff023c1b94075806a0302034c03500261b342cb8afe8027004c46384ba80272bdc4f1898f13ba0fa457b83af16022bec584898b1616004c26484d3098a09a403f8da519461d9c2b3898d131e151475f80351e6a3d8413a8b89108e1e5c06b88c915ea256c5818e811c5e02f435780a915f2) (ReplayFast.packedGroup 6 0x2c1c2068aff070e35e47408001191e111457a851b05b202bc29b8539197634ac57b8ca507261c2c09b86570c76369436483790d421dc4134845b059e2bfc75f8b07061e3c4c64788c51ec23c042058d1702c20a5a16cc00107d6345c5838aff145e1ebc3728065118a2acc18984b505b209d432e851105c90b6657f8b070cfe28bc16c83b51191103657c87af0cfe0584041829688173cd428d8d7915fe3a043638e390dea0bf21f5c00115fe2c1c79a8d2b118a3d843728ebf1d020c3c7898f0107d614ec2ce829687d7323c222815b0d92180c2b38aff070e35e4227851b084e18ec6c186d1044638bc25982cf15ea2bdc6528547026e134c21b8da51c6e0b4621f82d086272bfc372858f0ea6038216cc31f062614fc27087b884ef1ebc51784cb0d9d093e6bc86291a5610a2115cd630d7107263388164825707241e082c082471034155411d845608c40ca410f947212da000cb0900022bfc2558391021e2bfc38988c4821f2c0c16c400191620002045c7ab0f8e1d3c205400196062314584871315ea2c0c0008af9145e19fc3d780ad0106022c2a38f35072215fc64784451a2a056c36486031af221042b3844d1a563a0475f8065049e38bc22a810f0246369432c84b3059e0fac65284d3046a38dc780811d0de20a5a087cc8f088a159c0008d1502b61b24226860315ea2c0c57c87af145e19fc05680830116093c71784551af234ac740838700ca231c13b8395194a09a426984b3059e04ac0878da482573a0471782351c6e2bd42a38f351d7e323c09543eb8dca1f3408284e70a6224da1cac6f1052d09de37287cd0bb2230c26e424f87222c0c2bf8c8f088a34540ad86c90c0635e42b3844d15f219fc3d78d2b015a3a041c38ebf15ea019426b8ca504d2134c111845b059e093c0918da500262bd42a38f351d02323c71782351c6e0474780424f994a004c57a85471a563afc0878da5049d047674a8ea108de3c547b08e810b961a7c08e8e9c824710ec57c87af0dca1e3406382990f32065402786ff02461dba127cc8f1e6a3a0471782351c6e04ae74a8ea108de3c547b08e811e0201542e5811d9d121a4c363801707e2064c1b7410f87222c0c16584a709423d8479a843b1d023afc17080c704ee0a643b582e71c5e01f411a8e37025604741858e431c960faa045c3910afe25b43728af70f9a23142cb85d9020a104406884d71192205c162810e80032c2428d8e81070e3afc647844515ea019421d81bb1e020004043808b00da04dc6d2824f0d9214e469585530dae329438581731af21dc430182690c761a8422d82cf1e6a38bc11a8e3708d6172c4628f611d2a3a8475b85d50b5a0d2c2e38eb31d3a3a2424f8d630c510dbe7b0836e83ab358c0ea424f888a195c6958d32837714f43b540019606000438988c480033c0458183910afe10ec37283871d7e323c2228af51af2093c46280131af22c0c1c8857f08761b941c38ebf191e111457a806505961284253876b084610ac25e814515ee32941c98137025601a46d286c90c0609a427b8d170f5e06c40de81bf037616641738395036e12543b785810b621654000424f918a0b2c25084a70ed6108c21584bd028a2bdc6528393026e01a4364860304d2093c16288c8849f36943b58f0116060e442bf843b070e019412784f71a2e19fc0d8814b097e0b9c116875a849f197426f822d049d13de74084450ee238bc25982cf1e6a3a547b08d79085a1a8411a8e370d3e3a747448693087e358c21a44d78dca0afc080829689a7323c57a85471af207d225ec0650f9a165c1928539020a014c3a084e90e3a05a419381e3035a06a4002813b02cd107e2a584bc849f163c147410f8b2e107c2bf82d7049e13a4486822d02a6043a088c40702960442266c065066e065224fc43f093d131e49b886684db0a4c139804303f209b225fc06502fa075a1c6cf6107610bbe1c6863a826b0bbc09a420980ca05f42d5419d8ece082432b86c90ace3a5469583a3085205cc0ce449795fe2acc24b44ad80ca05f40ed4487960e2acc243829689230cdc220888a890f1a2c17244818b9a17a221cce2f1a56146c74a8d17034e160c0aa845504c2109c21c447783f2010c24d41dd82ea07741f3446780ca079c1794463811215c2049c0870126137a1b0c469046a0d821bdcd7b06f5117621685550c750fa63b381550872146c57c8d15085a0fa2229c1550e1e196432243e587ca10fa221c9cd07ad029e2ea80a6887318ec1e54405960e2094755819305f623e40f18a0703b609ec202437f9b060dfa20ec6c70d250f2621d83c8881b2a1404f44039c5e18521fcc2b50c310fae74a80551d120ddc32a43cb9af6360c1f2860e81ab035417d438184fa0e021bfc20d06fe04d211ace3704690f261e5819485ab34ac00586e3089a0acc23282cf08d2172c57f8155050619645838f130c2a0c3c16a41ed9d523aac0c98351069207b21bdc63b06f50d5e1b6844281ab1b4c1ab40c19b060faa058c0d5018102b605880ad07910fae31483ea86c33a841b043eb9d0204d471b82350ee60ec211ac6f504690fa66bd8d8315fe1b44307837f07cb358c31443cf826a0dfc10643b19d021d1a1d7c73d0e7217ea16ac4770d320b52168c6f505f90af64c785ce824f263c15e409995ee026409382d080ff01fc78343818ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x256c14e43eb9082254c405887310d10f06584820309190c5657f83c10f5e19fc18a8b07082232946478af5088a0e4c0348af70a8e0c54695870b08ba23144588e811c86000436486030b7638bc30a83770d32159c226822309661b2c1f58e371c9619547448ebf081d1046041840c881f3d8479a866a87d7146c6bc8d8315fe0e1c33d8d630c510c564588001078228bc33f87af07d622c47408e43000232946478af5088a0e4c03486c90c0616ec717861506ee1a641e080650ed606c474a8ea1118a3d8475f8d631d02390c6528c8f15ea11141c980690d92180c2dd86150d32159c226822309661b2c2378b091e02172c6b6851b08762bfc1c38d7915ee34ac18a82e70e1638dc12a86291c96369432a843f1d121d141ad43eb9a2a02b44628ebf1ec23a047218ca5191e2bd4222839300d21b2430185bb1c5e18541bb86990ace113411184b30d962bdc69584d31c6e392c32a8e891d4611bc33a8aff070e35e42a38f350baa08ec74a8e9d07d6171c0a8440d82c20a5a1f5ceb30d2e064c2ae801704490f067218001194a323c57a8445072601a436486030b760f6c13e837711623a0434c8567089a088c22d86cb15f2146c68b8aff070e35e457b85471d7e23147b08d2b044a38e472586551d123a8c33a846f0baa08ec1ad43af9d7e171a1adcf350aba1a5c780878e869f06dc2c0426d9606179c305849d011e0d3c19f424392ae0f02112cd63072d0876364864f0b7507763148697087e15720cec32b0ad2078c25f80fa827b0b3c11a846b0b961aca07ecf61044903ee3a9821c81c704f457a40b18bee12ba057c63b1a5610a201bcc8f084e2bd4314843c80032c2445880b115ea038c57b8547194a02bc1508b0301122be433f87af010600044618613145e02b474080fb04ea0e741cf831b0b6203f474a8b07118a3d84461882515f23cd43d78a2f0cfe02b40418c8f15ea019413f80f7033a103c01b88c7008a1db20cec4450ace34540ad86c9089a10b41bc8e2f08aa34ac2138ebf05e60654059823105f60fa413040fd81ae232207dcaf90cfe1ebc0418b071186184c51788c90e86044425d88c681ef0194220887f0df1038e0588af90cfe1ebc00080af145e02b45838b0315f219fc3d780831186209407b88c9145e09d432e86130cfe1ebc06b827f118e0a5c265850b02d2163430c80e301f6104a07bc613118a19fc51787af09aa231c25d82970996197428581690b1a186446480e3048613ca075c1690dbe0fe206bc0d7022102ce57c87af0a2e1ab414b4009959a262c00482a9055a1e5414640b18a3602bc75f8e81160600045838c8f088a159c57a8065118a3d84420896d104a3cd407e8da50162000c0598539092234ac1798af707261c2c0ef808906b6195c31d818f0d920de422686590c1a03ac1ce84631d2a0982075c2f31e6a3d8416583e10efa04740d8843881632bd405780fd1b4a00045838f3506ee23147b0851b1d7e3a04581830f1e26323c222856700ca02c41ce839f1e02067400080b104ea14ec0ee833715ea03ac17d868d052d03ae07580af01fa369479a88c51ec2111428d8d2b1a66195c29d80f702aa19643878ebf1d023a54130419d95ee32941c98547011216c423186570636390c3648543089a103c717846705661194167826d15ee0a8457a8547194a3d8428d8b07061e3c4c64783870c9a0672136c1550cb2185434c83b10caa392c71b837b1a5610a20eec0eb0a3611146958d330cae000429d80b104ea2bd405780fd1b4a23147b08ebf00ca119c17981df03c6063c1368b071186184c559864d0f9a0774150819502fa12020eec7cd0bb22c1c559882512da0ecc0ee426d82aa1c3c32c8e951d023cd413041dd896a121a075c0af0e3203ac0c984450ace146c6958d330cae1b2422680010a763c0479a88c51ec202bc75f8e8115ea21fc1368da51c5e0acc07b81550cb212cc16781dd1af611146998657041a360c6b18d6c83bb08d423585cb084a175475b8e951d4103f6021849a81ef2c1c348868b052d02c60008b071e6a20944b6884106ee23147b0851b015e3afc7408b03191e11142b38af500ca13541658e9501ee2c1c461882512da21044628f610a3611142b38af50a76176446386131a5612ec0b28d330cee195c364844d01fa0cdc248868d0162097c464858d0e862434071841481fb06042548f35160e209403283e105e6047429e842b084606c40f6843910fe18b407e85fb01120faa07bcaf70726022415081370cae3694364844d01ee0cdc22084910bf6390c2568d2b0746078c0f3870b031e18ec1bc86590c1a11941678469000e0dec13e86991d423adc2ea823b084903de1508f35160e0c3c7898e2f1e020774721811d08a60ce40c940079122224c4478b07104a17ec461896d0dca19341d7868b0e7e05a42d288c7121a012407b89290b0207dc00387b30d450fae37383b283bb0f840ee877c876b1ebc517867f022102be57f8001160e02bc57c87af0cfe05840418296815f146c057844110820ddc721833715fe1b9475f8001160e0c3c7898c8f088a2bd44b688c5104a2acc3488f6109221ac4695868b0d122bdc65283930e16097c2a381370cae18ec27382971b4a1b241bc86a1036e02a405087710cb209f4256845b0d96079c16c8d1708163c0216cc7af145e1b3a057caff0002) (ReplayFast.packedGroup 6 0x11f478983dd088a358c0d081f91b4a3cd4439887d1a56086c1798d331af603dc2e085bb084216e422d82cf00263a042228d63034207e46d28d2b1a6603dc210845b059e2c240fe81ff1e6a2bd428d8571036238bc6518d17046a38dc01b835700d1004e57c8d15076a109c5448a851c5e08d471b83b1093e0ef4059862902d234fc2af82ff0dbe0ad44a883ec8013000400380310a7214ec6958013116211146b181a103f2369469980f708421c542dd8f3506ee3a047218e2f0c2a1a647808465059e2c1c1878f1303f207ec75f80091ec20ec432a8e4b1c6e0f6c5838e95081a09842dc850d05f500262ec8a7d0011004e584843b006205ec22280011ac606840fc8da5000e34ac69980f708421c542dd8b810a7614e47218f3503f62bd403282e90ed60a0c36b81d700a6086c2018e2f1d7e06dc10582a3194635ec22f83770bb2363c36585b91c6e392c32a8669004e22c47408e891d4619d423785d50476004c26082df020e1ebc57c8d170a3600dc1ad88c51ec1004e009853d0cba22c47408e891d7e05a43b486d51ec234fc059835b03620432013c5d900fa3afc29e884d08760e440bd8b5703f63c542d38067095e3c0401380f5160600b42ec8a7d11a61264146841f0cee1c12016cf6107623c9c2b4832b07de130416f802d0a9203b4083410d9a2e00da07aca8d01ea1d844a9879f1016136433b8acb0a5e0ee207bc6e102b500c60038539000200c458381fb000e2c2457f806501ee110455985970e3605f40ca82550f9a16744b885d90cc2201c07d884d052e04e405480a1098e07da07dc2e10c2e09d432e4031800e03dc00081fb0a7600c42ce829680632c2457f87cd072215cc17582f510e614e4426876b0a7a1e7c4628f6103363a04695853b03f63c5401887af0b021ab414b40319c5e11142b38d7915fe0e1c2278b09072215cc17582f5033636941598d630342180c32c84b3059e3afc2208f3503f62be468b83db0a3600c42138e371e0218a416840f7800e14ec07b8af901f62c1c57f8161052d03ee57f8387088a03dc68a815b0d92000432785671af2113c10e8223000e34ac2138af90cfe1ebc5c085391c861f3479a81fb05d22134201845f06ee1b2c07d82e9109a07ec54687a3066503ee7408699118a03ec3208ab3092e13fc4f582be81f73c547b08e8106ee38bc7218ebf1e023a54750869f08de3a742e58e890caa392c71b836d15fe0e1c6bc863b1b0619ec6b1862881ef001c29d800103f603ec003853915fe1f3400081fb0ed614f407b80130cba2acc33040f7800207ec0038aff0f9a2c2429c843b006211146958d330a36195c1c3821d1c86100c4588e8106ee1a64364864f0ace35e4227822308be0b3c3b58f011c5e210479a8f1501ee0f6c71b8e4b0caa01a207dcb070d0503de29c8aff0f9a07ec03287af03620b9c25f825501f6106c2c087510d7613ea034cebf118a0e32018c19d15fd001e0008ca5191e2bd4222839300d21b240188d630e2a16ec0fc8da5084235b40ff8af70a8e3cd4584806501ee001c2208727021a2be468a87af0cfe22c42188e81079e116c75f82cf1c5e28bc71b80ad0dea0ba45838f13061e23147b0822504ea197478085b504360bf46bd8212844b2c2422082e0821b2c2402f875d0135001e000803103f203dc6528c8f15ea11141c980690d92358c38a85bb1b4a10846b68af70a8e3cd4721800715f234543d7867f08620f3c22d8225160e043474082cf118a3d847178377010638dc11a8e4b1a5619547448ea30cea11bc2068d7b086a0b742ae8697047208ec1d7837c821b00040fd800715f219fc3d78a8d06aa22e427084cb12a628bc086829e844b00c45848af70542019414140079c86000401881f901ee32946478af5088a0e4c03486c91ac61c542dd8da508422c2428d8e2f06ee12cc30a86cb11623a0434c800700622bdc58480650dad001e4628225160e20944b6884115ee0a840fc8065043e2acc10d84cd03b6124404a81e7000d08966bd837b0c5238dc3b98e891d7e3d8479a866a81ef323c57a8d2b0e1500c6000831507d6323c2228ca515ea0e4c03486c90c06159c22680010b76088c71784b3062a2bdc2a38b0900be00c44588e81059e093c75f8065161211045838aff156623147b08e2f1c6e1bd4740830f1e263c0428d83871af23cd40fd82fd1a56089468b87af02c221fc43d8691118603dc37384bf0b4a09540d883ab07c201240b7875c87d72be43d7867f145e02b41f58d2b118a2bd457f8b0911623afc1c885731a2a2bdc65284d3191e11141c980690d92180c2dd8e2f1c6e3a0411a8567089a088c25982cf070e35e42a38f3505d63d847408e2f05ea066c6b18da5086a10fc3498e891d4619d423785d5047605442e38697042e005c0c9829c87d72be43d7867f01062c1c2068afe86db005c1f881930c8d0a767598e951d39093e584874d073a162a10cce2f0d260db43344031862a2c247808af515ee017c28d8c8f088a32941c980690d92180c2b3844d000216ec1118e2f0966110457f83871af2151c79a81fb07220bac0dd876b1d7e21043a682f51c6e066c6b186f504423694127843f0d260db433483eb1d023a24751867508de175410c85ad118a3d841a585c70d2e198c68b87af037e06c40de80210b3206dc0bb8581074e1aec0b780310996)) (q (ReplayFast.packedGroup 6 0x222206ac8b11d02390c1bb8d150b0602f4647815b0d92180c2b3844d15f22c2457f828d0a8e3294216806b0446119416788c51ec21b946958f350f5e19fc517814f1d7e102427c84d3002603642678237005a1f3c06a846b1d0238bc71b85231d123a8c33a87ad1d663a5474e40e182b20e6a06cc8b115f22bfc3d788c51d7e38bc14e40bd95a62e5457c80e112e2230c13480bd0f0e132c0048592817b09a457c87af0cfe020c5668ad3020a2c244588b03017a2bfc05888c30c2603842208b0b172a28bc1e28045033609d41cf82d1159a2b4c57c8b0911622c0c57f80b1145e19fc0dc87af001213e404188c30c2625c4585872705ee090406b829704fe089c0b4858d01b2209430c42d185a2174403080cd075606dc30d829685a32c245668b0b15f228bc33f827503720e7c1ce8ad30f5e002427c80831186184c57f8971160612bc12080d7052e09fc11381690b1a0364412861883372be43d7867f0106066c0c0829683372b4c2b98af90f5e28bc33f84f901062b3458488b1160602c446186131616066c12083a70e8605bc25d811084d32be43d7867f010609a4356829684d32be4584810511622c0c5668b0b017a2bfc0448701074e018c517867f0f5e0f14022826903372b4c584844105c102c65858b09160e0e443898573016102f657c87af0cfe020c05e8161052d02f607087cd16122be45668b0b051a1b9408288b116062b4c5ca87af0cfe020c583839105d215cc17a80bd07561ab414b40bd961602f40cd83250595038657c88c301c2132c46340e195f21ebc33f8b09159a2c2c08288b116062bdc0708aff01121c041d38063145e0f14022826916121104569877c833f2c1c3ce819e81c3038457c87af0cfe020c20642b595f214b42784269818a0c6a070caf7161204144588b03159a2c2c5698b07072215cc070819f8e02022416840e195f21ebc33f808301c21ab414b409d961215d4073811b0efa05f404e80330afe10ca070cb070dca041457b8063161211045668b0b15a62e5457c8a2f0cfe1ebc27c819f15f22c2408288b115ee2b345858ad30f5e00243e380631a2a160c65281970d92180c1c38d79191e09a46958a2f0cfe13e426986e5081238bc71b86f51d02159c226822308b60b3c78a84411596053c49b82b50ea6163c06e890301c10ad649b8d7910820e1c57c88b11d0234ac5668f6115a63cd45178d151d7e14c42b4851f05ba0bf4780419f87560bac02180bd05320c2c0be819f0d7a106a06ec84112da1d4c2c780dd11260aac15a8a9d0c3103764468159056a104c19980dd150a1462126c6e50cfe1ebc2838b17150a0cca082caf905fe0b8c57c87af0cfe020c0828161052d041617f8b0915f22b34585828d11622c0c3d7867f01062c1c16f8391020a1ab414b41058f9a1b944588b03108225b45698b9515f228bc33f87af078a13e41d58009008a010c355824d02090b8e18a88c305c6132c463431595fe22c45818acd16162b4c5848af90f5e19fc0418b0708760e44389856f050207ec41383150d5a0a5a18ac84112da2b4c5658b9515f219fc3d7814f075600243e4821311120aac5428332820b15fc2748105050d0bfe4588b03159a2be43d7867f01062bdc17f8af90f5e19fc041831502c20a5a18acaf711622c0c6958acd16162b4c5848b0708760e4418a87130f3a05ec25584af00ce0b8218ac8b1159a2b4c57c87af0cfe020c75f8e2f053a1ab414b42ff95fe0b7c17186ad052d0bbe4e7800d07ad0b8e57c87af0cfe020c4618613104a21044b68ad3145e0f1400488891102215446382970976110c15e42df96162b4c5848b0708760e44389879d02f612ac257806705c10a7674083771c8634542c18567194a065c364844d0c06115423282cf1af20e1c57b8f6116163cd457c8a2f0cfe13e464784d304d2004c71b85231d123a8c33a846f0baa11c40a885c70d2e120c16e801703260a7216ecaf70a8e32946b1839685a32c1c1cc85f702c50a7e57b89710321057e7448e9500a900a657f815f00520184257428d95ee25c40c881ff00010a2626786b684ab2acc37287cd0b2e19040828331096d093e7598e951d39090e46385d9118617f20c8caf70bb20642037cf151ec20ec4780406b95fe35e41c3844a805f2bfc255817b095e1b6c0378029073200bc0354053994a3694277842900a601a2026c2a10bfe0134122423992b60ab2112ce2f1c860ddc34d421384e20e82015caf70a8e3294385802a80a7014c10641ff8dca07fa105ce370a4507fe3e6879a83fb2c140068475033907de0328282833b214c42b83d6831b225c44a80410c65003e5858391002a003c0fe82e30f120a220a7cac5048504e6215818c81731b944a98b0510162a3429e86c50f3e142405c814f02d212ec45388a5014a16043d58b17153618ba086c6e50f9a129207bc4451a6603dc214845d06fd03d6228830281db018418d40b392d625444a3407d95f2146c68b85bb0da204dc1778d8280d3116c00982cf06e9014e09a85550861004e721827d002500c60ad84270c761a8457f83871af2001c224402d8f5615b2013c173010e1012009c3770d3100260008b0b1189001e1f28e388003001c29c8b0900620004004872705d22c1c2208065000e0c3c07d85b51d7e07fc0fe862d073a07ec30b8275063622c4740816b1e02) (q (ReplayFast.packedGroup 6 0x2b345858ad3001202043098a2f0cfe1ebc0db8787019e11044588b03027203540f381e503c206c40d581af05b20f841ee852d04ea0e7c1d38727011a0c8c06b84a3095211642f38549067e01ec07440d5961211040ec8279004205f40ba806115ee0af41b1816f06361df2067c78711862e5456980090102184c517867f0f5e2b2c0a7896d108209bc05e82d9118e0a5c25d80d5057902fe4618b9500562b345858ad30012020430987af08ee16043568296817b09c409282ab150a0cca041c02d172a2b4c004808115fe058414b404592da2104376402d945e00ac5848acd16162b4c583839108761dac1748841036200b458386e515fe196c464402d805a1aec35786ad0f0e1b0c581804502f612ac179808305ad01165698acd16161dac0d88b09108210ec5178acb029e2bfc146859902fa106c0cc886510020594463402d80562b4c5668b0b160e1dac0d88b0908761ebc0168565069e158a016c02b16122b4c5838f01159a2c2c3b581b11c5e0e44420843b1e2a1ebc5ca851b15fe0a3400c859902fa00b4584843b00562b4c5668b0b0ed606c457f828d0b3205f41c88841145e1ebc5658b95029e1afc05e8a2f16122b4c0158acd1616210435f843b0ed606c457f828d0b3205f45658b95029e06dc09282e700ca020414b85e515fe24dc43182b7066a0aac4d189a9153a011447d818a817b0eac20d82990e9e06640c480090a26218c0ac80f6805b0b6464780090a5a02f457f83871a56002c6bc844f088a34cc32b86c90c06115479a8b09159a3d845698ebf036e1e343e68021067236943858e43031e0cac32c863b06ee22c423286a11d0200b205ec3ab08360a643a98751031225b4143408380ce1bea016ce370a4604f2015c0dd15f22c240158441017a1ebc33f8083145e053c01688c30c2602fc57f84b101c22be43d7867f0106033c3568296819f2be4584802b017e2bfc05e87af0cfe020c01688c30c2612c4067829681c32bdc4b885d9052e231c35682bd044e263c30d84dd081213e40be80650fa6076436f81110cba2a140b485330b1a0eb206ecb0b1189033e03184410c3502fe57c87af0cfe020c0168161052d02460eb827902fa06dc219402d95f22c2401588b1160602f43d7867f01062c1c1c8802d033e2bdc14682970ade1ab4048402d95f21ebc33f8083005a1ab414b40918dde0f32022caff153a17d2016cb0900562be457f87af145e19fc05e84f90dca10240418841008a000443d8873099e08dc2e2802d052e24e457f87cf036e28bc0a78869100e08b40cd86850e6e1cd407584ac808b02f44638b0900562be457f828d0f5e28bc33f83c5008a031437284f90812018c58388b10106024426782370b8a00b40db80bf102e207411681651272209c58185750482132457f83910d82241448182bb0832130c0be85f902c6076c22b84a1011a07cc0f781b8817f02fc49c8af90f5e28bc33f84f90812037457f87cf15f21ebc517867f078a053c4478855066a0aac5428a9d019e040439a89c302ba1862067caf90cfe2bfc37287af150a1c9454e8419019e23ec08b845081bb2bfc3e7884112da28bc0a7888d02b221a4403822d03361a1439b873507f205a205fcaf90f5e19fc0418296812302f457c87af145e19fc27c802b16122bfc14680630dca2c1c1c888b1160603840db87cf0122205c11685ef01f9024657c87af0cfe020c14b802b16122c1c1c885731082231c57f896d15f21ebc517867f0dca13e4204828d00c622c458181810482037414c878b05721dac10186d901220b1405f888c81bb2be445880bd1082231c57f896d0f5e28bc33f83c50dca13e4204814f005a0244446888f10b20cd415580dd153a045c29884510d0a23ec20c41b98a920cea062c06305ee03120cdcaff0dca19fc3d785e513520cca07ec90512061062070caff0d02018c3728b0908820eec14c84ed06160272048c6e50f5e053c0ac80e11482072c07b8841145e19fc06e853101220e1207bc951049900ae05e8af90f5e19fc04188c701b202f44638b0915f21ebc33f8083145e00ac46184bb0c26132c0b2876d057a035426783cd15f21ebc33f80bd1082231c01588c30996020c3098b09145e12ec3b68165057a0e5457f80d5099e36944b68825015a089c17d8d15191e056c2c186c90af235ec4628f611a56109c2b3844d11623a041bb8e431e6a3afc57b8ca50a8e0fa41118465059e03dc009846b1c5e38dc2918e891d4619d42ea84710cf200d206ccb0b0de60efa06ac825108225b40048889110221544e683d6805722c458180bd16122be43d7867f01062c1c1c880d50056231408c824280572be43d7867f010600ac3568296805703545838b0915ee22c41508547194a2be43d7867f145e25b4420839108760a0441380ad02f612ac1ea8d15017a323c695842702b63a041bb8e431e6a10240e98245032600ac57c87af145e19fc204896d108202b458388b116062c24041814f0dca231408c802d0b021f3c39680d905562a14199402b9af615bc1f48da509de358c0fa84650056004c167843f08d638e42248e891d46066c1bb8d1515f2223c2008e2f118a12241b580fc83370fec44440d5817a231c57c8aff0dca03542ec810481ab2be43d7867f010603543568296820b1f3446184dc81b3222444581c7055e0382056c895015a) (ReplayFast.packedGroup 6 0x25b4458846503a2222474083db095e22541678e37004a148c179821d1d12078c112832b0a1d00760678aff053e2c240158ad3159a2c2c58382e900620bd41c885731a56002c0168d170b06069c364844d1c5e180c22a8aff0dca0e1c00f8d791e021dac21d8f351ec2146c75f85470032018c1448da50cb212cc00e87ab0e9e106c0be859901ce079c0f181a9034a06b474a808b031e04bc03783e71ac6041c1ed82851c6e323c07986f50442042c2348ca505ba172c331869304321a52037c12f05ea16c4458849516050076695800b005a345c2c181a70d9211340158acd16162c245698b071c5e180c22a82e900620bd41c885730512369432c84b300c60064780876b085610ec78a8f351ec22b2c0a78ebf003a05dc19686e91d2a358c2cc82a701ae35b40f186a1031e38dc37a822108d2172c1e385ad0baa3adc75082351d0222c200ecd2b001600b468b8583034e1b24226802b159a2c2c5848ad3160e38bc301845505d200c417a83910ae60a246d286590966006457f86e5003e3c043b5842b08763c5479a8f611596053c75f801d054e0a44037800b0b061b242268b0b16122c1c717860308aa19642598aff070e35e4780876b085621040dd8f151e6a146c3aa81990f3e109c740863b059e1a8471b86f5017e140406a406f883605f42cc8e9501ae22c4740806f059e3a8432481e3031d0076695800b0b061b242268b0b16122c1c717860308aa1964259806305d20bd457f83871af23c0442081bb0ed610ec78a8f350a360ce40ca802102fa06a40d6841b03321e7c2138b031d0218ec00e82cf0d42181471b86f5017d01be740822b046900c6695800b005a345c2c181a70d9211340158acd16162c245698b071c5e180c22a8aff0dca007c780884103761dac21d8f15019e3cd47b08b951d7e390c05b837711621e4c2328e8100fa0b3c3bd87991b4a1964112803102ee358c2cc8d6d03c2078c0d481ad0d42038471b874f0116148c08383b1050a1c0c28e832b06e6097c05a835d10c500c64588e8100562b345858b0915a62c1c0168d170b06069c3648603019e2bfc5ca879300fa1e646d28659044a34ac005844d1c5e11541bb8e4308ca0b3c00f80b70dca3c043b5842b08460ba421d8f351ec2146c75f806f052203843a7808b083604bc0be859903c606a40d68b031e2a2c1c24a85b10062019c06e83b080df22c4740802b159a2c2c5848ad3160e00b468b8583034e1b2430180cf15fe2e543c9807d0f32369432c82251c5e390c30a8d2b0016113422a837708ca0b3c00c801f016e1b941c38d791e021dac215842308763cd47b08acb0a36053c75f833900de063c0f081a9035a020c3a7808b083604bc0be81950b061b2430186590a8e2c0c5848b071e021dac215842305d210ec78a851b191e125421381090b6218ec65280670d42037420540e191623a040158acd16162c245698b07005a345c2c181a70d92180c0678aff172a1e4c03e87991b4a19641128e2f1c861854695800b089a11541bb8465059e00643728387003e35e4780876b0856108c21d8f351596146c0a780e112da0e1c01588410a36053c3a98751050e05cc001808281c3106c0be859903c6063c04140dd864e04ec30240839d7e11ac2e588b1160638bc5858b0707223c5468b8f61010638dc1ed82cb06de0c9c28082650b3d020e4588f151d7e148c04183b105e2140413281c30655033e5668b0b15a6000203ecb0900562c1c75f851b1a562b2c5698acd1ec23cd40168d17034e3c54585876b08563c0400f88b100fa002c2c186c9089a38bc301845506ee390c2328e81059e2bfc372814f05320a9c1488da50b0219643d58225084e18ec3508e370a46035c1d8407d961200ac5838019003e2b4c7808acd16161dac21d802d034e3cd45658b951a560ce40c7806f035206b468b8f61019e002c68b85830d921134717860308aa0ddc721846511623a041678aff070e35e40158b0b1ec2146c021813700fa0f6c2018e3701061aaa06bc50104ca03562cf832e819f002c2c186c9089a38bc301845506ee390c23288b11d020b3c57f83871af200ac78a851b029e3afc6d286590c2a109c31d86a11c6e148c041813d05e2140413281c5065501be584802b160e006421d8339031e34ac005802d1a2e160c0d386c9089a2b345698e2f0c0611541bb8e4308ca22c474082cf12da007c57f86e5070e35e478088411e2a3cd47b08acb172a146c0a78ebf0b3205f420d87530eaa1d4414384270c7601ac30a822501aa22c457f83871af238bc0158b0b1a2e3d8428d814f1d7e04dc1ed8e370a46020c067806e81ab36943508e370a46020c09e80cf85e214040e240b795fe1b94584843b172a079c067896d15a62b34585884103762b2c0a787530e9e1d543a8819900120a1c28980b702b2153443140cf883605f425f85990f25007e695800b005a345c2c181a70d9211340158acd16162c245698b071c5e180c22a8aff070e35e478082e908763c5479a8f610a3606dc3c687cd067a369457b8ca50cb20ce434e84b3031e18ec3508e370dea0884041825305ea0e0c2d88097003e181405fcf611d7e358c314843f05fa3a0445840839d7e390c29188b11c9619a4740846b1d12172c75186750baa054464785c705ba01ee2ae8696805b020c05f8083005a230c5ca802b1612)))) (q (q (ReplayFast.packedGroup 6 0x5842d2808102c9007601885a502261a2c3c2841a802b2c24583802b003210ec57f87571e2a0014222851b1a5634cc32b86c90c0623147b088b11d022c0c42083771c860e1c0058d79089e3afc79a8f011c5e115423282cf002a36941398515008604dc3b187b50b76063c4ad8225091e18143248e951d4100564588e811c860ddc57f83871a56002c6bc844f000a1114015851b1a66195c36486030eae38bc22a8465059e3cd44628f611d7e1964112801d1c86323c2228d2b1a66195c364860311623a041bb8aff070e002c6bc844f08aa119416788c5118e1b9475f80150e161764082401d9a2e109c31d801f1c6e148c7448e9500a900567b08e810c761a8471b85231d123a5402a400591622b345858b09005634ac0168d17019e00741878005002a2b4c23b8da515ee25c40c881a70a36328c34e837b0b06055431d83cb0e1e116c01287191c5e38dc37a822100660e447898f011e6a3d8475f8e81046a013c7b080870326192474a8ea0809f20944208b0908822bdc4b8802b1e6a146c02787090be2091c12f80fb03be223418682f8809f0c3c0274033959a2c2c5848ad31e02110423b8da51e6a3d8428d809b07c21c9c211842b006612ac25184a91e260514458804f9c5e38dc37a8af712e206446bd8ca31d7e3a0417e8369191d00960678af712e206446bd8f35159a2b2c28d814f1d7e390c1bb88b1104a09f474082130d961a646c88e2f1c6e148c7448ea308de19d42ea84711ec23c042d6834b1ac6171c31485870d2d00560158ad3159a2c2c0028b09002a1c04027839d08c62c0c458401580562b4c5668b0b000a11dc6d2802d1a2e160c0d3801502aa196438782a1003a033c5848f351ec23afc4b688b1108220941378e8109b6225419c8193004a0e4474a8260804b0a84584896d1082209426d833904de22540c9888f0b6a3a0468b8583034e1c3c1bb8e4308ca0b3c581888102aa19646bd830f1e6a2b347b08b0b15a6146c17083e10bbe38bc780805d004a01bc1908241095e040a037c7431ac635b46c1820d1c6e148c09e8f130efe00344f485630cb6079c0498ad30e86053c565884112da09bc1388895104a055c4408e431186011403787750f0e1e040a78acb04e221041878f35159a3d845698b951a561d0c6b18417066635b42b5867702ca109c0bf80c110aa0bbc789406f813e0c0c3d58703020d01767408d170b06069c1bb8e431ec23a5416a404f961211043be808911622c0a00ac00500562b345858b09002a11040318701023a086c019839d08c62c0c4584015803a2acc37280050542033c0158b09159a2c2c565814f12da22c4420882504de2c0c26d8895111e022400a804f06360174179819503ce05f432685e8809f25b40678b091082209426d88b116062b4c566804f0c9a1b542cc821f04620b2a027cb0915a625b40678841104a136c44085df029e2b2c137801504e2223c448889515661b945ca80450bd205f434589db139a166414b83d703ce2154464817f0e861dec1c4809f0e0616ca019cad3159a22c412b401584e2224444a8ab30dca1dd43e382ab05822a1404f867d017a1932002c0cf15fe0a7c0158acd16162c245698d2b172a2b2c7b0802d034e033c00e80311e020c3c02f80331e26001400a82891b4a002c68b85830d9211343018e2f08aa1964259802b15fe0e1c6bc8f350a363afc4588e81059e109c31d801f1c6e1bd417e843f1ac618a2002c8411a56002c0168d170b06069c364844d0c062b34585802b172a2b2c5698f61019e00740188e2f08aa2c2402f8005073a0a246d2865909662bfc0198f131e020e1c6bc830f1e6a146c75f88b11d020b3c213863b003e38dc37a82fd087e358c314400580663c4c0158b091a562e545658ad3159a2c2c7b0802d034e033c00e803108822bfc55980630626017c0058d170b061b2422686031c5e115478083871af20c3c79a851b029e026c1f0877d05ea05bc1448da50cb212cc00280b91d020b3c6b18d6d003e38dc37a80bf084d0016061816f00562c246958b9515962b4c5668b0b1ec200b40d380cf003a00c42208aff1566018c18988c3036e1e1c3e683390042013c08981e7012e0594326800500f900ce5848d2b172a2b2c5698acd16163d8401681a7019e0074018844115fe2acc03183130dca053c00681bb0cba2104019818104a6125c0b4849715fe25b4412825f111a28e44f5841b0a0e254414b8863014a1392019cad3159a2c2c0158d2b172a2b2c7b0802d034e033c00e803111622c0c0a78b0900be2c2c12083830ed610ac211839110820ba42208aff1566018c18986e512da2094185806f16160e440db87cd02360f2401981d080df125c12f888d147227ac20d82bf0a0e02740c382a7052201ba03ec4e502d101be19384eb063100c657f8d170b061b24301800b089a00ac79a851b029e3afc721837712da22c442088250f2609bc44081571d020954652869d0c7601ac1118465059e00c40a7827115fe2acc37289cf13d610640a388fb08a100c67178225003e38dc2918e890cd5007e35083db026e369200ec0cf1a56002c0168d170b06069c364844d00562c2479a8acd16162b4c5838f15072210ec17488411c5e3c0400e847702f612ac1408da500ce209c159801f01622c0c458401f9c5e345c2c181a71ec22c2c75f8e4306ee) (q (ReplayFast.packedGroup 6 0x44c345848707fa17343c28a07066e17a4042804500ca0004266809904f6047411484c9098a085424e81e503c20b4c1a2812d0c160a2a00fc14f0056002400c896d108200744628b0b052a369400284450a3634ac69986570d92231c461802d1a2e109c31d83790cb23cd44588e8105423afc00f8841000a1ed44a8802b001200644628b0b052a1b9438f896d156620940a7806504de0a940ab8895066a214c42b8a3b02562c5c542809f0a11007e1d180271e261ddc4628f61061e0c5c7808e9500d1007655986e5104a0a842b186d703ce0194326826f054a225444783351476273c4f585e90f8e048a00cc02b0a3634ac0028009160e1b3464784451a66195c4588e811082231c4b68019087605ec2c8818f0dae01943ce8f150542151c75f8f35003a00ac0048b070d9a21044b680050dae0194150856303ce10ec0bd80190f3a1d5c372808909560e4414085a707aa1c44413824b0306023c44488c3066a097c0c6867d07c61ce434285a50f6a12944ad80e9035a068c303817900ce058a00ec0150bb20e3c2f08ca50e1603641f4863b09560e4414083d5104e358c0268889118a225474a8f6106563c04029401590822c1c21d817b118a1ed458588c912b612ac1c88281005e1c4402c808f008e0d02004c00500562bfc3ab801500122bdc4b888c5116206447b08e8100022c24651876711862bfc3728af70bb2231c3e684dd034e1b2430183871a56002c6bc844f0a36345c34e863b00d6088c2cb823d12e2064475f8441099e369401d86a11e6a1a0c22d8b07059e154c74a8e2f1a2e35e457f8da506e21a8464780491c6e08d420d80550ea23a24123841c801300543ab802b1612017c00f802500560054584805f0eae0e4400e8009161200ac00c8aff0dca005455980051186210446384410eae0e44018800d15fe000c020823f060208b4390865c8063063c1c38d2b001635e42278c8f088a146c69986570d92180c7178455104a23147b088b11d0225b4031814f1d7e369401686591a2e12cc21382cf0c761a8411a8e3708d600c42cb8371057e14d4147804913d6066444640319d0234ac28d8ca505ba1a4c7448ea30cea175423880191c5e151c695851b031e00c46b1821680633cd474086970b8e0b34119848b1d2a1212012cf1315fe0e1c695800b1af2113c0028c8f088a00ac28d8d330cae1b2430180150012230c42088c71c5e11545848441104a2acc18788b11d0223144b680630dca053c75f8da5005a196468b84b3084e0b3c31d86a1046a38dc01285d90166165c3e68371057e14d41478049033212dc51c888c804b345c79a8f611d02146c16e86931d121d24780401f899e0a2409b82f507810076267828905ea13b2004cb09160e22c45818841000a00543ab802b0722017c004851500860a6414488c90f6a008417a82c712b61cba004c005088a00ac28d8d2b1a66195c36486031b4a19641b28aff118a3d844588e81070e35e475f8f351c5e12cc167801f11623a040028365191e1114015851b1a5634cc32b86c90c06369432c8aff0eae005471784b3059e00245838019088e23147b08b030a8e1b941c38d790f5e07fc652870b015e1a8411a8007003a04a402d804102420c0430481bd0c0d007679a88b11d02146c0c7801d1d121a4c21f8d630c51007e68b84270c761a8411a80071d2a01547448693087e358c314401d88d63afc75186750f5a3acc74a8e9c8013001464784450056146c6958d330cae1b243018da50cb22bfc3ab801500c621044588b03160e111c1c88009003a345c213863b003e0e1c6bc80071d0238bc11a836509660b3c00c8f15118a3d84372814f1d7e3cd43b582e91e020c04020818f004a176405982390f9a0aa4178810d0062165c28082650c0a2c5c0718ab1035a1c72018c6491d2a3a82012c2dd0d26057a00ec3e10f5e210457f86e5037e06f40d880210b3206dc090817d0b02125420d86b50d7604bc3a98751066a0fd427d401595fe1b943ab800512da21044638031000a1114015851b1a5634cc32b86c90c0622c47408aff118a210446383771c861b943ab83871af2053c75f8015003a2c244618ab3099e36941b2865908ca0b3c0168d17084e18ec3508013000e148c7448ea30cea11bc2ea8471004a32942ec80b30b2e1f3429a810f0d61007600e8b0880632bdc0c885d901660194000853b11861a0c583803102fa01243ac837104b20652018caff15ee1f342cb85d90dca053c15f82c91562240c47c875101a21544283880707fd0096222851b1a5634cc32b86c90c0619647408d17084e18ec350801315fe0e1c6bc80070a463a2475186750baa3cd42a38f6106ee009434b85c7006900b637281610b42132c2d283f6804b323c72181d4803b22c47408e4306ee001457f8757002a133c1b28465059e1114015851b1a5634cc32b86c90c06369432c88c51ec20e1c6bc8ebf1e6a007479a88b11d02390c1bb800515fe1d5c00a84cf06ca11941678c8f088a00ac28d8d2b1a66195c36486031b4a19642a388c51ec20e1c6bc8ebf03fe329438580af0d42004c00385231d123a8c33a846f0f5a1a5c2ae843f1ac618a200ecd17084e18ec3508013000e148c7448e9500a90056015851b1a561114699865715fe23147b08841118e25b4372875700120054461882504de0a9419a8a3b003a) (ReplayFast.packedGroup 6 0xb3c6bd837b046a38dc0198e890d26358c01b4019811a17b200ac02b0012001c008800515ee23145858b0707221d2c25585a908821c644588b031192176411c801506120c44151855305e6059c1708607098a06b40d4813b04d90046584800715ee176400288410166231c46188c5161625c4004802b029e006441283bd0042004419b843b0c6e184c25d82a90b6604ac3124011800a001c57b88b11d02390c1bb8ca30ece00ac28d8d2b1a66195c36488c3118e17646478009118a2c2c01080430c760de4005844d1b4a19641118465059e006479a884101663d844b88ebf004606dc10784cb1a2e009400d800900462d340158005000e006400e81b715ee0ef441288410bb225c40a78065022a055c383821304ba16f400889e911f604c407a401d83ae00140038af70056230c46385d9001223145858021004606dc00c800d077a209442080b312e2053c0f380110a76184c0b282a90cee16cc0958a85080d006e00e801b03c6050c17986eb00ca004c0c885bd1af623ec74a83691d563a842348e390d26157475b8e890d2e029a00ece811c860ddc65187671a66195c3648af70bb2010c31d8379001611346d28659044611941678f35003e012400e401190822bdc4b8804b077a20942ec814f0e0e084c12e80d313d600441434025830a077c179806501a60112011c005000e2bdc4588e811c860ddc65187670056146c6958d330cae1b2446188c70bb2323c00488c516160084021863b06f2002c2268da50cb2088c23282cf00323cd41de8825108202cc7b08971029e3afc1d2802315ee176442080b3055a25c40a781f704de07f2011c02303c60bcc032819102ae35ec1bd8329002638bc71b85231d123a8c33a846f0baa11c401a85c71ac60772011ce811c860ddc65187671a5634cc32b86c915ee1764021863b06f2002c2268da50cb2088c23282cf1e6a007c00e817d00ca0652010c4cf08ed007e79a8af7077a209442083771c86002c65187671a66195c364844d1d0217644b8814f1b4a010c31d83790cb2088c23282cf003a14ec30984bb0552155c54c85b2803b328c3b386c90c760de432c818f15ee3a044b8819106f6004c71780331c6e011a00ccc8f15ee22c458185d906ee390c65187670a3634ac69986570d923a0446388c3118a3d8458589711d7e2c1c0bd843b09560e442d483d50232358c4138da500861c546b68421026a19642328013059e00540db820f09963cd468b8019108206143a0888901a6097a00cc14303e238e42918e891d4619d423787ad0aba1a5a00acaf7118a2c2c5838391095610ec0bd88b11606176411c897103ee0a0c3888191011e00f400a802301dd001e584802d005600241508005118a2c2c04480070e3205c4220805f0e0200841d385710636090416381670496023c42083df035a06a407480f306ba009a003c02b001200644628b0b052a36947b0830f000a34ac28d8ebf1c860ddc4b688b1108220946478e811e6a11146998657003a35ec0aa870f0cb21194167801f1e2600942ec870b06f6004c01783370922025444785b5000e148c74487491e0100be01580090032231458582951b4a007428d8d2b000a323c2228d330cae00942ec870b06f6230c2d28841118e178425d8613194a22c4740882512da3d8415085471d7e0e9419c818f005e345c51784cb024e186c0be80650b3209bc15281e7139a09dc42a83d6805f390c1bb84450a3634ac69986570e1e119416781550cb2004c2358d7b1e6a0da471c85231d123a8c33a85d508e200d412785c6805b22c4581402781921ed2012c02b000a002400c88c51616007400f88b11d02390c1bb82951b4a323c222851b1a5634cc32b870f08ca0b3c0aa86591af6230c42088c71e6a20944b68f6105423afc021837b0026009419b822f092202541d18027111e16d40198007008d009601580090032231458582951b4a001464784450a3634ac6998657003a055432c88b11d02230c42088c700860dec00987b512a2390c1bb870f08ca0b3c6bd8f35104a25b47b082a1029e3afc1d28339004a063c0328033054a055c7448a3b0652001c2914025801200ac15083a50672063c42080050f6a254400c88c51616007400f88b11d02390c1bb82951b4a323c222851b1a5634cc32b870f08ca0b3c0aa86591af6230c4638f35104a25b47b08547029e3afc179819503ce05f4012802d0c2614ec0508ca50e1609dc1bd8d1700260da4235802e805b3a0472183771b4a111428d8d330cae1c3c23282cf02aa19646bd88c31e6a2094420896d118a3d840a7802d1a2e109c1bd801308d600bc1b48ca5077a0aa429d85b3025612ec01840259d02390c1bb84451a66195c3878465059e055432c8d7b1e6a09bc152815710b228ec194822508d609dc68b842706f6001c2918e890049011e2918e888087109c3858d170083132c2c283f6806711ac012403195320b92017ce811c72148c7448ea30cea1754238803500f6171a016c5a100ad009675186750baa11c433c8034803f2094461884112da0a840a7800d0ac61b5c0f3806504de0a940ab88911476273c4f58271003e17842d286130cee0af41f187790f0a01141998413150a1c0c58b401f90821ed40ce401d8032209442088c712da231458588c300560024150814f0dca2acc00e801f0bb203242f085a50976))) (q (ReplayFast.packedGroup 6 0xe442bf85f305321dac29e8b05058a06dc4b88af90cfe002c461800f0c460a5c26880ff017608b2005cb05100e04cc1db81530c3100260018b0700022c0410082030705000e003800116022c24267800515fe000c2cb8ab300262c140008b09000a2bfc001800707163a046958b011ac6073430183871af2002c6d386590446009c1678597156607ec07c88c512f6133c7218e95061e005428d830519461d9c300865107020074004884100963a2417d8e9d0d1e1aa411d800d1d7e172200ac0011612001457f8003000e0e2c7408da71a562c046b181cd0c0619641128e950b2e2acc0fd80f9108225ec02582fb0a0a0e1c6bc800b0446009c167801d1a2a0c3c46284cf02b619440048e891d3a1aa411d800d1d7e1722009c2630be6003c3458296801b3cd40118019042200541af8f2d00423c1c7804005960207e42954003800e165c1c3800116022c242678b0706ee38bc1c8843b0ed63cd44bd8e431b4e35e475f800d0a360c14211842b19462c14780876700360acc23280031c8600045808b09099e0ddc7178da7070e35e4006830519461d9c00d82b308ca3c045828ebf1e6a3a546b181a10c06196430a86cb116223147408225003a172c0148e890012004c3284003836a098c06488b1036e0a6c1d4854116063a0469580650afe0b3c30080110d92078c00188c50c060cac0128004802700041828ca30ece146c6958600801b2c140008b011612133c58383911192230c57c80070b2e1dac29e897b0cfe004c45880011b4e34542c18d630342180c32c8d79118a3afc006401384c60b1412881b70532003c2f982970c46040407f868505da052c05d8168801b056c3288e4316022c242678e2f0c2a00240068e811d120ddc6d383870b06006c15984650d963cd4016400f92f6175c29d83a8800f001c458400d86ee13d2003c8c51612000458084cf000e2bdc063850304060a6412d83a7088209ac271800f08c211ec062800d01be036c072833b067e047c03a80710ded001e5828031104a00045808af70532031c584826b02820c1457c8a2f099e140c4b6867f108202b400383771e6a329468a81970ca23a043b386c9078616ec009873108b60b3c74a801d05622bfc18783871af2358c2a38da71c5e3afc71b85231d123a7400f802b0baa08ec0118019040e00541af8f2d00423c246958c8f1c5e3a547218435038210fc00b855d03261872018cb051d0200045808b09099e2bdc063850304060a6412d8b07070632941828d15032e19447178e370a463a243b386c9078616ec0098ebf1e6a1cc422d82cf005b3a5400e8e9d003e175411d80291e01001e68a8ca5000d00a674a8f151d3a007c2ea862108fe00b4014402f856a199a016cf15160e3cb47978f251e4e147478c83f300fd00ae7408b030b921cec7548eab06a612141a680ab0ab900060008b04804b1964112400383da000c0124029803208441af8014804f390c1bb8464804b3aa4755818f06a20d240f44023859a11e2010c2cd1e3d007e7518eb8803b3a84236401b8ace113a005c00b089d00667b08366802b3d84161401185e60242007cb590781003617b8038801338bc10540079a561a72002c46b0b963c541b7400196122104002800715ee22c4740802b0012231458580211186231c2ec8019036e083c2658777002238bc6d28ca30ece146c6958d330cae1b2468b869d0c760de432c84b3059e3cd400a830f08821c647b08ebf0036001c57b85d9000a1ed44ad8015002211044588b03118e232446188c516160024006839100020b6c1ec8a090bda01cc03c800f011a130c1a18163063e05ac0e44001805600240038af7118a2c2c0108da519461d9c28d8d2b1a66195c36480051186231c2ec8019036e083c2658d170d3a18ec1bc8659119222c45818317002238bc71b8e81046a358c00a800d0f6a256c64780b30eee12cc1678f350546110438c8f61029e3afc1228001005600240088719048a001c57b88c51616008400285d9003206dc1078e2f1186231c2658ca31a56345c34e88b1062e38dc6d287670a3634cc32b86c90c760de432c8e81046a358c64787b501661ddc25982cf1e6a00542208f6112e2053c75f85531e02019411e819103fa23ec4828d7b1d2a3aac0d9803708d23a8432986930b963adc3318e89029900060c7814302ce11ac0f8808f0d263a2475186750baa11c400e8065000202a417984c50c26059413682a90cee0d641a382bb0b460c7c35283bd08e500767408af712e2328c0c88d7b1d2a198c34b862680373c4c011818f003a006c2338049003d008e65187670a3634ac69986570d92345c34e863b06f219642208af70bb225c40ef82f31e02019411e819111f60dec74a8eab06c1007e57b85d912e21b94559806d0b2e1f34326803b00a217a200ec18f1b4a2bdc2ec89711946064400e8d170d3a006a00ec0810bf90066015800900221c6422083a5031e001c57b88c5161600846d280051162231c4618f610bb225c46518d2b0a363afc6478f3500860074002800715ee00544588b030bb208e40088441005623244628b0b12e2002400683910ac60a0c0fb8061061a0c440c887210c0e0f640d28a0902f20f5c15d84c30bb60064014401d8082345c00d819110fe0824348401b9d02002c3b38d330cae1b242268e2f056618ec1bc86590966) (q (ReplayFast.packedGroup 4 0x2bfc4618ab30b2e133c5828a2f0cfe002c2e985d7001e151425d814103021a2c339865d0be608b41018249056a1e2c07682b880172c14006893f15f219fc5178007001200045808b09000a2bfc4618ab30b2e133c4b8800b04c617cc0db82990d121a2c2a088c7126e0a5c33781cf01460f14403866102d21c341d989d713c20f4a006caf90cfe28bc0038009000600045808b031612001457f88c31566165c22084cf12e2002c13185f3036e0a641d4817d0d1612fc46388c5052e19bc0b580a3078a0f4410281eb03e6032c09f85dd060e1df4249800d07cd004658484cf0402080c3c5839d007d002e57c867f145e00240008b09000a2bfc55980070b2e000c2208b01099e07ec10082030f160e9c13a839d063603ec18e80610022002c57c867f145e2bfc0008b010532099c07880128017002c2f186e700270504017400b95fe165c4b8800a801f2bfc06485450bc61a2c219400b8a822c1457f8ab30b2e12e433084b510360f5c0a48618801300045808009099e2c22004c8b100120004007800b1191003e57f852b16110036217816d00ed002e0038597160600244b88003160e111c0008b0104c60a4c58482e90ed60e4417a857f0be605f400581b50cbe03241f383a9034a12fa005c009000e000458082630526165c5818b071612) (ReplayFast.packedGroup 2 0x15fa2bd457d800116162312000c0011602000c0fc852b1611000e0018009000e0e2c57f40039192002c0038009000600045808b09000a2bfc4618ab30b2e1104267897104e6003c00881b504c617cc06680cb075205f418d84bf060e1df40d283e680172be40038009000600045808b09000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000888a000000040001000000000000010044010000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000888a000000040001000000000000010044010000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000888a000000040001000000000000010044010000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 76, 86, 90, 100, 156, 174, 205, 207, 211, 215, 219, 234] 0x4000888a000000040001000000000000010044010000010040000000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
