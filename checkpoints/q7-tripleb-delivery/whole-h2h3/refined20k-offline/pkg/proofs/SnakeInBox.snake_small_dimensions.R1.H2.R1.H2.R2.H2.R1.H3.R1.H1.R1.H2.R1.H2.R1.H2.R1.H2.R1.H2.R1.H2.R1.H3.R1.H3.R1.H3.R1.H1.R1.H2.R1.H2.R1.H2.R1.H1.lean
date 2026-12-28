import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca19431825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11d80a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10614b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a224446889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xcd593242)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3344684d)) (.fork (leaf 0xee1bc34867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc33837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2e45b837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x640a813024043084)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d239c728c9)) (.fork (leaf 0x11218d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11f88e)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a433849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4d88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x102159) (leaf 0xb5563234)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61dc39853) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde19c17827)) (.fork (leaf 0x1d22e454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd4da2246)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19422825) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c440871)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5b036)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e88c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb155b2b4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd159b244)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a233c6588f)) (.fork (leaf 0xee1bc33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10f19b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43b869) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e29c4b837) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239454869)) (.fork (leaf 0x11218f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x120890)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc60881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb956b236)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc29833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd85a9248)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ca1d434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e638c69873)) (.fork (leaf 0x1722844c889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20238440861)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc05792f0)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021c434831) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1101a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xcf597242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1a433847) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c54869)) (.fork (leaf 0x19e27c4780f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc758730c)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c66891)) (.fork (leaf 0xf21a432849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11b806)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd65a5348)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3446684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1d432855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd214424809) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ce38c63867)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21c434867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd2d9e33a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1111f5)) (.fork (leaf 0x1422744d81d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1a233c668cb)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xcb58f240)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61b43584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c470881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d2394718a5)) (.fork (leaf 0x19623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12581a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca1b434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233448851)) (.fork (leaf 0xf61ac3182b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x101147) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c52865)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xbf57723a)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e32c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x108a0f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xba1540e815)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a228448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xce595242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1a433827) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746689d)) (.fork (leaf 0xee1cc33837) (leaf 0x13583a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc53837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629c51883) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x19e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc6d8623e)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb6565234)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2944682d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xe21b435865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x6604c)) (.fork (leaf 0x1c22844f821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd1d9c336)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1422744d88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de39c678c7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xca58d240)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b435863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e478881)) (.fork (leaf 0x17e27c4781f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xba56d236)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd95ab248)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x5702e)) (.fork (leaf 0x14227c4c821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc157b2f4)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a88d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x116a2b)) (.fork (leaf 0x102a03) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1131a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10aa13) (leaf 0x122894)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba35469895)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10d18f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc8589310)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21e434865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc78881)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61cc31833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852))) (.fork (.fork (leaf 0xe619431823) (leaf 0x124898)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 6 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3746684d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21dc39867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee39c53867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4d82302)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb4561234)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61d439833) (leaf 0x106605262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a25449815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x123896)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e32c6388f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac678cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b23544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda1341680d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x121812)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61bc35863) (leaf 0x12c828))) (.fork (.fork (leaf 0xce12423843) (leaf 0x20238460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea394718c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4778d1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdb5af24a)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1b434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e234466891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca38c62865)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11d88a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x420740c815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xcdd94242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1a433847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc658523e)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21a433829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x110a1f)) (.fork (leaf 0x1be2844f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb5d64234)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61dc39833) (leaf 0x132834))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd55a3246)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5d03a)) (.fork (leaf 0x14227c48821) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3d877) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61d439833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xd1d9c244)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b859) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ee2dc53837) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea35469855)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de3b47586b)) (.fork (leaf 0x11518f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc9d8c240)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f478881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda19426845)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd8daa248)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c6584b)) (.fork (leaf 0xd219422825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2f45a895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa212423809) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da39452865)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc0d7a2f2)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21a433865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be35c4f85f)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac738e3)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c69897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10815f) (leaf 0x122814)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1a433827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2dc53837) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1111d3)) (.fork (leaf 0x1da1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc7d8830e)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a432829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4781f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619431843) (leaf 0x124818)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce38c53867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc4581300)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11a804)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda19416825)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0x1ce19c23827) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da39471865)) (.fork (leaf 0x19626c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c456831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12589a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x105147) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xbfd782ee)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1de33c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021c437851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x13a2540e815)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a22c448889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xced96242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc53897) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11620c05803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d239c64869)) (.fork (leaf 0x19e27c4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc758723e)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21c434865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb6d66234)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc29833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd5da4346)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d432855) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x6b056)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433829) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x140850))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd259d338)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be3446788f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10e1f5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e434859) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcad8e240)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e470881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac71863)) (.fork (leaf 0x13623c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbbd702de)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd9dac248)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 7 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ca1a432825) (leaf 0x12681c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5a034)) (.fork (leaf 0x1822844f891) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11e80c)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023846e8d9)) (.fork (leaf 0x10317b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be35c698c7)) (.fork (leaf 0xee1d439833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba16c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xd0d9a244)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1a433847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x106a0b) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239464869)) (.fork (leaf 0x11018f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x120810)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21a432849) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x20230440841)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762744d81b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10f18d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11f80e)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21e434867) (leaf 0x12a824))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4d62234)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61dc39863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22c454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd45a1246)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be33c6588f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x121892)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc35863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea39471865)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbdd742e6)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023c4768d1)) (.fork (leaf 0x111197) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdbdb024a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108e5128a27068510864b7897104a11046434886304ad103e40589f110a9103654a858f10d220a2202c52509f9100e2948a5b15210f6e47483da8803245c4888aa487ff0e9c1c783f1864e0ca412143db91da095a153c2a704850f6654885250136087a1ebc5250a4e1ce21eac11f07a7048412a43d194922a5a1e7c889111a0942183c307074e2a1a1e6c3c7152e23a447143cb863e0c6c12143c9950e0ec41dfc08f01d10ef6154830886470c94191824287730bf4181825487533cb479e42f185e235c21cec2f11add0e261788d6c870b0bc46b5438385e235a2082c10519110e060828c8686ff0414642437d820a320a1bdc10519010a3e1478c7a86df0a3c63c436d851e31da1b5c28f18e90da61478c7285230a4462e43658522316a1b0c29118b10d7e1488c5686b70a4462a435585862fd21a7c2c317e50cee1618bf0862f0b0c5f7431585322f4a151c2a317850c461518bc085670acc5da42e585662eca14acba505ca0a545cb430f85ca2e4a186ca850b550c2e540859a85072a0c141409f9506027a023ca7f008d0c1e2f3830686130e841c74307950e010c07442f984b6176c44a85d085ef045454442f19aca00046b342ed98be1aec63042cd8e821d0c3a2874704ae22044418aa4857f074c546429d811e022214dc97312ea094214bc1bf0ddd00f654a82d7007a0b7a149c5f9152d0a46628825d18a50a3e6378c7102e305c4546428d98be2b74630410598fa09d463f40f7984a03dc613400b801630dc6128c27051a002c16082c3186e04145f28bf5180e002c61c8c1d18210a365fc8ad517f504166138c2517b62b2c5ee400b85da04141618bf705822fa415f8bd905462f24148828f05260a5c14d828d00163cec79c8b588017002c5b3428d851a2dd214dc29b16fd0a5e14b8b8c85270a4c5ce428f851e2eb2148c29d1775041616182c105320a8c1598c0b181a2fe45fd8bf517ca2f9c5ed8bdd17aa2f0c5da8105052a0a445ca8b9717222e140bf8b82820b2e945cf8ba1020a0b32176cc2118210b961728b8104b22e0a172c29117090b363338a8885872fac1328bec85830a6415f8bd685330b041618299052a0a445d38ba917422e545cb8b91170a05f45c142c385662eda160c2a317890afe15f82b3053a2ee215fc2a3178d0ace5d7800317610a8e5de825b177d0a76147829917550a3e149828f17350a4e14b829317150a5e14d829716f90a6e14d829d1e723cdc5ab429d80162d9214dc28d16e50a66147829517310a3e149828f17110a4e14b829316f50a5e14b82991e6e3cd45aa429980162d8a14bc28d16e10a561478291170d0a3e149828f16f10a4e14982951e6a3ccc5a9429580162d82149c28d16dd0a461478b7705220a4c7988f2f169d0a4e0058b5c85230a345b5428f851e0a447998f3116a10a460058b5e851f2db4146ca8316d1002e53f8b5a8013002458b800a8517002458a800a85130024589800a850f0024588800a84f70024584800a800f0024577800a800b001455a800684eb0014559800684cb0014558800680070014557800680030004556800284bb0004555800284b70004554800284b30004553800284af2a145408aa084ab2a0c53f8a9e84a32a045428a9c848729fc5418a9a8483002c53d80088473002c53a80088467002c53980088463002c5368008844b29a4005422393fe002a10cc9fd0015083e4a8800a841b1fac00342078fd2001a102c7e3000d080e3d8800284031ebc00141ff8f52002a0fcc6e1000d07de36f800683d71b7400341cb8db6001a0e4c6d7000d071e3698006838b1b4400341c38d9e001a0e0c6a5000506de30380068363180c00341af8b9e000a0d6c5cd0005069e2e58002833f171c003419b8b86001a0ccc5c1000d065e2df8006832316ec003418f8b72001a0c2c5b5000d060e2bd8002830315dc001417f8aea000a0bec573000505ee0038571000905e6003856f000905de003856d000905d6003856b000905ce00385690009057e00385670009055600185650001054e00185630001054600185610001053e001855f00010536001855d0001052e001855b000105262ab8008826f154c00441358a660022099c531001104c62648008825b0f5c004412b87aa002208ec3d10011043e14d8004821b0a640024109852e0012072c2950009038e149800481bf0a4400240dd851e001206dc28d0009035e145800481ab0a2400240d384ba0002068c25b0001033e12c8000819b095c00040b584aa0002059c251001102c60c28004815f060c00240ad83020012055c17f000902a60be8004814f05ec00240a582f20012051c175000902360b98004810f0554000408582a60002041c151000102060a7800080ff0534000407d816a001203dc0b3000901e6058800480eb02bc0024073815a0012038c0a9000901be053800480db0294002406b81460012034c0850001019e041800080cb0204000406380fe0002030c07d0001017e03c800080af01d4002404580e60012020c071000900f60378004806301b4002402f80d60012014c0690009009e0338004804b0194002402380c60012010c0290001007e0028023000d00760028021000d006e002801f000d0066002801d000d0056002801b000d004e0028019000d004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x2a5a322ca131531190e0048a6a8c83282c54c463f8ede2a4a31ec70f151d18ee5088a988c37283454c411382262a22088c111151113fe27f8a98885710ac54b45d184b617422cbc6771511156633e8a8888b719e454444558ee22a4a1b0c76715250cee00485588567115422d8aa28087010c54a8596817f0d8405f8c45188e30f461d8c11150e049c6128c2b182a0acc5fc80c517f502fe19d8c250c362a1c6088c1505662fe405f8bfa8c73389c2b18e288c6f1da454946358192031c1214633951a064c0b482be8c472a340b181e103b90fa61f4824288fb015c014847c822f045c544461f938a2cec4de45d38ba62e8a19dc33b185d136e26d8f008c3b136c77f461b867630c22e3c5c7179d075e0eb8bde8c2f2a3c2f086168c33209c54a4617951e1d1438943059bae0c146ec46159a1e1d246884613951e1d0c35a87168c23389c4778e288c1f2a5416b80df05b1182e00282548c13352c1278d488c0f347468f8d0f1a22340c5768cfa8c0b375c4358dd88c071cd4548438d871a2b3c1cb4601953226e450640e7950e03a456680e68bff189c3b345fd8ef21da22fdc16f088917e654a82db85be2ae416d45eb84e60d0a2d4ca91044e087c222806f07f9017602e85a9151117a64ea85a08bcf217421284430fbe2a5a2dac4110b6a095a0edc1db151917961278795151a2a24260805b057d178e0b58a8c8bbf287c50d8aa48bbb177454383a501d1176651382730829175e1c98afb0719175647588e7154910162028a988afb09bc2278418878709cc2898414869f12f40c68492862b1ffc2c48824849f2a4c18a824f15190c563ce8a8885870f041e18a89058317dc33b429987ca126420a429184b215f2147ca950fe6274c416428d951e1c5c596871285072a5c222843d01ba1f7c1414105951e288c07bc6b30e1d03d654886c10e861cda065c89511220942005c28d0baa041414782a318da0a441a7831500160a6416082c3189a30ec6278bf9182203d45fc8c3b1796032c54340f597a62f9c07b8bfb17f230f461d8bdb17ba03d432f8a8881ef2fd45f18bf31812307407b8c32862b0c546018c1118310d3e608834f183a30d40058c4e8bab322c64a428d9952329c2ea8c97051917561518c6906de0e041b2cc8b19250a8e1b285d5067630d4151834f183d1756625833b185e30946138c49187a2b6461d433b8546306460842b3852a2ffa151c295062a301214ac33b0baa175c15182b30ba60a522ebc5c717a117560eb8be08ba7174c5448b9f0b522e822e9cb9f00ba2e822e7cd57000e35622e6cd91000a364a28acd9f0a2a367c1568da08a2b2a543fb8da0878f14545448e61078e398a28ace610a2a398a2e5ced109563b4a2e4cf1d05163c7a1aacf2500123c9a1a7c31518120d540eb82c117c90c561a785c90b8e0c522e4c1d717c5171e5e58bcd01262a1a2e2ca971b061f7c6c2421f843e2a422e1c3dd08bd17065478a230b7f1ae438745bd82ca07840ed45bb951a0794027842683af2f6c04e8bdc83a737446f28de71bae37646e58b011b85028e54681d30146075a2dcc25704ca09522dbca991446284a2dac7c3105916c64938921154916b63a287430821081642f8859040a169412b459b90da166a2d5c9eb139e270a2d0c9c5167a26fa2cec715151d166e43982568b3316142c845958fe6274c4e1459390d62a522c8c80510160e3a2c6c31906260952281c5031531162e54c8a4912ce282a2c3c95f12c209422c2c7f3074e2a522bdca9505be00f420e8415021a15ea2bfc3d5007603aa2bdc0ab04a915e6401880904a115de05e8a8880bb017454643fd889e114412a43fb87fa0fec12145758a260f94284457393b6277c13982d68ae31de454744ab8956277454a456f82ba12122b6c45102ba106a2b5c44715c211022b4c11b04ae00141ea45678dfa1be45524565949a1164548402d805a2a1a2b1c8fd11ee095a2b0c7fb12e626fa2afc4111051157646e8a968ab725ac4b482508aaf331466c45558bda1ce208cc119151113e61ef84f88aa7238c59188e08a872a340ee8ae1084d14f677282871dcd14ee1f285068a732a2429bc247023514d608d8a88822b2a24564811485270e44581838c813b02741498a888a6737ec70645319cde09ec738451f9e0e147a279c4f3152914be58285048a531cf4548452787ca13fa264c4c91e21147e2648f0e8a2b252c54b44f98a26141a279c8411072209a0e4c6eb03921ba226cca4909b113b61a38af50691138e54684bd084d138675984531d69136e77d851b1df913663ee88d889af2a544128b391045134647c8aa489933c2c1448f0c89771fe445287b90f6d085645084ba814305c410a8448802f005c05044c7835e0942262ca971272238225dc89f04a107760ee8a8c896f21944338aa4895f1f5442a448588322bd420d447f952e23845a288da88fb05bc25c81de88f7215c59c885488e71dbc549446d8fe6270204ec09d152217ec54b44678a022a6204fca91152e17ec04f446584ae10443e7885c88bf105420e80ab089e095222cca8d02de12e415f42a7855e0a9a224ca91149a1cd221dc25d0d5e1a9a21bc16f087910d654c8433944a2832114ca9102c608a2218c6f30df20f6a217c25d0d5e1a9a216ca970fb22362215c8e1166e237a213c1d71519109642c8b3510b9) (ReplayFast.packedGroup 6 0x19e23c3c7bf0cd91e163bc87728b6b16d454a47838bda1d142948b2f0ce51e0628d85130c751dfe018804101dd1dee4d089a304ad199e12786668eef146c30d477193aa27221f4c2a901861d421f3c3e707d11dbe04884ec8edb099c32d476b8066030c0c5802a89f313e454c43c98efe2a1c06083c88ed307f40fd82428ecf09ac32d4761849e0d823aec7930eea199a11fc23f0ccd05a60b486548eb70fdc1fa82428eb307840f282548eaf2a5413984a905ad1d564ed85a08ea7144c28445eb8a360f2c1d085ea8ea300d40ca802a8e9f18842e8474d85760af4121474b92c62594128473d92c61cee3ea866c87670ecc48f8a9484ef09dc3e58a948e732a4c3bc863e81e32a1c0788ac501d51cde04880ec8b8f3adc2e347359d223a8a1c2ce831cae0e12395ce2d1c811b2e7008e1c8d93380470b46c79bba37ca188c3111b8d1b166d98dc68b9f36cc6e645c58b9e1712358cd151a511a9e68a8d2e8b97172c67f46a599d233fa351cce91a0917262e48cd886b70d6c65b46a1993a32da34fc35b1961182664e8cb08b9b17343658e2e8b9b14543638e188a2b14543628e028a2b0e0c3588df487070dac3048dde86d70c442e68dc886231454188836b070635ea28ac5151b690c4634e83110d4e350234ec69b0d4a34aa34dc5fd0d46345a2fec5cb0d4234022e5c5cb0d3e33aa2e5c5c90d3a336a2e4c37b0d36331a1bdc35b06f632ca14ec25b001e0c8c14e435b86d20d6c64f45b9952617f22bfc019002a2a1c05e857e8b670c644388879062616e2050c09d049e02822d7c7890516249c4f38a3114c915364a685b28a7b298c36442e594c616ba024c54d00910a5614a8c2b05ca172c6214369852a0da42e48c2c89b714f426d46d38a7a1b4a367c6cf0da51c967588ec08e333ac475f47179d5e3afa38ace8b1d3d1c4e7458e9c8e2339341ce470f9c4a38ea386ce231c751c2e7128e388e13388c71c47079bf6383a381cdd31bd11bee6ea8de88de737546f546e786fe36fa178cd3505e11b8669b82f08dbf343469046dd9a16348236dcd0d1a451b666708cf48017002c66946d78016334214ac6d7052a300236bcbfd182d0d5678a835487033c4c1aa436f9e2a3c621b2cf131e3102fe05f8cba861f02fc65c400b817e002c65e42a3861e328205fc6d706ca0e041b780bf054631aa36bc30f19491b561878ca286ab3c5c1aa44c99e12132226dcef909b51b4e77b84da8c3b3bd430e46d19de6187229ececf0a791b3e766853c8ba73b2c2e946cd9d92174a2e3cec70b8d14c676285c6873b397c1ce43899cba0e221e3ce5b0a620f1c73445318a6239da365ce150d8f37fc362cdf10d63376c304cdc50b9b14546d8437f9b020dfa1becd7f06f90db66be836c8b8b35e41b54515870614542e68d770b8a361a2e6c5cd1b29145628a8da285e3351c178435f9a8a0d7a18bcd43062d173e69f831087071a9c1c185cf1a7a18246a645cf8b9e356a353cd270d4b344c351ccfd0d43339c34fccd70d3b330c34dccaf06f70d6c64d436998820b921adc5cb0d360dec1b48c63187e0d6a34dcc8b1919172e61485c997fa304a0ebcb9103ad0ea65c781d686ab0ea41aa85c91e450d561aa8f2a87530ea42e585c91e41172e1aa8f288a7b14f477185cb1db114f629e8eec8ba7174c77085cb1dad174e29e8eea8b8f171c76f85cb1da9171e29e8ee8873b0e741e38e6c873b14c473d438987120f1c73543898a6239e21c2c385078e399a1c2c5311ce90dfe1bf83850b8a363a1c2c5cd1b390dfe28a8daa86fb0df41bf85c51b190dfe2e68d9a86fb14546d4436d86da0df42e28d8a86fb17346cc436d8a2a369a1b5c36b06da17146c4436d8b9a365a1b5c5151b490bc6178836b0c1235521b5c5cf1ac50d7e1ce835f0c12354a1afc5cf1ac10c5e1c483170c12354218bc5cf1abd0c461c283110c12353a188c5cf1ab90c3e187837f017e319c1b6430f99163242172c2e506fa0dac1af8c6485cb322c64741d7862e075c2e3831105ca0c3c2e9469980862a1a34bc947152d15a62fb8a89013a17c42b4469193b611b2347ca23144e09cc20e415784ba0f8c0ac81568113096c05c809b01111a2e2ff8a928bb3288c2ec453b9532144c29d456f88a215ba12fc00104d20f8412f46899272251c4a28577072900260048a6a8977000425d468794922934527843715211a162a489c08d07093c3d042f98c520be208dca890082009c08d4505951e1c5c5908714830f09d4228816503c205740c34501953214145838500822b045408c40b784ca02da27ec4fd1531141e2838a988cff1cec548467d8e6e2a4233dc713151d19e63888a8e8cef1c5c54746738e722a42336c0010f6d0a261448a5e8cd300143f6455185161542076c0ed150d199e3b68a928ccb1da4549460d84ca1832331c8e1152d197e46d8a968cbb238c54b465b8002097a13dc27b12a519664168a948caf20ac54a465584ba055a329c25b011103c60788a8681d303a454340eb81d62a1a077c0ef150d0b5e16b8a948057096401541d983b22a3216ac2d51529132e14384ca83ab07545464077800601da328c171150a1b12129c25d0d4d08861108a90800f001c1294227844e2a4216fc2df15290b7616e8a9485b30b6454a464f904a2a52326c28b14c9192e4148a948c93237c54b464791b2))) (q (q (ReplayFast.packedGroup 6 0x343c3af8d1093db02e405d824293d338d475d8e491d560e244f3c4b51d31278e3be89e30c992786578834682db05b444249df897210f24eec4b90889271e315862904a126de13889a68227044456681129363027432349af952618ac4d0415b951e056c4d6c7790c7926ae04980ee9353293450b49a786962b141a249a584e60ec41a549a193422a4a4d1c7950c05014602881148127024c54349a18ef219924ccca25142d260e4c18a8c84ef1ef413b829915290b6e071810905b5263e54a82730af526363ec866c9317288c50b47db8fb21f6a3fcca8d03b22afc0ed47878ff21e1a3edc7db087926261d889628eff276c4e443b3876624541a1462d8c5a1dfa4c1c04f1303091c15f497d8c4e2a223e6c9571492285a25dc7cd097525de0ae8451083d25c6133824292df0bdc0368110898f15241de42038306080c263496d9b8637846f186051b5e1b124b2c2730845258e54a827309320b5a4acca9504da0b7a4a9c123024a2a8a4a8c6b913aa1ba2293ca990a26149a470cea10e2e1b3c2648eab1d761b34368851f11c10da614a836911ba30924a7c3cb10212146546816503c20762422c27504ad1fa613c87f50cd90ea61d488508fcf0ea43f34711908a1c421c2c7e9108a0e122e3c3a90b8d14c61d48530878f21141e346d585da1b522e2c84d0b890db6426836c86fb21341be46e7909a1b9a187c2ed061d0a8e17682a286b7075c176835a817f0bb405f451583ae213417685151c2d0dae176884d03ae0daa188c1d705da213418845cb85da075c2e545fd85da075c2fe438383ae0bb442683831be51a7e0eb82ed0d3d1a7617681d70d391a6e0eb82ed0d3634a22e4c2ed03ae17221bdc2ed03ae0dea1b4c2ed03ae0da214ac2ed03ae0a5236cc00b0db11b3e1d486ce89b70ea426d46d387521b4a2e9c3a90ba51b361d486cc8e2b1fa438a47138fd21c4a1c4c84507110e764228e4f073925363f48e86896b1fa4744424b8a5612d41e2824b0a8e0cea4a5c16d0ca9252612a83fd04e2105a4a3c16f044d25063038ce319d91d8e4e589d115491d7e3b1875f04ad24fe2488ec2926f03bc55b80ec926712e40b582be925f2a2405e8116925b038c12a492b83aa2b9c0ee49299bae16cc6ec4925854a0aac121492395322934320491f952e293448ec5f10ab924661d284ec9227075c1768cad0b91240e49c890e91ff05bc0ed48b187523ab445887250da61b3447cc4c90da2147c47047f58fde1fd412848f193a6271a46fc779151d1b5e34b89390525002e17686d711e232ac47188df001523c6187800a91c707a464b47e99cfa0fe473f42ed85da2a3a1d4c7e91519075e0eb8699075121164228a8691c33c6c1aa48df854602fa261c4c3097227021d7c3af076a2a8a46ecc3d024e30ea46dc3a50731069e0d3817f04a12366128855b0d8610ba3d6c7ad1521235e4ae8a1691ab293452d850691a309443578196806700cc01547b59532293431d45ed952217b43da404d805a013401548cd8972124a3c6ca8f0e861e32465ca8f0e861adc2ce48c784d60a0432d48c5821e0d7412a48bb8bb618f245bc0850e991f1654a841104ae1f1432c46579522292c3bb44958cae196204bc5250a11022e04b808a840f12545514009948e00220d8c647040e19740d882569163138475d48af9d4e3ae2455ccbf03e63302454ccad0c11229e54787450bc22252452c5190aa122565478679165619ea2aaca91082216b42aa429598220a5237bccbf0dee3302017c0ed005e03a20f4ccbf03d23302448c52d0a4a18ea442c44115ee11123d3c58f0f4e1eea441c6b50dee1bb2440ca03137d21fe6728cec90ef25cc43648758ce6071c301400993e60022439c9db137d21b63de866c90c7130c546422f8442111422683fd089608bc5514861856e0ac412140b7813202da42cc8591666216a42bc04f03a9214675084e10e2e3aac75d87e6909b35cc13c8d74902f205c54b484b87fa110a422ce51076e394a3f1c44d0fc5210632e81b10c8d20fe3e489908d531aa412948258e82209232bcb1b0cad1dde54887430eed0a3e54a87c9051d050e04980e8827b30f461d813d0286095241ac25304a1072e0e5859c905b161c2ca482b89622a8a414c25707b6209e3e788e4904b1d1c55248239c3e38d2045c08b0ca5208671a8e48839f073c221481980b21daa103ca970f9e1974103885e902f204c1ed8648902b104412b87cf10bd204e54b8b230be21eaa408c3a5071d065e37481970dd9202e7558eba871b0f041c647ed8fba27c442f47eb86ae09523f4cedb09863b723f3c6cf0d9a132436883650a3e0e023f2c2b304a91f8e2258aa28fc31f543df895f0cd91f5e3a282568f970e4c57e838e8f8733b468147bb952a163c4ed87b98c322cc432547b78be2149454847b58e8a19ca3d9ca950822095c3e2828e8f63178446247af889612c422247ad8e8a17c433947ab952e0f6c12b87cf0cb91ea62c786190f4f067c375434f89360d3a3d1c131154506de31e81b70b391e0e3c18a908187030406182428f4301e403980ee8f3f2a5424f803f05ad1e7606080c30eb51e6e0fe81fb0e991dde360867e844727cc32142198432088c4e041478a261dda0a2c147028a2a8a3ccc3e307c2090a1fcc97707f22a623c9c2d915e60b723c7c25708221f4442f478d8d6e) (ReplayFast.packedGroup 6 0x1f443c78b1d10b52d96208885896c725142d3885496b30a345ac4b6180ba2162025c04b00552d7e54c850715d613fa5aec38f15a72b4c1cb47d78e861f5a5adc1590ca92d6633d85050a362ac201bc03701911e7e35d863c87072a541d3879e86d7335459b8afb06d61b1c59d838291f32ce436988f896af346c67286a496ab27544df4b5394462a3a5a8c863097226f22e4ccd515f61a7c2ab88e30b911a9e3538316969f274c4ae89be968702c412a4b418f2a1e1259fca9509520b5259dca051b852ce67818a5b1e092cde6f683211bdd181e6848606966b2a644b3864483f3144c54c851b028e2d3431d41cb83f2072a598c749046e2a420b4c15902d125065488cfb1a0e2502597ca990a260c7427f4aef95322bbc27e4ad79c622b5a596c3a71621201e4f38eaa900320044038250806b0ec401a4b2587622c9214cc27305312cae36286b18d621712593c2730a26107216fc27305bd2c9601d82e0963f09cc2094b199a1e08d46884b17950e02441d882ac962b0e5457f839296270f0405e839096230f0405e8394961b2bec5448c2711ba0dea584ca970aba2d0c32f4b0584a217943364b038af22162580c8a311360e841ca436986d22bee5fc80c517f52bde4a68dce8a4f144c1f2852715d6141a57ac3a5017a0e4a578c7fb0ffe0942577cb0d0a052bb60c9819507e12b8612a827108bd2b7e5438121158916366eb858d1bb12b7618b8d191a592b666eb88451bb102b6056825495af287474a4ad587be0f0a568c159082901d61a1807506950c5e54d83168b8b2a6c2e2435f95360d7a370ca9b0dc10bc654d82f086d72a6c1b5431195360c421c1ca9b07052b3e28983df08392b36121815915971e641fe848495930f9c24c84928b231fcc54a831d07421642064c0c900aa00aa288c50d0a22079a563c5110aa12b16543803901e1224e44d89a880c7018c034821e88672a64449843295872a64560c89b0c812af64b08a5090ff3474303861510fd2aee4b085e888c72a5420885b50b1e1ee2230c46108c609524bdc4ab12f60fe420a4ab9952e295c2fa8a80956b32fc37f8cc091d32a5c3e788e90aa521e66eb88791bb107de0cb81f70dd92ace3778b1b0dd92ac620a86bb8d762a3a557c00504ad2ab62ea827a94f72a5c1ed8a7b0be210aa055c0ab08392aae43189f1086d2aa604c8a2c954f1b0c1294aa1898210da54fca991146190254ec51b0a261912520ca9114821d1c33e4a9b9a761e2c69c40bf817e32b465a4835951e288c31e474b8e9620d2349c5490d1b0c74408410f8d1a1a4c12b40db81aa036c1a440e5821e03941a443bf950e090c06183be8cb709f432d4a8b8ef2254221bc525086d2a16310862504a1079e0f381e315452a0e5528747145619ea540ca970c8e2cfc32f4a7f951e289444a4a53952a0e84139803c804b009402081d48c87294c32148f39c6238cc3088e130d91134647984d08fbf1f7c54b4a7d8fba2a5a451c8a3152d29ee54b83db04ae1f4c32e4a799d72174a53bc79506c11b7e51482888db71b7c36d8d0f1a22341c67d8aed19f11c565478a23036d1c4e3108625053512d60628664845f08bc548439d873a12d21b6c39d0e250c5e18b836c861f0c3c66640bf817e333a25ac4b50e290f1e25a8e9a86ff0f1c7168e4686fb0df4426837f1b8129d61be8dbc929b0df46dd43c7878e25321c4ce4b07110a5e34c829694b72a5c52d852d15211e2e3c58a8e93db1de433240b7803a02da463ca87024227b407745eb944a17aa158c2b10636231a51dc88b1475269628d89a484ef1f0413b4933832624ca43bc7fb10ed1f863fd87e08ebb126425585a08ea31d74549473d913e1cf23a7c5db0e9d17ee1578750862b0c5454a429d8a4a17ea006c00d053923660aa88d88067015401942db85b62a52422c8710b1a21e4422492b92562a32004c94300111ee63dc8a9494e71abc12947938f262a52350c6d50d411cde39b8a86822f2a2404c811694e3203c406825094df12942508aa294db289431d4a6b949a18ea1f9c3f3048529a632d824294cf0fec32d4a658d5e18f22a9c553152d298e3e48a9494c339241c44435953225d421a4a5f87f2259c27f444b8946112c20e47b58f6a2a6252eca0d0f711ed64458a250f69296654b888b149a1922522c88b148929463598252949f28c43264a45853628ea51fc417083a1aec25586e8947728944d44a3991b209421f5c3eb07da090a51bc5db0ba128d61e0839891b305440a688d8818b031454341199512045c55f81188e231c4438940338176062c0194a2d9512045c5608534944f25544f88770943b253472283c6943332fc0fa8cc0942b1e543b941f783ee095a509ce2706ba38a2508c7951511283e516864c9043387c4108388941b07242084a0b8c0a2a52502cdd716023762395c72b070927fe37b892889672a8c25981e7084d27f631586290ab527ee4b589bc881f1f742074937824e2a1a3fbc45102ce2212156c937150d050615687f7152904ee3f1813b02820ff2084c10904a927e65488cf90c2a27de6818d1886d32a1c60883688b7b16f454641cd807207940e640b787aa02da44ec43d01ba11122f2c899113a09422e8c89d0bea174224bc5e30bc900d601a82d68567048c09282b307a9081e24b82068c0f347c3038cf91a0527d613382e08ebf)) (q (ReplayFast.packedGroup 6 0x2cce3248b330ab92f563138bd49863146c5128b5e985f17ec1ff478f88221e3c2d28424871338c41c44a35817a28d2616ca751b9d30ae7198388964707f40444ac7847a2b1a3d8c8ed0f6114a65918528985318a42c34b2b8c6a28d23c6c7d70a09039e465878d0f16024c0734383952a0aa41c1438183d60f6a1b2c3650701155e2ab86a51655308e4fc8316984330f40878c3a983f2ccc48e44ff961e13fa60ec76b07fd306e4af873a833b06742a14c19852a182260bcdcf182b37945b54c139c221b22607c31d07422d72606c3f10809302674b8ea71d7a1b3426d836518120e0235fc0bd0d7e0e3a605ca89021e1f5c2d2845a828b30f40a28c3a96db258435686bd04a521e65cf8b6d10f21b143af86b0972f2a3c6718615172d302628f853109c23ae2603cdad17f530164a982ac98071f5443b4c01822a013c1fe4a69806629a25ffc859030a1ee25fec9c7120516c62d8827a97f7173c3028b9e97f309d41ea4bf7952200dc1218a5583fa0f62111ca5504452f0e08f812302422f0a5b3c23b0fc50f66548824707b1235e52688d691e30f1c75584e11d761c9447846e187e2175a355c96b0d550df6370837c85e30bc41be46e78dc21b9a264c2f10dcd0dbe264836e86cb13241b2470796ce1c1a5d0cb671c152dae5b38e08861f0c3c5b540bf817e2daa1afcd3306bd2da66658b68947f154451f4a7794ee2a4a5c7ca77152517fe2ff8a9294a31fcc5d0495b93e22e3a39dc8890e7500d601a8a94816f006c05b47e982a605543f4493387ba063424d88cc82d30fb40b443ab8a7e0eaa1f0c95b14a10a5e35d829685630f84158489792662a3243bc89710ed1f1e01c812103ca013c03b45c59b7211ae3e385c488d311a423583d497a7156c5e94bf5863a2bd2481c91512052e365448953171a2a8a028ca89024201425f9c31d074a1f2a508c0bd142211524d1ca910bee268a5f8ce111c3d2fbe1ea82f697db1e2c3324beb813604425f4cbdd006f0aac01b40f781ee2a3a5f3c1fb03fa24925f2c18b0312090a34dc69b0b892cb614f83a7165a2c1c5894037831600da237c46f1d652f8e40289bc97c3349418b4bdd86522f725efc21f00de089a5eec3f107d605a2353cd190d4d2f6e18e8bc097b3384470d466987b61dec334825686130c741844bd792721fb25b1c7dd16c52f5649e8a3097a72bc43de825097a30fac5af47d38aae1a8a3e3cce30d3519a63e987c70cd12f3e31f8b290cc92db66f18b6c979b093c31f4bcb95320a6c5be4b6f93ce2dba5e4c09305592f1e1fc83df16f92f0e0928bc2978b1aec2ce4bc387be0e1422f4bc187420e525d6c57d04a92b6e3848e1f1759154620e8adb082d143e3ef8afa8757129c28783ab047a15425dfc03f09520e9c49282e094ef2a1453b4bbd8242079403b461f8ab6187a541ca83151d2eee6878d1116e308d45b84169831205a25dcc2470221018603080e8976f29844f388b0940b20145d145ff8f2a17fa186c05d061921366eb8dd910f221324b6cb6d140a25b25dacdcb173d2ece5d880bd14212ec60628360975f03141b0413f827e04ea5d6ce350e2229844f388e0975734c41af44619d66118475a4ba9952a00fc16b4ba780ae04225d2ccc916d12e8e4e08b4713792e860a082d6973f37845b6446f88de3ad2238c70f1c6a1c445308470973b155c6774b9b92f6270230ec5570d49147e30e851e96572cac3634b998d8a2b643634b978d4a1ac25abccef19f227e46818b569443288450b43179a5a0c5a478c6cd11f1202e4aa88f08d3b1a742e244718e2e279c40587e688df11bc23882548b2b25544f88594972b12e45464b9392ba1dc2528c6c314a117ee02a80bb0bf52e4654282510b4e0a425c7c9670efd2e3612282f68d7f00cc1f846ab8d561afc129416983f605a25c5c2e50b3d2e260408414970f1de45474a31922a1ff44874a2b946228ac552474f84a217ce2f9874e970b1acc578499992ce29244cc4b838d8a1b1a3dec7bd13192e0637481a70c791e260c0855a8c9b1e2432642d7952a0e9c16b4b7f8f8e2642089c11315112df654c8a250c352dee3fe89c896c715e45b1452795320c7429345bf951e28cc2df4b799a1e2cc46884b778d761ba23bfc7f30efd1e7e20e84190a361e7a5baccbf03e2330248eca9711da24725b9ca8f14661ae431e47c18e121c4207bca3301ed1cee3e0873a94f31c5c4f38a7896e32cc412a4b3993a61fcc4e44a799d563a5475d8ea714f223e259bc26504ad1f464dd861a80971f4412b402d805a012a188c3110d8d2bee42d8b1d10bd17362e68a969537381c70d484d90e2095a2e6c7dd0b99142e54c850b0a3a141a368c7450e86209443782568b9b2a5c4a285f714ae2a021d4c6d10a3d0e16285850f15450bb659c83c70751075e59b8afb19aa2a6c1c2884d03ae0bb42e68e4091c32ce447048b1967222c2489ccd515f6244a5b7cb3907511f9e59c87e68d8f2cdc3634707966e1c1a299cb370a650d6e57d835a8a2b2cdc57d8cd515361452188cafb19aa0c422e5cafb19aa172a2fecafb19aa17f234fcafb0d3d1a7657d8cd50d391a6e57d8cd50d350dee57d837a852b2bec14a455799aa155a36cccd50db1002e66a800b19c233da264cb390991147e59c851e96db2cdc6fb4b6b99aa337a5b4ccd519b92d9e59b8df88fa3) (ReplayFast.packedGroup 6 0x2aa264ac237131d324e049834299232d2c5474c8f951a1d6412a81650ff132360b782470455322e02e885499132a1c0f0875907aa321e04882ac96971de42e04b31811e0ab22bdc0750af51f36511889b0f99072e0db81cb04ad03360668a9893c32cc405b44a7876a129a43dcb4b137d119e54a87f108c50b36233887b05990d164f0834491531b545468cad196a22a2642cced1282342443f4c83927220143ee8854990307bc5464c7f8f16199263ec697127a0e4a1a6c27306992e462bc8b90815f05943fc80af088531ee75d8c778d9a23e251ac3a5146931ce54681db113a1d6239dc7f50e751a6e67d869a97732a2404d8bb898df0f141dd81e698db090c3a680c898a72a2461388dd0d3d22ae6d68c36875b0eb4543467187de277a067ccbf19822a3445580ce814f02743388110814b02c40528220811b023405387f892c72a541d0896297a707cc375498993122a52253c4a71149283e18e8a9e93bb177c636412f95120ff43f1804f048a04bc17b49179d423a5c7538ebd18dd23c675088f090fb245c50745599d423a5c7538ebd0da60d941d488af0ba502ee15a80ba88cf209443e82cc819b149423340bb81762a6454780cd07f22df44458a96819b02ec54c8a8f019a314c2ac40cd951e1de406686648a5b0ff41cfc27f088d033654380c5151e03341cf80c5151e1de405d8a99097a2f4c548816f152e222c06a852d0d0e315c44e89dd0fbe0a0463980bb15322a3c54b888b0e262df2639ca8900b6091c1ea8aa9022a14e41fe8beb0d2e027404d800308fe1bf41ed89db01b10e7e54a84990bf20bf462a8a8901762a3c3bc83c1073e2f3406a83d514b6315a5e9c0bb15322a3c512839f07e62a5a481c29b0efd18ce3f88902873f02ec6298a98871b15241c6432b879e2f4a05dc0bb150d0c9e3ef8436815702ac20a40df8f162f3205dc0bb063a152454480bd0782236a06cc883084d02ee05d8627151e16e205dca87097a0f942a480bb09261264255834f152e31dc544805b071a2c4c1e080bd06560ca419383ad073e2a3c3bc8bcd023e048c09080d90056090c06f87dd0c66247454a863f049e109c4418c728c6718cc54840df87ca0ff40b584450a46037a5e6ca8900b62f3417b4c77951e1de46274c738fe6118a05dc54901761de454740bb8176313c5444c65849e3192201c403152d02ee576838d150d00ae05d802a9683189c5a04c69874e0fc451a4bfd849a0cea17dc27f05fa0bea5f5c18d0eb2077a5a6c0c3071d176e2ed85be96531de435c86ec8f531ea454a4ac98f221752319c2470c6523ae44181d48acf23ac2b3491d952e295c48e4a6d951e1ad437681eb0a0929ae35a878c8d3309941fe40cd856a03322acca99144a2d3222dc5591652116a1f9ca6b15310fa60b789dc819b033454340cf83de0952066c69915322a5c44580cd1492035454740cd94da31cc5f583e91512091c02d83c10226026c06784bd019a2b22067c0cf07e52fae62a8a8e94db2ff42438a6c8acf239c1ed858f0acd29b6543869915322a5c4458a6d149203545474a6d98ee2ff40668c7281ab29b454c40cd819a05bc544824700b612f42a08547017a0f0408a80d518d204945f58c56819b05bc544824700b612f42a08547017a0f0408a80d50246049462b80cd17d531e62ea864898ef313c3bc8a8e97d714845f58b8d03da077a5feca87152e31dc34c8a950ffa2a644458c7912e625d45fe4c7988662a3a63bcc7715120cc41c64c77989e1de45474c7582de110a639ca8f0d322a5c3da8a9082572f3408840cd816a033417d8443072a04ac3f14699856a1a62634c279016a09a454a891518d11a661f285490d3131c61238458946f18a451b4c6f91f231ae45785d287031414376819707011a6654384bd18d62bcc2498aed097a31ac579849304d22a3c0c987790d32313c54448af9d4213844574c6d85122a92635ca9718d62a54543888717aa0cc454483c1017a236a635ca8718da31ac5444c6d87822fd2635ca8f0ef2313a3a7c3cf0e9d1bf60ca86fc98d32a5417d87f110d61252633c0a5015e1fe224ac495152931960b882be98c71de431f46f58dea1752630ca91048e3162454c8a918bf238c5d24c5d8f2218fa62dc16513b92cae0b281ef12551a661d38b2a8acf159c37540478d32011a1c6c2b50719243e538890e944f20145134c59952214940b7821e928f2a44292894697df1de433249f793ee0c5a454c6a111522da2143c2870ba90b063ca82c0840f2a240518bee81ab2a2406a8bee81bf147410340d581aa037c17d4aa99512047c5544c5782ca11444424beb951206540c982430c6a2faa564c26915921bf60c9824287d301641f445b192ba26a20cdc6fd0ace066c0cf85d50b6131563bc8c4e98a7222c54b4b4d8c762d3430d4c519512047c08b4c4f8cca2ca431f4c4d874e24943444c4b9a320d7a624c18704a92b4e1fc89bc85a3311c16482d115a5311e16482d1071d305e4a68c1697172e2c18646ad8d7a1ab43a54c45807e0e9c0754c439532292c59a4b0d950e30445864c419bca1c1a61fc6b10c2a2a3a5cdca8f0b962e6a61cc6051b5d2e6e30a86b094c72e6c4de464f94c6193a61bcdc30c0a2e0a4bdc08112f530d61d38b5c98670e7c1dd839293f333b44fc4b9799f22e5c548436f812618f21aac36f06a9)))) (q (q (ReplayFast.packedGroup 6 0x38f46fe8b4516020f046e1813102e205bc33e8cf91a0e21fc5d5894d1b9e1bcc2998709150e304446e85c916ae0c5c6db81d31b962dac70f8e3514c20e74547874312522e7c7028e1b1c6228741e38eab0e4a245c39586c90d8e2e5c362413195261e5454483bb1d86123c25c848708ee15042a383a103b6009c15f89df088604c402a80fb02662a8c05981f1021f2a1c076873701d6024c46f808f052e170456540e3952618fc2b8404d91363b0c0168a9505520e8408288d30fbe228c1278a8d009a2d741268245157e091c2a084870902123c3ee8449175e05c458089df088607641dd81330f4501365448a93189e237a016c04d005903261338342809b2a4c5d98a86805b2a4c016889b0372222c4518b45020a1e2c76187df150e33344968ab7189e18fc544824f151a1f7402684b9011e02442dd8c8f01922a1c496824f1d862a3425c85bb01262a3c4ae85b7106a038c1f7810f151a2a1c1f784eb09ba1a4c0578671068e22da087c6bb021d032666982bd0191043e2f18654805b3b0c44d81b9020a234c46788a1168a227c016895d1526043c44d81b9005a228c549804d01262a3c5a5410f951229dc0a6825d0d5a2a1c1d280e3055a2a243e78b39021e211c22d40e3811e2d4c3a686930c8901367618a87074a2c5415680ff036900b65438ec30372126c08288d3119e1f7c44d888b11422d1445183a5125a2c540168ec30fbe120c244848d0fba1f3c0268ec30912123424182bd05762a3c1e28ec3093615bc25383a515261de4239824f0b76083c1d282b307fa1cda026ca8f1512129c1d2828b15261e5418a8139029210f40b8813b0e7d00b61c78693090e12043b3804d1d86126c54787df0ece0e940718a93027e056420584070d7a090c0168c55151104fe0e68a8c81c7038c1fe807b01220e9415640e389da02441fe404d890a0564071802f011e090c0268a8c81c73b0c24d848502ba05641d2813f04b20e94761849b01c6107428d833918860394223828b02e2086c5448603049e06d212cc255012201ec156413f89da023c048824304aa09644db829b153904ee3a18c0a827304ec09f813907f90c56562873707f90a2e221844702e2086c4d18a92841f3b0c24d848502b206fc1df41b9820a232446988cf113622845a288a3113e2a1c1d28ec315262ecc4968b1503722a4c10789750d5205344ed8ec307821fcc3e7890307ba218c4238833151a2a3c53986af0ef223440b886ed04ae1fe42f3826503e60ff2107ca8918aa2a3a0dcc25114ee2a2454383a51d862a4c5d98b15078233344968af10b1206e41ee83c50776276c54684b9151e26843bc81810dd21bac23986bb0f2e1e442428453098e16244ed8ec30516150428c83bd082a09e418a864b041e219c2af44c7999e07c43fc817102de19f42d68705160626e42638ad50c89157e2d689dc8307060c37444c793922a74419864b04f2105446f8b7683732a2c54741838d76333a082c105150d05fe54483c100b625ba082cec3151a12e454988a1113e226c4458b4511460e945d98b150d2e3334496893f0cca313c31f8a89049e0f0466581b90126023c048817f1136228c1d28b1507821a5c54684b9168a16ec6478105151e09640c1818110ba334c14685b70b5a131c54a4105842a0974082874d0066334a0bfccb119a209442bc83dd153a09640c0817f10aa26cc37486bb082a2b2c1358cd5004d06e65498bb31d860e9458a8697127e19946278a890782332c31f824f036a2ecc4968ec3074a2c5454684b90abe1aec54e834304e209cc08d8a9501de276c0dc455f976633344968ec3074a2c5454783c10d2e2ecc1d28a8d1d8615a402780fb01de010c4a883dd153a1054242827904e60ff454a826513b61fcc0e4855e8ad3093c7618a8d0972028c2a18c6514e609442bc818102fe21544d986eb0392246437f85630ad2197a66ac16b0485334e56683dd0576098a665cec3137226ec665829a8373010c37441b595262ecc76183a5162a24b415680fb0a8606e40da80e899a32a3c357842f0e3619da667c3dd0fc61212452c541114924fe54988de8237047c07d810301fe03e408d492d9d86123c49f8810868f0e9404786bd055a0d1c03d892c999b3b0c23c84771021332e0c0885481cb039406d84428d7b0e9404783428d531af4354426384c6196a5e9c1e517a5332632285b70a362b825b1c9f116c52f5613584168253221c5ea4007848a04a4003422b80fa01c41154cc7804e0ff2652c9671949009e0ed8027057d33164f889fd17c521ee43d89c099873194572cae503a932f654b8a570be22a0265dc85902fa1ee265cc3a516212d265a48a988b2f165c0938680996f2a6444d8b4987e62d244914715951e1ae43bc871494cf299c1214cb3811e2c8a658c0930b8132be4f8868485bf2a5424c82de995709fc5504ca99c421c3c38887170d9e0d541d486cd194f3aec75589e714c22f665ec8e368bb7176c5474ca593e220144de48fb8a36288c5af411b8146109c08d825491eb23d447d8aa482db14940b64ca39d420f1c75589168807100c52684fc81af035c4ac439f87aa0acc1cf45158a2a1cac0eb86111bf914b6296825484c3098432d4ca1952e24e42a944d99272136262dc25507fa316a64fc9b10a6912be49c84ae993b010c0774c9b8126237c31e4c99848e) (q (ReplayFast.packedGroup 6 0xd3a036c06d00f301e411048cf8dee2cdc0674025951a12fc0b7802488d311a44a948c9951e338c4fc48b784a21f5458247718b0e1dc20acc15907c610623f5c95d0fd52296543811f162d21e654b87cf150121b65998a96906b18e400180e0815b02b40b2825490332a5c1ed87cf110e32823fbc7ad08211fd652d8a4d080d1fae51183d08fcf161c59c47e5874a178a1f3c2bd05760f9c3a6410f8ade043a3dec51b0a260fca3d1ca8f0b0e2ce4146878d93d627cc412478194b62d1429d476f94e61abc391850487cf05ac1f3473f94b61e02019c2bd0065193e12e8a8480ef07940278121007211f403b43e784860f9c5ad4623952a2454327418b951a062c12380550c451ce6138835706811cde18e854911f51c5654c851307be0332382c52507be1fda2d1c4ab093221ea2c0c5810b460a4237fc7f510d91be616d89288d8f3814710870f0e221c5c65387e68d8b259c4f889bc8d830a7c20746ad92ce27c44de46a99492190233fcb9f10f221c46eb467188221dec360899e8ccf304c7194655849e0d82322ca970be223b4526888b183e2962281c803183513fe54c84ff0a0518ce445895d14410d162ea88f5068918be1ef810f84aa0ff4087460382e205bc301461b863a28d20efc24700b6077a2f9c49b0add178e54383d5190e09522ecca950552294a2e0ca8d097223fa2dbca950552258a2bfc18d119915de208842489b3027426c8a96861f0c3c65f80bf0546325c5748cc08ae30314317430b950e010c185413388a204ca1a3c347150d066e37c819a8ad31e541b0455f853e31a2297c3c10d2e29f423d45298dfa31b2057c0af151913763c68a8e89af226c46b44c7818a284208dc9390235052e0a58b62894f237c658448d98e22a32244cc991511120662a8a9288b7221c3194449988a2a1a160c2c115110ed61da8ac6888f22243de443d91162662205c3f703f6252a203ca990a5e13f21e8ca990c8a2d1430d4325864a32ca11ec23d094d0e6e54885290cfd029e12780a686c7116c5444351856e20621a7cc4f15250cee44685f281c3038471343398a920aa460743158032004c06742db803e006c06742cf87be0a72069c51b0bb22c2c58f40d181a2034c21e42979d1a2dba145c9f1167109b6123897d0ccd09661fe829c849b301c54a403d893200f210dc779151d083e5f78a9283b72fbc54941d384ea18e2056c1db004e02b20e8c3d10cb907365f78a92837309e426b41b584f215420c1c44715c6110a099ca87089e0f5418a823d16cd04c63a68692821b0ad465c404d87ca0d3a016ca931d8600b444d82b511462a1c65c8a8918aa2a3a016ca93005a2a44546816f1136228c7618a8f0ef2038c25c8183009a2a5444f888b1146226c5a288a1005a2a3c086877913b62a347618131026609940da82650ef2013454a89db1142226c5a288a31d86162410a829b150e1abc25a86ed199a32040f9825504e21c5454e85c2836b2a2c3748bd30d761abc1ee83fd17221214544847908ee2d72099c89f11422a3c44588a311362d14016804d021a2a544ed877902661fcc44181311522038c7618a87023612d4232892d027d060e0ed85b9018a24b4543413f80ba1162099c8d10b021bfc3754131874a2a1a086ca91151a05bc54a8ec3021a07940f18133048e07443b08a890e260314542825d153a2a1c1d281e103ca3b0c1a3874d0ed60e3c121848704c604c43ac413382662a447618a8d031a116402e84b902de2a741ee85191372259c54383a5023611ec3ef843d18ea14ac3f183fd06a21dba099c13312ba288c322854907de025c3cd893282672a447618a8d031a116402e87f3026627c43ee8855150e0e9408d4133951a0794761849b03c20f745708a9103c604fc295852102662a1a09fc3dd097211140a4806b09da04fc2a3893306c60cea035c07300d608820a4c07d00e2088209fc3a307361f8a099c49b074a0244276835103ce08f4452413184d601d208dc697128a15dc58a410f84e21542086cec3151a06340b784b90ff22a2462a40e3849e18fa070ce2914261faa026c04d15122a4c5478c54809b013454340d794461912026c89b1d860aa4451888b005a22845a280bd16022a4476182a907422d74071824f077632e405e848f090211dc24385490a82151c546804d0f16199406b810d00862adc07082cf0686276c28d86e90c8a1aec0b7895d03b602cc667410d8d2e0434048810f0fe62a34761886b08b205bc23e805d03b6179c0598c670fc9043e13982e0821b03bc08f811b01f6007c136842705c22e9c1a440d79d860aa41d089630f162a3434b8ec300862adc07082730bf20d0c28d8645166a26e44dd89b50536332c0e481810fbe216405785b2809b093c5488ec3151a17ec1dd82a9017a0e845ae8a93091e120423b84870a9215042a3857f009a035c4ed845902de03ec0ed80ed01d6311408781f11962010c0c140d7951a035c08d80ed0e6e32c412a808d18ce1212082c09301220ff43cf40d792b2035c16d810d134a2cd463a40e3951e1ce2026ca930ef22a3a016ca8d020a1f7454980e30f2a2a2401680bd150d00b60168daf1a4a2a4c0718795184e0a5436a80bf001622a467986db099204143ef8ec311362a5415488a311160e845448b5d091e12e424380af0a923bbc6568ea1009a23247148e1111a6) (ReplayFast.packedGroup 6 0x2fe05f8cf08dab02fc679400b817e002a351c9130d451a9648986a48d43244c677436986d21a82210c3690da90a5614a86a087cf299454643b995fe2e4a120c2a1077101be0378a90846706341f34231846608c41208a95096e1fc424a4011802228820b3c4211531029654880a502cd25a61ee89a0916f318c5494801900222da37fc1550dfd200e4b488029133226456248a996722a220e3c1c71519035e06b8a98903328bc4f147fb82f62062145c9550515055e0c4815684930504124406d80da2a4a306c5f10c19007e00f8a8c888f1fec223414b829a052a40fca9917ba2b2240ec81f103a1ba2178c36911520da436a80bf19e6349461f82f11756338c64245c99a4a0da436a80bf115230fc1788bab0b92310a60dc9db10f525be1548549185d21fe3bc896e8b9332b45468a89184e23742e4430f9a4a32b41878a9119f2306c1b482f1115221fa50aca9711260ce41e847138e26285205bc149016d31a65d582f098ab276c62a487f90fe2eaa62ac7fd137d313e21a8973138d311614a86d4988733cc677860696f325742f4457f87de15fa305ca9119f2185456045f996f20c5455a860a84df09bc2fc4c3f801633cc36d487f99e6341c43f4c3b9512309c46e835a983f0e441618a96983733e4548800b0dba1b6c30a8ce519e1304e1ee86fa83a32a5c3ee81d0981b0a7c15a88e51529301e3c5834e90430aac410415782d6055a27bc5fd09ed22ae4558a9497c7370c6e5886890430e94152803f077d0a5e746870b0e22208414b424990c6120c4e0406d8ef21992012c139151a2a44124816f004a01b41fe419d951a178c644824715be013c0ce41139512091c0894b13856a2c4a4c6ca890782301a401c80313190e3e1c78a8697271e6c04b49c5951a093c0b88cc28d3705a4430438f93e20e3c34d849912b62a5234dc69b12b62a5234dc9c5152e0e3c1f28be3074e0aa44b3869b0efe302c21e8a8e938b0e3c2a489c5172506c647681b0938b03142c8438f93e22a5c4b38be3018a1d5465285e9137a27140a0858509561a6c1c78c0b087a2a3a605ca9504e60c742bd4a9d85ee1a5c64f469b92ce2a7227bcc3f0d3513be54a827300690e3e27784f7071d1bbe54787790d6a14140f586ee980f2a2402d8bb897ff1e5c2ea43a38a7e0e8c1c946198fae19da1d9ca950c96186413c83b291e71b2c4794bef809e14e25f1ca49152d2aae5558a8c97c32a340f9885695cb2a34260816f1362091c02d8ae490af2a341238856870709e43e483829663010c01f86e886930d2454c46679bfa1b2c3334a21950e030c59847738eea1dca476ca2110a918362f0874511da18323c1ca910f2a1e0a4b6c1e9151921a64b68b9e808b2a544348bfe805300a4022811497a72a340f3818d0ff12ed64b985a0975f176c2c340c9876203224d8ca8d00b613044c0465385022a82063c0c71362194a5d3c141056a0aa454a84110fda2a5a5cbc563152d2e1e01880231255124e15485490925007e0c6801f0036005425c8c8e96f70c941fd4b6f93ca16243744937951a2a4425c806e921330f461d8936877309cc24c83dd0156117c1dc8b24822f0504484839480f32a2408b809900f12d9e43184b91745035654c888b01a91c6657282be86930fbc203407d93ce1c62039c07d00e60d222d9c5b3167d2d8e1d3829f16252d6e4ae85a0960b0eb43e544c5813a1312089ca891672322c0894ac98ed210123ecca9107361e5c5644223904a2c2c11141d38fb22c1206ec1d301c101be546829d086e037403749bb9376389a37dc27f089e060a379c6f30df62cec6e74b5799c63212304c3690c112d4e18e8b02969714fc2a28aa28dc300dc3704b458fe6205259cc05b0782044a2bbc1410aee2a5259bc31d09f12606546816f130123265f0876911912cce4928b1f874e2d3258bcd2517552c2e3cb88249607218465c4ae9811e194a317c01d003e0064289862e95c72a241598118807b00f454a4acb8a262a644b3899e958f2a4c3ca8454956f381447e8ab6958b24e43ea86469583341c68e4abf9b8618145da47738f221dca467cab5119d2ade56c8b9e82c305840ee4a7d93e220144e1480b8ffa202a53bc9d316f502b652d864680df2a440b78027128e316403780ac94cb05bc02e89dd08b22e8a510c19110bd21d654887950bee21d2508ca8d02d6130415f49f9812619da203ca990a4a101a4efcc0d1531277602e8863057d1bc635c86f08fd71fac54c49bb91ea38a24d2c5790d891d7e4f88be28c172c64305875e91cb276c47249a18932233216ec03105b9267e28d851307a11aa654a83b1007e1d5a210c4210d511bd65328a8e886310c437a468b849e091c3458a888523203c14845db951e1de42ed4999952e38443088e1b1c6a38c4478ca61143a0e7447842b38566115c22e895292fb21ac1898a94838f091c0b7892a8387070c0e3859c92df1ae4374416782ce11124b1cdcb0cff2e7c33f8dd891f72de447d47199d561c6463d448d951a065402a848c92b32a642228a9714b62b024a5c56f021e00742f1423d8a8208f249fca89128a0b0248bca5b14922bba47fc3df0fc6106a3a9c31d0ea508d611a850491f718543af8a9100062c6412a444792d2111a472c7fd10f5237e2f888ed11c9012e3c187770aaa012a46bca930f2a318a469ca93170e))) (q (q (ReplayFast.packedGroup 6 0x27a41af44d79446135a5fec523078a2ff2601c2730a2601d21f3c80507cd2fbe1d8808f118117e656e85f9062d078667d81e1152125f64d08b9f181e372c14f8dc2926b36bc5f745379b6e1f0a034ccfb152236bc57b80690a6e1bdc18b8db6887327c449a42bf88720afa438cbab12262bdc29982970a6e30546db8dd71bb2308c4be8871119e2e725f7c6f912c61bdc30e46f99b5e2a546e58963173e1be430e474f8b4e1d3a5dbc14b07fd22260c781850dd50b7e1f28a9509320b7a401c88910050b7e1548c0a82132a54139834b05be00f403a8108891b2e742464ad186ae033a517c7270e52191a03ece1f00f9285e0b784c10e311f0e4a6853683c3338c3e189a882c307840b04a1599f6340c5488c4b06be17e44f4cce30c3926a618b85f915b91b1e6fe86c68b9727ac4e789c0862736bc54a8c271512325c5cf867f1bae376448485cb062621c446749659b5e309c14a8a890a6e36dc48486a11845255e4f889fa923f225c15344bb8e2e305425d48f387da2b4206bca9912ae035a1a5c2730a260d2a460c2730a260d0a44ac6770b3a024c4b247ef9de20e3c77747e9828227c44de43eb87d630c23a4c0c50cc91bfe5448099023e14d2365ca8f0e921412345ca8f14662252336c019002a2a241ea80bd17dd15d65f18e048acb127c1d089f488eb199c478446d87f211d425585a086d712a4255846d152908d635286b11b5e2a545c186f906d502a605482348a4f152429344bb9c3e27a463b448d9a060c5a1ecce1f0e1601f671a871114c201f2157c5230a3a2a8a10bc711042d0a6670f821b9c0e266210bce8d11e61b2c50e8e371d2a2eda100c9f11905072e2898b5e8223085c10e811082ab1de40cb81ca82a72a9c12840c181822a543f783ef152e1cf45498153151e0c740aa8513040209e410d877905320d742b180030b1e0ff451f4299934e2a1a10dc0c1152a080413c8155063a054c3f78a970faa227c0008513151e2a541f785490436104448f8a91012e1da424684811511086e5468513152e0fbc2a48a870d7a0e9437e811b0cba154c42e8a5b152201742ba83b90aca07ec3458a2e84032a5c3ea889f01822a543f789730cd905560608a9518062a5a0a9c0c1152a2a5c3ea889f0002054c1008a030dfe1fa428d8a8f063a2a4c10d83ef0a92055404b421b95221d0c54786b50ef22a1c33b83a51925080654b889f07de1524000821b04020c742898a8f142e26a452d8a910a12055210dc0c1152a1fbc54b87d5113e25cc33641558ed212042468a88818309cc1ec80c1150e2a3c289831d07420d0c049807509320aa41f785491526086c14c8c910c2618f433b8c0b08be280c3a280031766095c25d868c81830f64546849905520fbc2a48001055e233437e8193150e053c0a9829b055215240aa80c10bfe2a2450a88c110022a5a5cac90906d508d622882350d722b221ecc3ef09322a445ca84930a92000454682af02de1bf43b483d9151212045474c0b952a144c1d08c0a98d31ac42fc846a8c97061432542af855e06544b448f391e6199a632c43f161e110a517c549169919364f28a2f1236193217dc4c100b60f0417d465b84860f2c32d473d8f7e1cf2339c673138a19f2631c2a9186931666928baa9417127c249458d8b1a282a621ca9505521aa2383cc4105fa1c1a060c0c1129d2fee1d38c42806b09cc155803480432a3402a802113012f3e5c18667143928862e78bfb14422dae7028b3b9d4232a229bcc1514420bf659d8dca80a32a241e08050804700c401181d481732a2404d805b07aa02e429b426f952a0bf41374b2390c62a34123816f009e1c624a1c67318ca19f214cc6bb0d72144c14c4843908620ec32c49358af226f2344c24f06c10da61b48b69195a18221c8c6970d122c1c1c8485b952e17dc5b5482b924a2a4c4158a8f0ef22f3a415c32515111c6638c8a8c862f338c18b8a8e8c2f2a3c30b8778862f2b7418b861519f6187210cc4bf1055052e54982ab07e22f9c1ef8097151e146c3bc814b08e5017e02f8c5882972a3c5498779124a2f9c15583f1049e052c049805f112a1c8462c8a8c82972c8c1a78a8881132a4c49282ab07e22dfc14f82a917ce0a941d38c69011231a4154892504b605344d282ab07e22f9c1ba852515dd022654b89f10282030c1f887dd0296216c544808901362a3c049877918c60e4c342821913b231c44a18935151a2e8445b8791150531c60a587dd13e205040898a8c98db2a3c45b8721112931a6154892513e2096c0a0855b13792bee357850490b72bec42d805d17722a32631c93902262a325bfc2730a261af23bdc2570ef62dfa621c03b0f2530fe5d288e3052930be30e88e30d4907be3ac825503de2aca41fc9e5107d2e86548876918c12ce64f28b38935b141c547851b0d7226b25c9c6d512812dae54b894515012ce62c4887e95e712e45f54ac988362bcc20b4ac59a06312a4acc16f053a25624fbc1410b0a20145ae473b8e760942034cdaf152a305451089291b960b6c58c8db7173a27da030c06900c10a5614a8b69195a30624b6c6a1173a25b464b4a7580161b5436d860b18d1299600586d50db62504634435b988a0d6a510cde716d5278e6f38ba08e0f379c38349a19bca2e82379ca750de5253653a8dd092272534379435f9a360d7a18bcd1b062d) (ReplayFast.packedGroup 6 0x1c64078816502d60f544108261077d0716402864b16a9032e54a87fd13a6188c0be87c9122a196441c8837038a25844af89c70195071653b8a9482971df44e8887c801b0c5c51984050296255400687790d7227540cb8b1d152e02843ee86ab07b61dec2f786630cbe223c48b400d82961014543800d152a0c5c02e81c515220c2c54b80a104ba02243b583f10a4a2bba185c317029610f454b41c5829610142e683168297101418b800d02961de435c89d512a2065c376817d0616167c29e84fd152e0cec0508587085e071432844fd963a1de44a8817d0d7227540cb8a97067602842fb858708ab1de434584dc88070e9c1f88b4c839b1de42df81bd098e050a0a5c00d152a07343258405062e2a1c02e85a7163a052c548816f152e0cec050858704ba20ac60e876b018a1e744ef8633148e16845d887510ec228f43b1866f107a239c23f414b98221084543800d152a0c5c0e6840508aa30946568cb5187e1b5458e85a70b4a192c76181e91c7a0bc46d7805d0c2a1e5454b8611067602842fb802f0b0e09745b68ef11c22100c14f8dc319c633b433a814b0d3e30843bc868a8297052c64287030fa633e46258542880730743b5879d07e213f420183d68d171dbc43c46759252006c33a43d787ae21e43eb4543853e370c57b8ce31882187438486a71b6e372c5cf89a11c3e38d4530839d05da28747188e1b1c0e150c5c1467595b217843a2868a88ab19d4335877908a91fd61d380890d7d101618b8405152e10f41ef8b2e8cd32a5c52b87dd111a17d455c891d01ea20dc3344405950e003454a8a890de210143258a91048e05bc66d803717462f744fb46f18ef21ae44ea81970fe9101654b8317005e003454a81cd0c963b0c5438a891a4a07a477886151822108461d8c27187e1b545968dc311ba0c5c1788daf114e181c5d5891315ee20c46ec84050de232b434f46f1950e2a5c3088e11165a370c71e8cf9184636dc3838dcb0e1225f45cf8e1f10fe2662202ca89006e2a1c1d384050de20ca43ad487f9c0e27a45c14831906220e45d14405806e2f7420241cd839a063c0c2855490b7175465041cd801a073443f800d11962a520e6c77912a2216c31381cc919727c43258a0490ff21fc544805d11962a4463082470a4a05bc04c8cdb100a28145b38cdc9197003454a864b10fe2a2454383a7007e0c5c5198a97110e28144238ca101ce0f6a453cb9d195a1a7a43fc87f152d227e4298a0490ff0c5c19d862700ba20142d380a10b0e1acc1298b67138a0d823fac85b0dd115564ea8554862f0c5c43f87f5001a2a5419c8a89090121fe4aa85e88feb0c5c5134511952a00fc1d882730d522be459f431790fe0614545887f031e33040b9815f109a2a1c0068a95076237f41788daf1822108402e889f1512309c61d8c3f19c6349436a8c8519da2eac48985330fea38f45968339181e2fd418e82a51b8638441dd83c515ee32b460a8c531c3e1f4c38783171b6e372c5cf88a702de091c19286f117ca025c28881dc914f3b0c5488cf90c2a18743588b991de22de244fc5a510ff0034240887f001a2a54543851304e61aa40ab831d10a121fe3bc895110b705f45c5830a90a31af449247f5801a2a5454386a902ae20ac1ef8a971522135c59747618ec2336c4de46f187ea0fdc5a6464b897217b61f78a0a8b6b2a442f88745128515563bc86f0849330441b48a8711ba1a846928c2284672e74656869e840b0644325407b914e2dcc46588bf0b6900360068a910a4a0f7c3a9400d952e0f7c006802f165d01063ca885b163a17b42aa8847040900be4ae8a3a801b0f7c54b89d3150e017418e8513165e0e943fa84d712ba262c450889f17661a340a08249137e124423c8041150e1a341ef87530a460e945978513063a003411988511512023c1a38c07005d010659c887f0ef21ae425380430e962464077834319ae01ec138804103dd28d64e3845a8a87349435841d9950e02f41d2831d162a063425c854303b203fc0b580110261142615a8a348143140c3a7400d98660fbc1da80a10a1214740f3800c81431434288800d97a6150c0b580a1001a04c2505c18d1415337e15e876a95db0f7c576849299bb2fac1f7889c99b701744318718892712e424c8492969b052c5a64cd997ba2bba1fdc3fb0e9a1daa065c0cb1461335e02e817103b133563e983168d5b1fcc3564cd3864a2c0a3bbca9114ae1dda495c05d02e224aa356c6ad1531123667d848c97f71a844718b9c86072a5414f830317f533461a88bdc999731145c9835f03d2325c3508a14977305a45dc824293d327a435842dd80ae0b720e1c1c3036e095a661c0d904ad2dee2fd8b7a86bf2e741af404d856a15240264cb39a0617e2658cb670e31284654480bd0dfd18d654482b102fe284431a47c38f861b1a653c7f3169d327e06a8dfd0a663bbc06a82971bfa305215fc4b9057d32664ed89c08d37263434d4bd19532144c5e84a53818a19923f4c9d30b0e26fa22cc48f08b117662ec87e914a5324e54c858b12ce228c5ae8c9185521fa2643c05700620b5262bcc570a59320e0d981a10a8532066718c8498f71c84282476d854a1db263acdb7126931c66388ca8973336bc54a8dfd1c0a2f6470d8a61073a0bb450e8e310cce284c5cc4c71926a3812618c5f90d42340a1afccfb1a06)) (q (ReplayFast.packedGroup 6 0x3bc404285590ff21cac0f980dc814315c4332404d952e2a4402087790096108464b83690daa182c00586db001a2c5c1be8cf9195a1824545817d019602843f9804c814327545ad8ef11d862a1c3bc84c71c7a18546e18a8b02fa1ae40cb8c11192e0da454a8daf1226384467180a11bfa1a342c88533054a0aac4648d25158e06046db85370c42198461289351c3e161c61e8e050e1e270c3528bd9107227c43588a611bb20e745e782ec81972a5c548804b150e2a2402086f113aa1de4545817d17ea1a5c18e87f316b62d543f489c115760fe44af85f5108e19940d781a70c8e296c4d640a18bee2c7435c80a1175e1152026c6650c421fa2025ca8700822a2c021817d0ef22d0440286f1098e2a5c02687e70fd2211c4f589f300962d043788a8b02fa2a1c0218779098e01341308b6d0fce27cc423864d13aa221c2b38ca080972a2c0be89d50ef21ae437681970095013631485d118fe1772025c4d707de193440289d50ef218fc332824f0f22012c19089010bca1e0429d850b157a2db4291892b0e4e07d40f88b09075e134447a834b0f89012e49c87e1145e2af44e3404180960134020859500961444543408992362062025c041040a063c065800d009607ec0fe804113e22a1c02e803f039a022418580c30516127c1fd82670aca1db40ec82d6851700340258a8703f6010404485950d5108161458a9483b32944435850e831f032c006804b03f607f40208a8715121fd405e8a9502621652065c00d009601040658a9513e2202c0fe8a8700ba0c7466f8a970f9a2f42065c805001a012c0fd81fd008227c44aa8a8700ba00fc25483b101960224185876b0ed2099c4fa89d505ae29f4435850f14cd032e54383b100822014254803f001a012c0fd8a89011200dc54b876917ae099c4fa886b05ad012e02089f1150e0174548818f00962a1c065818f074a0c740208a91040a169458e8795152e1f7452b85f70eee07641a54205950e0c744f8895515120ce44fb89c313a9012e54a85950fe606340f28a890b4a2c743ca87830f1e012c32b8a5b166d07963f98595074a0c7454889f112aa2fd45ae8a970d2e120c3ee8a570fda23b42da867083b3158c32f418f8082063c02089550c961d7a0c7c28b1529032e0208a9107c2063c54880410b9a2a1c54883a7007e032c0208a331512039c1d38a97017a00fc325859507be12a45fa85910a2609cc34b87ed12ee16ca0c7ca9513a61fcc3e48205152227c44aa8a970cd21f7452b832b197619c441b8cbc8197010406589f10c9628120c2c6d516ae2c5a020c041090106063358779158d01065438181074a0c740068a8916ba0b4454a804115d61e6c65384f8808301040c08a89001a01740c28a87074a0c745ae8479076a0fbc5fa83c5017a30cc0998513031e12e41f78a87017a0c74275844503b2007c0b581e50651063e2858c6f03b1061618b818f030a155218bc2d1152a329c7788ec30c0a01046fe8dad150e060454480bd17e6370c60884211876309c61f86d50c162c5c57b8c1500161b6c37389130a660e947088e1f0e1e2a4454b8e3d19c633b418b8e3514c20e741768a1d1c62386c7028b9f1b9636dc6928c2286530d1c0984317950e037431c81210d6e1d0c156877913f10b46543804103022a2405e8bf5078a0e9418e8c3316ba003454380bd074a0c741ef84a916fe04cc2898273124a020420f4215895a0ed2020ca97001a28cc0208aeb042a169c050833b0d6625841688a97042a02844b0864b0b422752168ca9513a61f241ef899108a60fa414e886310590856006804102de2bac0c08a8700ba2a2405e82471422073454a83df042a12e444e8af2842b329c59b41cd83f62f9c60e404194662a5c54881cd152a274c3f987c9042a169c050833b0d6625845b68abd07be26440b8845300821f9a10aca97152200bc0c08a8700ba2a2405e821507de0c745fa868d08f20ed42858c6f03b10106548886310a6111452d8040842b2a1c0c08a97152207345448e110c222a543028c110842002c67c86150dba36b461d8c27187e1b545ab86e7162e244c05e8bf31b862bdc62087091d8600bc7788e3d03d2338c10a8ced1a061a9c6db8dcb173e278c70f8e3514c20e741768a1d1c62386c70388ab1a4a1ac20e6ca9715222a1c02e81cd0b4a2c7405087950bee09741858a91005e0c5a0e6c1810c963b0c54383a7007e0bc454b8a91005e3bc430a8611146638f40f48c11084201745448c27187602f40738b2d187e384467186171b86349436a8b5719da21343818b17184630b46208709063a2d7410a86b11b722f8c4be8e1f1c6a29841ce82ed143a38c470d8e07170622946d782d1058a0b1c5de83df0a260ff420f81cc862f0f7c2898b3711aa0f5a185c32907e224943b5421599c62a1c67c8c110c3a32b462941c5944608542d84181838a2a543fe81810c4e0c5c548816f0d120c2a18bc1810c4e15a2185c05d16ce1c620c0ca89038a2a543fe89d3001a2a1c02e8b67041e03140c086290b0e1fa43f3818d07de211c18e83a5121624143c384f3138e010c12e8abd138a335c31f8c890f162a1c1d280610a521d34131426184a2161c3df8800838b017440281c50c4e2d9c344871902de17fc54841c5838a25844af89c707f22a244028a87076200fc02e8037063a02f45b3868918fe) (ReplayFast.packedGroup 6 0x48407d8897165604c412a825b000a070a026cef119c60c2c35888ab0cce1b2450e83c71d561c9402685588387070c3a5434596ba1a341908b4884f7022454b8c27188a32d461f8dad152a384471e88dd1d4237f4548861519f230440098c5317f611846718c230e2e0c2c6db86b1157e22ac70286670d92287439583c719463aac7788c09144600b42d8408982a202241c0893283bb1de433240898ef218fc3bc8a91152e275435c819704f62a545b787f1011224e43cb879109a218a448581dd0ee22db455e89eb068a1192268c7790cc90e061c0863f0ef10e0613d8a9515222a5c65b83ef063a02f425c83a5049e13440c685bb0b7a134c315862903ba178c12e8abd07021d32269c6650ef10e060b8838089a32a443c8879704f62a540448a970ef21ae44f28b6f032e19944828629121607743f38b6d157a27ac3d983458e521c9c268886c84f72a4454b8cb7001a2a4405e8a97196e0c7425c85ed13aa1de435c8b3108ae1e443cb88050dd2065c49c83a509a6022440e881b10ba21643e789eb0fae167433b851b1452024c55280ef068a09ea269c2a913aa1de435c8b31131109ee093827a88af1de431f43979522295c3bb87f685872a4452b87770f5a2e9a113ca970fd60e943ca82b5152e0c743468397018a05441614145951224f466d82c117be2d0c113413d828a115c09e44c79b6e07aa15cc627018a2aa20f5cabf1c0907762f287e104a100ae02d8195057200aa074cab3032e07ac0a8846480c72a2446e8c271a4a2e6a030ca9102de295202fc7f903ba218c64540599522149450b8059098e018c030805f01d1131e3ad8653048512ee1928970895b1d1c144437b952201ac0a4837a846b370c6d782348703023c07243498e3a1c7c32340c9832e24e444385050702137438e871f104d01be54a83ef09720a74292816f113a0d2412386b90ef217ec03784f109a61da424f806b0292278428280c8893f260c633825480df12e41f7824700dd0d2654b816f0972260c633825501320d240fe81fb054e25a21a4cc6109ae0d2224ecce30615122e6e18ce31269120e6d78a95173e27fc217446f99f637f46e18daf19c607846db853718e108d65ca86f704690b0654486270581119e1fe85e680131e5c004445d853e2f021d0ca9119f21854562430987420c741848c7d0d81115666c8a9880a7014c50b824f06c110be6e18c27151219fc48485fc8813370c6138a8912c62424352440599520fee6dc857487cf216442e87df15550f9654c82b10ed21c521f0cae515110f665f281de87af18146e18af718823a842708e8d1de236dc55f801d0d8e1844708829683972a6418e81ca876b3a34373891315ee14cc3e083b4879b312c30a8a14876f2b8439f852c876b3a342c6846f09750c3654a89db06190ebe6138cad18310dee4f0859c8373309c69285c90d3e06e41334145827a11740a2432b88a62642194cdad152a370c3028c16862f2df4627806c861b2a5448a846686172a2446e8c2718a630ba126cbef0df906e61268adc82f305cc3bc846302be05e42f0874509ba2d6437281b885fb0e1447f42ed893a0ed2172c927149d0b4660886a0847f1e5411f428f8f2e12da145c421196a032c34f8bfb1965028637b8ab5014109a670d8ad71161053e1bd8c2e803b268417e89e2803705340a78b8e8027007400d8013150e02f43f2416183120582133c6f303fe14cc1ec426187be2d9c204829c849b335447186a2845b08b41c2422593b221ea0bdc2a503e905ce3bc817302f629aa106c4a9114a043a102c7790cca26bc61485e883ff370c616815483eb00fc254826905ad07ce5f38c0a83df05043f986a883cb153c2a541d9812619ea0ebc4e11d1a370c76186f3185a05542998ada839b36e46e58868838b1dd462e41af97c62cb41264015802600542c6418f849e11ca0c0c00d0fd62a5a0bec63b07ba296c44e4155982a30e429b4151801a1fac54b40d79532292c06b40f593d236e2065cc5f06d1028655780ce810b2e746928c22809b1cac0eb831501b9012e6d6824d0b9e278a020c777014e03d2006c00d00820134050804d0ef22a1c0258b41098e2fca025c04d010a2a1c544804b074a2c4a050ca9103fa07ec2408a8b02fa27543bc86b90dda065c5438a890de20c345a9854d0ffa18fc33287a503fe18a434182250ee10216469804d00822a2c0be8779001a2a1c54486f1014207f40fd808516a50286548804b150e2a2402683c117e902163fe8084809b234c050800d009a2bac543804113aa1de435c86ed15121bc40658a89048e017451383e714a62b9c24586ff02de071c5f0889d03dd032e3cd80bd0d2502864ea8b5b001a01345758b36810b199431487e8809b1de41a7804d152e2a1c54880410ef2012c2638e3d1822108464b83690daa182c00586db001a2c5c1be861519f2370c545817d0d722754376819700ba2a2461386f1061a2374124860505ca30b43798e110c6231040428779098e275435c8a330a06176c2c3873b147220fc12e8abd07ca114c0aa896f097205c43e7820d051e11141db89271242296c2738393079a22b43d140859bfa0ce43468c151b5a124470f8db719c607943878dcb0d4a34947508b9f0d6238144558bd90cce1b245308a1d073a0f1c755872501421a3424884831c7a054412d81c50262))))) (q (q (q (ReplayFast.packedGroup 6 0x4c46038449074e2a5c4a285f70fd603f409381010206085458385ff00362e3c1ca85870d66094c0a08171196108560a886810c4e2a1412e86e080f7085454a8a910fe603143e489d314661de4206807a842b33e454886151822108409881e918762e9436a8ac1195a314c5ce83a105e22a5c00682151a4a308c3798dc3185a0a6400687f313a627044f58a9115120e9c0628a330c2e04c401f80e7082200343f989d3137e0a4214ccdaf1b6e1c1c01f83a7151203143088a3319c6185c073830b0df22134358801d17061c2c7038e21053238f41c386a885332a5c548802f1de23b0c4cc4291975e1f243bc86b9116e16bc2c48505161624844174215995a00341488a9102622a5c00687eb1512054401f83a7018a00bc51987f301ae085430b80e710c62d9210aca8917fa0e9c05e831d0d1a08545fa8c33188e0b1c59b8b0f0a3a31bc0db81330a2620840de841e85230a64502800d167a2a5c0628a91053228dc5448151017a05342c38b54829b27ac4f98a37110e24e40a58a33029a18ac148890f0ee62fb448884010baa0c1c3c68a430dbe19e44bc89870b410a6667c8a910c2a3044210813103d230ec5d286d51582314c5ce83a105e22a5c0068a8905ce1bcc6e18c2d1b5e36dc383803f074e03140178ef10c2228cc7618e3d1a4a338c30b80e71c220c2c37c884d0e121ac400e8b830531035e2818a3512c2035a167c7c913a628cc19582ce864f1fcc20883e686130fd41fb840285cf07a45ce8d251845092611d8448840b004c1d2875907aa06dc0088242818b0314006820481af274c2d040c581ae03144f640d78492257454b87eb063a04c406b835107ca09244b0895f15220b9c542856885cf2a5c3f580d7151204c4146c51300260c7465c84c105e60b9c3e383fd18ca05940b583471605035e124896112be035c54281da81af035c5488ce30262349467d8dfd03d2309c62280bf061209241464309995a32d45d2894117560ca4608824907f200344ae8ce3026207a46138c45152a1fcc6568cb5174a33b46fe86d9017e1b6c54b87eb1a4a36b42648dc30c0a1c0c2998a8902de14947788b471c7a3b0c629830b19aa36dc55f8e051c422f6438788f10cce22ac358869109862c8c44e8bba851b2a5c3f5831d074a26144bf88c101261de431e40d781ae092454b87eb152a0c741d2898512fe230464d40d7849225844af8b8f152e1fac12483f912ba1fcc06b81311512072c2a2853f168e0e943bc88b709861c8414e828d05662f22176c66d0bc5035e124896112be2e3c54488dd184e37f4176800d1a4a108409881e9195a32d45d286d50c162eac19486051b860c3c38185331b5a33e430a8c1118a6229c6118db7157e38147108bd90e1e035c671861c85db2a5c3f58249063a0e944c2897f1182326a13dc3f50ca5092600685e883032a5c05e80c5127e0602113ca890bee0d8a0fbc2c710a1070e6d68dc3196a2e9436a818516ae0df41948af71226387c6208470836f06240b587f8826300343bc8abb0bd2257c33289d50d7225fc5c040e98d2e24e45fa40d796f23bc47618d25040a1ac471e88ab08e9022618e82a517de2cca006ca97001a15243f54077820e0e52006c779001a0d3c544406f92720e4200fc197036e29b412b400d952e1fac037800d031a05bc25c801f048e2a5c18e850900ee0e9418e811b0a4a0fbc05e898100ba02243cd840f126d022634987cd002631ca03bc31d05da0fbc0c68247017a101c5af879b0a1a236c63785c080df2a5c3f586b90ef200341d28a97063a0fbc2848737036e167408d806f0fe62794074406f80ee007c0068a950672289c03740778d721de4006831d07de1cdc2ce8c9b0a4a0c940b784b9003e0e9412380bd03261bf43a6826313aa236c59486e917c2010c5b880ef01f20882026c18d048e01da00fca970fd62a5c00f83a5063a013454a81310236003425c83ef0e6e2a543bc86b90b3a05442d68425064e2172026c00d16f61cdc3bc86b90b3a1c8422b400d952e00342a487ea801b2a5c548800d01ae022402640d79532293406a4089817a0c742cc800d01122a443258a9513a60e0c5198779081a01ea044c00d14662a443bc80890f9227940e186b90ef22a5c04487c9074a0c7408d8a33110e245451b87b101ad070e19c840d00f5035e5b789e511d2161c0fb883e81131ae43bc8a95055227545988988801b2a4454b800d003e2a24113893d0582054200fc2b5074a2c4c30d8cb6801b0e945488a97003e295c06b800d063a046c0448a89058224fc3c18875018a0c242bb869281132a5c1d28a91003e035c18e800d0112007c5488a9701ae0c74006820118c502260448a94826305043f88b5c81131f7408d89f108f5007e00f804d95122a443ca87790c7d007e00f863f0ef1007e54b87eb1bfa2a5c54883a5017a02241a282a90b7234943ca8c27188a32b465a8c3f0daa182c5d58329152a18146e1830f0e0614cc7088e1f0e1e1d941278e3d097201340c6801f0b76038471a8a61073a09ea026c08917ea38446fe8a9715220e9405e83450552309c6228cad196a30fc36a860b17560ca470f8a950c0a36b40a08e3d11ba3a846e1861519f2325c35c89e51822065c1248db7157e38145ec8a61073a01344f286b90dd2010c376819716de02f41d28a9714461cf425380ef023e) (q (ReplayFast.packedGroup 6 0x1b5464083df03962a4430a8cf900161b7428984ff030a0df45f98dc30d1a13847508ef11bfa38f47468c27161a022454a8daf05be0aac152891315ee3b0c6718d25119214cc4b28c750d8d022600283df11ba0c7428984ff17e61a3403b8dad1a4a37f415183690daa32041ef81cb1522185467c800b0dba06141be8dc30c0a1c0c29986a11c2213847508ef11c7a3a346118c2d02aa387c38787110e2e36dc55f8e0519c62f640a78a610d62279c5c18eab0cce3aec50e88f91d2a31aa03bc51304e60b245c4808880a72a540b481f5048500363bc834e800b00340028595152a04c40298141007e16143ab4053801a00144f88ba2805f28dc538401b82821f742c2857900de2ae2002ca97018a04c400687eb00ee0d44260802f152a274c002827b0ed20f8419d801b00a62c1c4df8b4f07f209840664053801a2a5c3f580c500ee13040178a95000a04c41f0833b00362d3c54b87eb00ee0014098835104f61da4292845480371ffc57885870d660b3a002c0c5005e2a5400689d3152e2a44002833b0036161c3f989be800b2a241d28a97001a1fac0298b0700ee0014062802f152a035c588405380ee001454b861b0fd500165488005001a00bc54a8a97018a0cec0a0801b0fd1001603b8141001a03140178a9513a6001402187b910762e8a002c00d005e2a540628a9701ae00bc03b8141001a031454a87c913a62e8c00283ad108500160068141005e2a544e989bf07f22a440988a89017a01dc57e80c5152e28cc3f580530a7e151402c81270246049409082b30c1a01ec28e82af03ce047c2608141152a274c0528c6502ca05ac12a8861000a096c2c380e70822095c2c187b8814b0b8c25184ca80fb007403e407b856613041cf81651109016606f80ea80a72a5c3f58a89017a2fcc03b402f80ee00bc098800d152e1fac01f829f07c2029403d8ae50c4e014c062812906a209ec3b4816f0a4a0e9c2608361049e285c05a8a970fd604c403b803f005e0f84052807b0c4e0d843ca824f018a0cec0b783a714e209746038058816b2e8c05a83f91956051414e40b589822e8c4df84ab0c1e0b640a282eb087d029654b81310fd609ec0b480c280f72a5c062800d026201dc1d3803f053e00bc3f583e100f62c1c1ca84c1067602d405284c101e20ba43c940f187be10da05aca970fd60fe44af896115422a1417a8361049e285a052c9d3059e2e144df407b952e1fac09883a719a21f2a017ca9715220294017893d00f602f41c58151058101ee54880a5026200bc313823f0f2a2a5c2fb8077127a0034224889f0b2d00be5488bb3152e00343f5802f160e01dc14f83a7072a2a4405280c50676006c2c38131007e168417784ab13a60b62017c077152e03145488151005e01ea052c00d018a2a5c54880770fd62a24596814b110e28140e2884913e627ac42d407b952e03143f5813106a2140c03d8b6315120a7c1d3813106a22a5c3f587950302307c32783fe80f72a4413d8309103d01de4698ce3152e03143088077152a18146e18c11026201ec2e487031b5a349421081e918762e9436a8cad18a62e743038bab15ee3104052848d1b6e2afc00e870b19f60c2c0068a950fe6274c5448a970fd604c4692816f0a4a03142818ec316ce2e8c65389bf16463bc41fc8961113a28d45dd8e3d1c221ac470f88ab0435029654b800d0fd602940628077152a04c403d8a330a8a14fc3f989d3151202f45b389bf07f20a7415983a5055a024c63640a5952e03143f5807b005e149459b4077801a031403b8809175e17a203bca97001a1fac098807b01e214940b78a89017a091c1d3803f00d603dc0528545160e14fc292816f017a091c1d3803f00d600dc030875b16ce01dc21b829d18e60e1c1598be5089202d407e40a5952e00343f58b0702622a24062850313a61fcc2d08961146a01de01b80610eb60e9c12380bd02de14945b38ba30e3222746398b2304aa0624052882b00ed03de03d8a970fd614940b78a89017a091c1d38131007e03c40358101152e00343f5813101ee2a22080c3a7018a2a5c51981310fd6050440286bf04ba062420585790d761de445d40f7806e01843ad83a7048e02f40b7852516ce2e8c38c889d18e62c8c12a8189014a20ac1f88107073101ae03587a1016d03c609881ef01ee04c403d8a89152e1fac08080f08207108461d8ba51512237461388a71a4a33546568c528203151429f8b67006e0c943ad8013048e02f40b7852518e60a740c482b3105612ec22480fd83462ea207bca97001a1fac0788545160e14fc098807b151200fc0628a33074e039c30b87f313a62a2412380bd02de27045b389bf19b60fe4193829d0d2e3144571809b0fe6274c0b7852513822d9c66d8c73064e062462640f1951204c40628037152e00343f5807b017a05440788169176d03c62818887029628dc50281c513e627ac0a685870baa094435982530e661cc4436407b818a2a5c0068503152201ec19d87950bee25145d88c0701e2031454b800d0a062a4403d833b01fa1e545d883a70262301c01f8143089225142fb8a3301ee1d3c359896104a619e43918879027503de281833b128a17dc3ca8a330b2e089c3128a850d2a161c35980f70b4219e43be89cb044503c654a89d30fe626fc3f489610c4a169c5c88597008603c207ec7951762) (ReplayFast.packedGroup 6 0x3a346928665184638446088b0d195a1fbc0ff8db7046a387c49a8e070e1e085a05ac00500522a545448b2d19c60b7c7618c971bfa0bc46d78c27188a02fc305829519da0e844898533000a13847508a910c2a33e46e18a8911ba38f47468d25184632b40ff8db7183224d47028e2117b21c3c530836d13ce1c5c7558ebb0d9a136c1aa851f0a6222bc74a8a1d0cce08d46084097952a09cc28986a9095202d2014c0290ef20d3a014c029063a2a2405e87f30782016c1c68bf30746151404b8cd3022a0fb460d82b302d9025e18e802915120e343f98c1b063a00a454483c1017a2fcc2a28b2d1b5a0e8c1c68e3d012e2a2405e828c81e32a2405e811f012204640388918812f001427083df1a4a2a4430a8c27188a002c67c86dd09923b0c54488dd1bfa3a3464b8779052a2f3465686d500f6048c0928c190c1613941578bab1de2244c2998a19173a308c6db894d14422e6c60840899de2099a014ca97005202244f8895b0efe1a444cd89970a4e268a044ca8907be00a44f887f3063a0e9454b895b13b632bc3488b3703962d745fa80e905861244297824f00ba0afa03bcc8f0356043a014c08900ee152404b80050a8a00a446940e7812221b41ae891880530eac1d28a89017a00a2071c7df088100a6544832502d218bc1ef851301c6178c0ce8b230f8e2b7c1b58029023a08ec47f40e382ba062c2288bd50485035e1ef87f313b61a442618b2304b1025e04b800c818707ac65440979bfa3044210808903d230ec5d286d50c162a2446e8a91184e01dc45383a11a4a308c0ff86051b86172438185330c2a33e42a48ec3000a138475087f3063a0e9471e8e8d0ef2276c6568c5301be2afc7028e2117b22cec3878a6106da3bc44f3871711023aac75d86cd09b60d5428f8531115e3a5450e866719c6187435888ab09522b5446086bb06dd01de00280771522022454b80971512003204bc3df0a260c7404b81fd02de149431787f3074a02f46198bf501d20f141238c8902661544220826b0fbe2f9402f40a5951202f41d282ed151101de00283df011218bc3f9877913b612d4261868d01a201dc15e82bb0be61de41a78205151101de6088421001602240f48cad196a2e9436a86db0fe621cc76183a5063a00141ef8779096a0e4c4ed84c30c5e138475086051b86144c6fe8e3d1d1a2a5c305807701861c4c6d68a8918a61b9c61983c5191231641738703026638440db83291b6e14cc2a88e1f157e09e4135870f1c0a10343888bd91c361c5c53089e71d563aec36684db06aa147c29888af1d2a28747188e2701ba0cdc01c88c680ef10846568cb5174a1b54305800b0db63b0c4ed83df0a260c7446a84e11d4218143f98dfd1c7a3a347788b3709fe384403b81851b5a070c1be891307ae0294042887518a503461ef8513063a03445af4089982202242a48cad1a4a1fcc4398ec30a8a14fc4ed84c3192e0a8c3bc800509c20f7c75086051b8637f4746836901c6325c15183690daa02242a48cad1a4a1fcc4398ec30a8a14fc4ed84c30ef200141ef8ea10c0a370c289831d1bfa2ecc46b88b71512309c2e4824f11ba1c0c35085330c0e2eac06b829d086e1cb4397845102721f7c70880f11412191c54e869701cd03c654488dd0c2a00142708e3d1d1a3bc4066821119c619b407081b881af349464b82a306d21b5446b8c271512237435086071756199430a8549195a3b0c4ed84e11d4218143f98dc31bfa38f47468cf9184607fc06f8abf1c0a388459d8bd90e1e3bc4530836d176a22044ba89e70e2e3aac75d86cd09b60d5428f8531115e3a5450e866701ae325c1ef8513063a0e946018ce317020c4435d831505b6252206bcdad1c22035a071ca9114ca0a74292816f086e1c0c2278025027a1f7c29980f109ea12045048a07096a038c5448a9d009e16a2078c2a306d21b544a08bab19f62a443048e3d1de2234c67181e11512309c18581ff18d232a46dc81af1c09039e0278c5107f9037e6dc849d0d6102264ed87f309861de425a868d011203445488779069e0f7c2898a97063a235404483a50ef212d41c986970d1a276c3f984c301be0ee421b863f10e61f7c3968a090c8d037e6fe86051b86325c151800b18220da436a86db000a1fcc4ed8779096a02240618dad151223746138b0d17f6181c37387030a660e94708818f063a0e4c54b86150d1a130c2708ea11c7a3a3467c83a11a060ca470f870f0e221c5c0738491195a338c0a786a71b6e2afc7028bd914c2279c7558ebb1a4a037c0e480d90c26010c07d89aa81cf325c6088369151223746138b0d17f600147618cad1a4a035a068c4b507be144c18e829d077214940b78437012e0d3c31f844f08a221cc06887df1512093c1ea8a09140e1da402a8a9c81bf36b42708ea11b8637f4746814f0d6222ac33386c9143a3a5445785d309b60d5428f85c70e6a1cac28a82db1069035e67c84e11d4237f47468c231b6e2afc7028bd91c3629844f38eab1d761b3426d83550a3e14c44578e95143a199c7188c371c4e38a45098ad1173503163bc86b50e861672061c68d063a0e945bf88c105920ef4492809315aa22040ad40898ef212d41a78c9701122a2205ac8f31249029631c8835081a11440da407787be144c18e84a904e601dc59388f30852097c58f4089800a0c741518c1106d2))) (q (q (ReplayFast.packedGroup 6 0x1fcc26180bd0ef20344346406984ca314434b8326808b1de45448247152e222c2398a07153a011402786988097370c3818c45052a1b5435086071a4a2eac2a48ec3160e14941ef816f0f5e13847508e3d1d1a3bc467186a30bf230b462087090e2a1c445f3871717b631dc1dd8ebb16963aac4f38a611c6a387c4d081cd16ea13da022ca25152e222c3bc816f0a4a0f7c5448247153a017402783fd18a21a5c54083270e5a1ad41bd403995da318a003c0290072001c02280bb0fe6306a022c0290b5e2a5c4f887f3152223644ed877902e602d41e78cbb072e219443384110f221e5c2f08a82803f007c5ce40398072151429f800507be2a2405e8779116e093c02280690782016c5e68c830246049403d8139099a012c1574069808a001c6d68cf9184e31140058a910c2a1b7401c8d25099232b465a8c3f0daa182c5d58913116e1e5c0e280290b5e152476180051d422a5c6e187f30c0a172c57b85d5188236b46e18af70fe6276c27086111c7a3a3470887090e221c5c70887791b5a2a443088ce302e633b46118db7157e007470f8e3514c2279c7558ebb18ee3bc44458a4d0c8a21b4208871d0f721b94282404b8946106a022c0071b5a33e46138c4500162a4430a86dd007234942648cad196a30fc36a860b1756244c01487790a923b0c2a2853f000a13841ef8ea1151202f454b86111c7a3a3464b8c19008a0f045e68123024a01ec70884e5055e3bc450c8b9d184636dc4a687070e121c4438b8c771d763aac4f38a611c6a387c02586b119c601a2022cc97000e36b467c8c27188a002c54886150dba00e469284c9195a32d461f86d50c162eac48988b70f2e071401485af0a923b0c00284e11d422a2446e8a970c2238f47468dc30fe618142e58af70baa310460886a1184636dc55f801d0e161c4438b87f313b61de43088e111c3e38d453089e71d563aec63b8ef111162934322886d0bea29142c48a5c80730c7454489db017a1fcc2618bfd18660114014800507be02f41d285130c5e004c09980770aa200e4090833d01dd011618e80448113130462b404599f2309c622800b1522185436e80071b5a325c14a86d50c161b9c00283df1512237454b80290c2238f474687f301120e346e186050e06384428980e911aa316457b8c410e121c4414a89db18221a846818e111b5a185454b861119c605cc0a786a71b6e2afc00e8e1f1c6a298405f888b1476205c4dc8044817f13847508e8d1de229e46928a1d0d6238c44558a9a81132a243f98c27188a2a440038c97052a1b5430589db000a0f7c46e8029152e3b0c0448a8915221de405e8a9707822f34093860d151202f4582817308c5022628980e911aa3164044888b144a191406284110f761eaa044cd25011101a630e801f995a3062003ca89165a1fcc1d38a91017a00a454b85af13b6001c60d8a57195e1f741548c6300de223c3f686470cba0e5c2d688670e4e1f62003c31d000a2a244ed83df0fe6130c3bc83a7017a007c1d5803f095218fc12780070a8a09cc56a8b27034206f415985bb020a03ca003ca91038a2a5c01485af0fe6192c2e587790c7e1e5c2ea84a90756276c26183df074e02f45fe8c330bae30d434b82c7000e1de40028a590e3a141453f86bb012602fc20c40078a16079c003401f984e325c0028a89165a00a42d782f10c0a370c38187f31522237471e801f0a9222dc76185cb1a4a07145488797152e175462282950daa182c5d58e1109c23a844ed86050fe6185467c86111d1a338c0b98ced184630b462087090e221c5c0348ce3029e3042034c6b11b72073400e8e1f1c6a29844f38eab1d7631dc778888b149a191443684110bea1c745228a7f0b12230c45f882e803f276c54487f3000a0f7c01485af0ef22a4405e8a9718c6175c61a8c4713821a5c16389f302e6007c2898069165d02fe15982ac803f159c1ef888b149a220452c88e91026007c2c786bb0dd610640cd8453095901065488a57008102d63f989f113b601143ee891d088e295c20883db0aba32ec2fa8a38800f00141d583df17ea0f1405e831d18661a342898273188e0b14165841d082a23cc3e38bbf07fa1f8c35d83c904761b2c00340899b5a370c3028c45052a29d43818e3d07ae308c3508c1080d30e9405e8273188e0b2c20e80ab082a113c04083d5124a023c0774029801a01a405a8029152e00143bc8665071e1f7418e8a9516fe144c1ef80cd03e607ec3ae85a3189a265c4b58579040606b43234069816a00140148a9519c6309c62280bf063a2dfc04b8c97052a32145448b2d1b860e94460809305be3b0c601834b05e236bc6fe8e3d152e34945d589130a6601a46718c27188a02fc14a8c85000a34945d584e107be3a846768a89165a1de417885131c7a3a3454b86130c7e32b43908c190cf619dc35d8ac90786113c228875d019e20d47088a0319aa0222034ce1100d232b460c406999c633b467d8d0309c23a846d78a951bfa3a340f080691b6e387c49a870f1c0a1c445ec8e1b0e2e29844f38eab1d761b3426d83550a3e14c44578e95143a199c7188e2911ee23f41ab88fb119e2b642ab40b580522a54002831d16fe025c05a8dfd152a0bc46d7800519c6309c18e8b7f012e325c14a8ced188a02fc64283a1122614cc548861519f22a245968dc311ba1de416f8ec31c7a) (ReplayFast.packedGroup 6 0x1bdc55a8a19014207c420882570122047c3e780a911462c5448c83bb06b22a8a054ca99149a02a204bcd25184e311464b82950daa182c5d58a910f6a37f46e1860515320c3c3818533038a1de423989db0fe63a847778e3d003e308c0ff8e1f0e1e1c4405f8a91195a349430a8cf9012e1ac205fcdb9157e381459d8e1b17b200b4530892307e629e44dc8a1f143628741478e3110b2389c714805d111223dc66140b5988a325c14a86d50c162eac6e186050e0614cc2708ea119f22a447468a971d8601a46088e271c52284c35088fd0142308c5cd81ff080902c60038a91184e31140f480951a4a2a5c3f98a890f6a0e946fe8eef1c7a00143bc89db031e130c65680b5031a00cc57f85bb00260f742f982550162003a05acdc30c0a309c6228a750e0614cc36a860b175607a400284e11d422a2446e8a910c2a33e47468ec31822314c5fd8c2303fe03d406140b18636098a054c923153a26e45b04097992e3064671861c812b2e946568cb4801f126c0c683dd09721de40c785bb07fa2b34242800f037a06fc1df408b9846131a03ec3cb023501e677781d71846338c676406f8fbe009c4254069992e311436a860b1756075c1688c228073276c3d3402993b61de4172400791a6001a00dc13904921f8a003c029000a2a5c54480bd000e2a541d38039048e006c0b4803f095200dc5f480b51056183c2a28053072a01bc0fe809b01160eec336825502c6057403487dd00f22a5c52b8a810e5a22da03cc229043e02c426684df159101a60b183df0a4a32342b687af0459012e3ae85a31012156a022ca890242013c54e401b800e2a540228549160e00a454b804b15122cb401c8247000a05bc0348a890ef202f445b88d918f6006c35d85a315a901a6030852507be1f7421e8779152a0e9c289871503f62f9c3328c4d00d21de454a809d035a088403c88090af2156c357875d192a1412034ca8100d2265c4ce888d14e610e2034ca9504e61f741d38a810856265c477875d0bb201a203cc9f1137a1e2442a4069820a0d32022c039000e2a5454480bd0089012e6138c97052a338c6768c450daa321401c8525000a0f7c0b784e11d421de45448247000e2a545968dc305e236bc46e8a970052184471e8e8d18222c3435183cd12262bdc03485491d8634942fc8db70e0e01f401c8c9718222c340348007152a00a445b872d0e421cbc3bc85050d7632b40b9800507be325c5448b2d05e202f446e8c27152e18442898ac908a2113470889290096222c03c8a7e80fb33ec0a784091c2200743848e1f0e2238d438b8a6113ce3aac75d8c770d9a3bc426d84d509ea0d544a38bdf0a3e02a42c68531115e3a5450e8e311c36381c5c18cad18d101e645e886c80d3001c5448a95007202f4022c52507be1a345f387528073001c01c800500d2001c5448039000a0f7c54a84a9007e0eac1d380bd063a144c5fa8273012e2c9c61983c508962f0c04780450fc501a62a28b0707be2a54254803f07560e9c54480bd0a2609cc3ab8097164e0b541ba808f15c60d3404a812d025d011611d80f28073309c6228c97052a1b543058a910c2a33e45448007152a2cb46e182f11b5e237454b80290c2238f40028e8d18221a841d0891315ee00e421e8ef1008a15246928c23195a36dc3838dcb06260074385871100d2338c11a40699d862a5c3088e3d000a3a347038e211c6a29844f38e1104d1011601c8a89000e2a5454b8a91005205cc05e8b2d11b2006c52b87dd13e21de418e83bd01d208943f681b1197a23b42cd88b3116a095c33d886f1616190c3684039800e36bc5448a95165a370c6138c97052a237460886a119f200a401c8d25184632b46db8dcb06263a8400284e11d1a38f454a82f11b5e309c62282950daa182c54488dd0d420e844898b2d1b862bdc6928c231b6e1c1c54b8611003a1c2c3888717152232b42a48ec30c2a33e467182351c0e388471a8a6113ce3aac75d86cd09b60d5428f8531115e3a5450e8e311c22386a01cc0051512001c54a80391d8638442708ea11b5e2cb46e18c27188a325c14a86d50c16237460886a107422bdc178891319f2340c5868a910c2a2a5c01486111c7a3a346718173008a30bc4458a4d0c8a1a9c4268db7188225f46e587091c3e2e7c3888e350e2e29844f38eab1d761b3426d83650a3e14c44578e95143a38c470d8e07170603a440b8ab5195a1a72022cef1000a36bc6e18af705e2244c548861519f22a5c3088e3d19c605cc61786a71b6e1c1c6e5829713c6349437c400780522a5c022843d000e276c1ef87f3195e072a022ca89000e091c05e83df0a4a01140288aa901110116003807d008a00a42a2854907561fcc0b7852507be2a2412380bd152e276c34280d709862c8c66d809918a201a41dd8173045d011603e8007005201141ef81cb000d01161d587f30a4a0f7c5448247017a2a5c4ed84c3053a10dc5fe844d02721f7c022887314762a240b784b9031a17046398c6f00f102d605e8037176d01f654480070a4a00141ef816f13b61fcc261889d053a11441ea80bd1c2210dc3ef844d184e311464b82950daa18146e184e11d42237454b80290c2238f47468c11161a1a8430380b50a923b0c4398d250b9232b45d58703008a3bc40258ce31b5a1a8c57b85f9188236dc3848abf00f902d6544800713b6)) (q (ReplayFast.packedGroup 6 0x3b2037cce3184e311414a86d50c0e2eac6d78dc31bfa1a8c4d481ff1b6e32a46e58e0509060b6c217400980121fcc54b83a5001e05bc5448247017a00144ed84c30e320154027806f06420c7c1e587bd0f3206dc0dd894a80df2a2400782470fe6276c261816f0e32013c02a83a5017a0014037824b031a126c58a85c10776078c0d9823d199d01be3f989db098605bc54480bd0eaa0fe400983fd03061114109820b043a055c0c38ae9014a09f412140098fe6181454b8007153200246e187b51bfa293430a800f1512091c7778e3d192e0714656860900de0c8418d831f141e0fcc7088a1f1436304425b85c90e0614cc03c89b90dfa04fc42c40799d8601e2037cc97000e2a646568609001e1de4239872d0fe6276c26186051b862a5c3da83a51bfa293430a816f151202f47778e3d000a01bc1fc8c110b921c0c299807d0236384403c802d125a33343de80e70c8e260c57087df015d01f664b800718222a5c3da8dfd0c0a370c2e487030a6632b43048615001e3bbc71e8ec31c2201e66928c27188a0a5436a8a8911ba1a843038bab000a13847508e8d152e338c35181b91352389c7148a1303fe23f40508ca909ee0fea037cc27188a325c14a86d5000e2a6465681c5152e002469287b51bfa185400284e11d422a2446e8eef1c7a3a341e889230efe287c01689eb1c2226ec60886a10c0e338c5d581b8802f0fe43cc899f0d79003e2408a97000e2a441d28a99149a2a2405e800f12ce162c54f80790782043408b86c4801f2a2405e8a97000e2a441d28a99149a00140078a9500de0f0402d845d053e0c0c5b18b01063e283c3de83f90ef2063c095817f013e09044c78089002e129409b81e480df38440374079800e2a5c54c8967149a2a7c59a8a1b143e1ed41d28005001201e40e284b70fe61ab408d87ec80f32a644b3858b1142293454f8acb152a324c139875d00ea17641fe841d0826121c35d8aa7134901be54b800715221ed4002800f152a0bc46d78c27188a3bbc71e8d2500de07a462180950daa338c3058ced1756308c00f406f9a4a2a443da8a9505e236bc6138c45074a37f454c8a4d19f23bbc71e8c970ef20a5465686d50c12182c5d589130a6600cc61181ff1b6e007c1ee85b70552126403c8321141e0fcc4da806f01a501e66e18a9504e613846fe8e8d0af6338c3de8935005a2daa037c6bb166101a64668193129d00ce6138c97052a338c676401f9d8637f448985331b8613847508e8d03fe075c6db8ca91c4e38a45098dcb156d003e00f803306a22a5c0038a910f6a00141588a8900b60f0426080bd074a1de40c78bcd190605fc38c8121024604941fe800f02ca05ac3f988730bc6090c1e583f904e21af457a8089090a146428b8137035612ca019cd251512007c02d83c10982001427080bd11ba309c54b800715221ed41d28dfd15323bbc7468c970ef211cc0c78bcd014e32b4187817f024218241fe87f300660f740868b13091e11dc19080a3076d00ce7618c45052a1b543058bab09822a5c5488a4d19f232644398c1107f22fec61186f30a6600cc5cd8cbf0142033c2da827f039d00ce71e8db9129a28846d6829f160221244278646803f384404b8e1115222a2454b80070f6a0e947778e3d000a007c6928e11184e31145448a97000e2a443da83a51bfa2a645268e3d000a05dc0af82650be21d143d686390cfa093c0b88cad061e32d461f86d50c162eac034807907ba12e40c68933093600cc15d87f90b761d641fe8acd08860c7c04780da80d3309c6228a97152217c40038a99149a1d146568cb5187e1b54305830f0cfa05c43d6824f02ee057c31c82651a4a1fcc7088a89017a23743da8dfd1dde38f40028c9713b61824261806907ba01bc1ee8dc3152238f41548479092236b4013887107fa00b43de8ae1011a106a037c8110dae0c8418d831f0c8e1bf4037401f803e01f449980330576004c007407d9d8607a469286051b8600142708ea1184e311454488dd1bfa2a4430a8cf91d1a32b41878c11196a1c0c62980cb046614cc36a8c231a06182c07a8c4b157e1f0a00fcd250c0a1fcc6e1800509c23a846138c451512237454b800715221ed46fe8eef1c7a3a3464b877913b611cc14a818f038a130c656830f0daa1c0c3058533175602a405882a9003e36b41948a131c3e1c2471a871114c229e450e8c111c621a840458e1a803f2a4454c81c50ef211cc4ed87f3184e0e9471e82a9057a124400f802d12460fcc4dc8a1f14360a3c42c805d1112036444b807d1689007e6928c45192e0a5436a860b1756370c6d68af715221ed46fe83290c0a2a6418787030a6613847508a4d1dde3a3464f86c71c4e38a455f83571b6e033c00f8c2281632a240038a990ef2063c4ed87f3017a2a5c52688110dae0c8418d831f141e0fcc37e89b9143e286c147885900ba222406c8b448153311464b82950daa182c5d58dfd1b861814381853309c23a8467c8a911d1a3b0c0348e271c52284c60883570d42033c6118b9b03fe36e45f186c6812f02c469287f3000a138454480bd11ba309c54b800715221ed41d28dfd15323bbc71e8e8d0ef2276c036818f098632b418780b50a8e15042478477012e0f744ed8779152e2a4454c8a4d04ca16d402783fd090a1aec0468ae11992146c4ba89731701025e04b8cbf1982) (ReplayFast.packedGroup 6 0x2c5408d8c6f00bd00460118dad003e07a40048c27188a30440088c3b0196005c6db8d25091900460118a950c0a309c622800b182230ec06586d50db636b40048b930dce007c0f48007002e0d7c4898dc315ee310454b8011000a184476184e11dde38f47468abf003a1c2c38888e113ce29845f88e3480472a2400f803f074e0014007816f000e2a6454b801111162f1c06a8a5b0f5e002412380bd00d60ff422284bf041a146428b833f1809004600f8009001e00140038eef152e0042010c3f90f32267c18f86bc802337f47618dc303d233ec0b784e11d42309c622800b1512237471e8e8d1822004c61d80cb0daa2e4c36d8011152a36b430280170dce1c0c1af8b9d0a660ca46818ca91c0a2afc6db8e1100422c643538ce3185d005e6568c528023004c1fe8273095200dc0ac83cb002e00dc00983fd095209cc0ac83cb074a02f4106856f0a32145c2f18033011e00440728123024a086200fc00f02de2a2405e8779003e092c1ee84b90046014424483c118260ad40448255179a0a4c2908541091e254c0f681de8047007c00780070092309c6228009192e0a545c9800b0daa1b6c5868a8911ba3044665837d1b86007c002800f19f6138475080071dde38f47468dfd00460c5400a87031c2214cc0238d251b5a2a546fe8c11192e309c04581ff1c3e1c3c3888db7157e38145ec8a6114f2287433388ab195a11aa011c3a5192e2c3454488dd184e002414a8c111996001400f83dd0ef233ec007816f048e001c54c8a971a4a01b4045802d1bfa325c5868a8911ba309c00482951822332c6228b9300161b5436d837d001e33ec692808b0de614cc0ff800700da00142708ea11dde38f47468a9713b6008c6d68db7157e38147108bd90e1e29841b68a79143a199c4558069192e2ad4656846a80d303747188e111c3500b654a82730bf612641548023020a26d41e8899f00de2a7c06985eb0682263c52d802c809312e41ee877902de2a2412380bd15322a5c06a888b144a2df452d86870fa218040be89b507d21f7c22883d500920ff4001866d009e027408a869708fe23ac1ed404998a21bfc34b8c8a808f0e941ee8247017a09cc2fd803b09320aa41708069091e11f2016c0810455008e1d28dfd184e31140048c97052a2e4c00586d50db60df4002801f07ba1de4007816f09c23a845448247017a001c54c8eef1c7a3a3454b82730bf61264154810500d238440238a1318a202641338371005a008a023c49904e60f742e183fd133e1e7c242897512e6069c5bb4033924a196a011c07308462244110402181c20ed200fcc27188a325c14a80091a4a29945c98bab000e2a643bc8ec319f6003c54480bd11ba3bbc00280330642007c028848907822f340918125012a37f401083fd09823b0c64b84e1184e38f47468c1101161bcc299875507f21bec0448bbb0a561484448808d1b5a36dc4a68a210d62338c0a74021952a36bc14f830505f6244c5dd85331b5e325c2708ea1184e38f47468c11011636dc29b8ca91c0a2e7c2e786b119c6053a00fc03306360e946138c45192e0a540048d2514ca2e4c5d580071d8633ec0078005151202f47778e3d1d1a2a5c00f8e110ef2325c0b7824711ba3bbc0028a970fe6276c43984c307f232b4608828b00f203541988333066a296c44e84450506114414283d5009203bc0108023008e2cc41698ab080f318146e18703185a310476184e11d423a346fe81d703fe389c7148a1319520cb419787391c0a033c03e401f80f236bc54a8e11184e311464b82951a4a29945c98bab19f62a2446e8eef1c7a007c0454095952e03545e38a5b01110236537868e8117309c64b829518222c34618407d8b8a2afa019c3a5001e2a2405e803300a2263424484c116222c0c1fe83e305e6060a019c0091a4a001c761800f000a13847508eef1c7a3a3454b807d1b86309c6228c97052a00246928a6517262eac0038ec319f6003c00284e11d422a2446e8eef1c7a3a3454b86050e0632b4608828b185a310401986111c221c2438888e113ce298471a8e1f13422afc6dc8c6919c6053a019cc27151223741458c971bfa07fc6548e05157e36e40198c6880fb01e46138c45192e0a546928a6517262eac6d789131d8637f4299846f195a306203ccc27188a325c14a8a6517262eac6d789131b862bdc5868cfb1512237460886a11a0617e46db87070c22138471e848b003a1c2c38888e113ce298471a8e111c3d00ce671814e8013003c0038a99152e2934019800880df09cc4cf875d00ea117a019ca89017a01444c684890782016c088808907f20f8c54f8b0280132a5c00387b500122a541788daf1a4a309c622803303d2025436a800519c632145d58c431dde38f460881031c22007a019ca97000e1ed40028009152a09cc1788a991a4a29340078eef1c7a325c0198779195a182403c8321141e1ef41fc8c1100de16dc24c89b515622cc2037cdfd1b5e309c62282950daa181c5d589130a6613847508a8911ba3a34761806e80f32a5c00387b51bfa002454a82f11b5e349454c80050066309c6228c97052a1b543038bab122614cc6568609001e1de4239872102de13847508a89048e23747778e3d1d1a30440378ec307ba12e405e83a5162a0eec125827309320ef444a8541091e116435d8ccf0b82260c07d80b3020a)))) (q (q (ReplayFast.packedGroup 6 0x263a00cc141070e3244492887b12f6297a005c8d3000e002c485820e8017009454c831d000a144c2a48e111bfa2a24284801d152218546138c45003224cc64b82950daa2d5c67c800b162e0df4045853300f20ca403a8dad00ca0e9454b811b05be0f7c46a8cad000e1de41d780bd0ffa276c2708ea11d1a197442080c30142032c0428db7157e381470d807306da1c5c64b8a990a92001c00284e11d421de47468a970cca241460887a900c6037445583890d92201c03e805e808b19744208a9d008a030c051405f9d763a5402f88af06ca174c0254079800a0b7c00380b5121616e2032ca99063a15241ef801d126614ec3ef876700b2001418e87df0ece15242848a970faa1f3c1d2811b0a262a4446a800705be1ff44ed80bd0ef2199448289c701521ea412e86af13921f5c37481c1008619f429487b7011e1af440a80ef04e22fe202cc3df063a09342494019804a0e9454b8a99063a2a242a485090236001428983df003a2a4446a800705be1ff425c80bd0ef20ddc248847901e2199431f890b049e02943ef80af15c200640278206804b001c54c8779004a01941c3853f00b2001c54b89390a7e2a24260802300b60f0405e83df0ef21a4442488b70cca2f34053890b015a01ea02cc005063a2a241e080f10982008c05e83df074a144c3bc8a950606302c139834b07fa02242508a3f026a010c4a9805880cb2a2402d83c1056202f454c83df063a144c5978b5f0c3604ac54882b700ca090c31f8087092d00960038a89017a2a6400283df063a0e942898779152e201449c809706f20e1c2a2853f01e2027c54c80971a4a0c74003837901e214fc1c388051b863b0c6138c451512237405e83df0ef237f44ed86050d22130c6568c1118a6172403c87030daa14cc6408bab004a22dc332890b0162001c4858a99016a2a22058cdad065202a430a8c1118a6309c54488dd00f225b40028a99063a03c40038a971272201405e84e11d42144c3bc8dfd1d1a384403a80a50e5e33e461180df157e381470d807306da1c5c034835500961b3475d880718561b2461b86b119c60c2a04fca95181609cc460834b17de12ac04984c3004a22dc332890b013e0d24650867706a61aec0978ac88153001c482831d074a144c419865904f21af41a18093013d009654483df1522149414e80251801027e3bc8007152e1f7c3e787d50151025e0038805151202f454c800507be0c741d285130ef22cbc5af84f90a162a4452d85230162001c76180971216083a04bc09715320c7428983df16be2a4454480b51b5a32b454c831d000a144c1ef8b5f19f2309c6228a910c2a002c7088a8911ba13847508dfd1d1a304462980790daa2d5c58b896d0dce022c1948d030a6601d404f40b1952a09cc460834b18062fbc0498613016200141ef8779124a021c0b580810c7e298c564824f10c6331a058c39918160eec25084a5095629bc4a980b1048a0334485820e819b001c54b8939000a2a74650804500ba158c1fe885d033228fa03bc3df0a2618bc03b40cb808a0316127863e818702441ae84ec817f024408f8c9d076502d64ed800507be0c741d285130ef2001c54b827311820d2c6018bef0126184c0588ca10ac602ce001858f07fa28fa058c273063a1de40038a970fbe1f3c3ea86650153271c12e86af14d2065c30c4097800a2a64289831d07be2cbc04b8dad195a2d7c67c8c27188a2a4430a800b1c222a2446e84e11d4237f47468c1118a601e436a8b57162e25b4373808b0652340c2998075013d02965448ca10c8e210404e811902560484051c05d10ba104413a825506ae26da04fc09f19c60c2a04fcdfd0d4e36dc55f8e051c3601cc1b6871700d20d9402586cd1d76201c61586c9186e3494358409784e607dc1648b88812b09ac4d3408d8ace1ad42188ab28117370c3818c391225015e5448b25009e015c0e3408394da2c6c377407d9c620dfa03cc35b16d101d670f870c80e7387c71b400b80161b72035c00b0db501a677886ce80bf3bc4369404b9de20ea200dc01b150d00e601c8a94808f074c12840358ab6054a019c3ef077100360068a92805b2cdc54c40238a8a2ff2010c2390461007e0b98a8e803b149c54c401791322a5a00ac1750ff5003e1b486a080132a640078a4d0011001e003848080230fe42368755152a09cc01a8020801f09cc4cf8009001e1d7452d83fd020a05241a0400f95320f443ae868e80132a7c0374007800e2a5c00480051532259c2c588a1087a0e945248a9f133e2cd44ad8a95009609cc2ec80750d7a0ff434784130106249427787988013003c5448247017a05bc00f800900a2263424484c111520d441fe8799088a1bec1048c4880132a24007816f003e00445918121017a013c08a869707760f143e3802d000e2a6454b800911162f1c06a8a5b017a0e940f7813301c6217a004ca890022048405e83a50ef237f4007804f022a0f141dd801f009a3b0c00a8dc303d2002400284e11d42309c62280071dde38f47468a9718220ab40998c3b0196024c5c98d250b922eac3818533003a2a546d68329002e008c654402d8632164a011c48d098d0076254803704e600843cf40119512007c008800f000e001454b83dd0be607bc1d2849b031a12e40b78247017a2a64009894b0bc60ff428d85190a2e05f40c188a30fbe) (q (ReplayFast.packedGroup 6 0x191c32487df1092239c22189c102e2180c4ec8b0b0fb1002e003800b198a01b2007c887038a18fc3cb872d0e5e31e2001c007152e24e44028009110e2f1c001800f0a36185c00f801504ad003e0048007152e28dc2928005110e2f1c3bc800f0c56291428082110cda18fc1fe80170e422b245908bc4801f1de433240038a4a000c1fe829d0ad6218c3ef88ec8017001c1d280050a262a2440280bd0016091c0b78021152a09cc012804f024200ec08a83770ae60b74013400b9c222a5c00486111b862a2446e8c97184e001c608800f188a0a5436a860707422a440058daf15ee01ac1be808b000a1de44438bc70a262a541398015002216346208709146e00643158a450c2a33e42708ea1161a3b0c7468d25184632b46db848b1342208c1b6871700d20d5402586cd1d76201c1c48e1b1c0e338c11a402789860752010c52502de00240038a97110e2f1c402877913b600a434884c313e62aac222808d0fbe0ff4262866c80331de433240118156114425584170d76065c26e400b8012001c54b877913b600a434889f3011a221c49c8a310c56276c51b8779002a32843ea8a3511a21abc26e40098902002c0038a97000a0064004889b03f22a5413983b1127232941ee8499083a02ac154803d131e02441a088c503a100260028019152a09cc1d8800b000e2a5c44d877900220f7425c802b04da002415086fb0cca00f415c82410e7e316a004c007152e00ac0b7800b0ef209b400884b900322a5454485fb000a12641ee82730762226c02c8027028e10540188005152a09cc0038a9700160f7424c889b028e02ac1d887790922008401e8008806300c42a4832512d20a9c04089368063260c004402b8ef2063c544800500322a541398007152e002c00883dd0932226c54887bd083a113c05583d507621de401582410122294c1a08071145900ae0088a91004f2a240028019152a09cc0038a9700160f7424c889b0f7a107422780ab07aa105435d8a4d0bf60ec43bc874900da016432088050a9200844b4802700ba013c0378105064603bc12e8b31138e26cc2574027923e14d40338bee8043064c24883230211004600580070ef211cc02c824f005605bc0038a970016226c002814700322a5413983b115121de4402875d16a200840088a9680431074010844f004e127c004806f0a4a13ec039402b9512001c0058a971136001402c81470ef211cc127806d00322a5413983b1152229343cb87911246224c1ef8a1f127220142d5875d16a22b3c055844f07aa00ac02a804f07fa01bc08284e906460d0412e816b06ba271c3ed865c80571d2444d853505ee027443688f506e6269a010c00b000e20145a88019152a00143ae816f152e226c0a387790e9209cc1d88a89082a107403f802100aa013c004832300dd008637f81d5190e0ff200cc00b000e006454b89af00da226c3148020803301d400580190056010c3bc8a89000e0f7425e805b04da294c55486fb02de2fac4d786650c5200cc01886fc808726c4544403382de0004140825103061abc1fe8be1156500c600384bd07ba1bec05c845100b22562015c02b00321de40188033001601d402180068063063c544805b0c6900ae3bc818f000e002c5488075152e0064544805b149a00cc02183dd112e138c022803100560c8c02c8ac2808b2a4454b8a4d011213a402c8ac280872a4454b8a4d032a064c1918059158500ce0038a9100162a5c52680750066152402c8ac280672a2403a8509003100861c781668033008400387f1152e24e4005889b003200cc3ee84d906e6010a019c019001600840198074808727c4089403382de12e4003877904da2a2405e83dd06360dcc18f86fd18a2010a00cc00b12b600840b78075097200cc00580070ef209b454b8a8911361fc405e83a5000a0f744ed806d00b22b0c0a389590d0e113c3ef8019093209cc03782a900ad006603283fd093e19b40268857170e064c04d84c5110618b429480190129010e02c895913060ff2019c00b12b60084544800b00ea15240608513000e1de41368a971272226c3f880bd074a0f7425c803302de149421b829d1266276c44e86650fbe11444e383d50d5e01143748a010086326c0774059935e01b4314829a8043002c0038a97152226bc526802115860164314829a80b31de43324021804201d40368a89000e002c06089c70ef22a5c44d8a910f7a1fc405e89db074a0c741ee849300ca12e400580070ef218fc3cb824f038a18a431587f1152e24e414d890300b210ec4328171004e2774233402180da008403a40598c5218ac14d8903112627ac2ef4021832a064c191800700161de431f8a9711362a443de8939074a0f740608905138e1abc01082bb04d61d9c1a187df012601e2010c6af1522001c00587790c7e1e5c0ca81930646071454b889b0f7a1fc402c86fd0d7a09e424a802110ca16b42ef859c80f30d2433b40758016001c4ed8c550ac225d44e3806c80e70244115834080cb2a5408f809104ca03bc15680bf00862832031c749018a14d2012c3df07fa117c14e84ab0985005e3bc872d0e421cbc00b86770d5e271a00cc33701662e5a005c00b15320014003801905be276c3fe89f1139227f41074019800e0c741d280050a26239454a827318062fbc00c802480bf24340ed4025952a27c440285a315a6) (ReplayFast.packedGroup 5 0x2a4400b815d15120f041a880bd0756016c17b81610246157c2a28469070a009456440178012001c54b8a37002e156c0238aa7137e1b8c010402593e22b4a00dca971522295c00480070ffa21ec4eb89cd003624c449d8907104a19543b988a914561754552809d051229044c989951379006e00387fd00122a5c5488a37088e21ec4e689d714ae221c518862b138e187c01a86c310c627bc012824f00360082012c0070012245454483c1017a016c5488a9711520bdc04e81270ce61d041668aad1049008e54b8a9114ae001c0048887040224e440287dd13e2255c02e8bd711be23b400c8a95108a2a5c003800900322a5401f84a9110e2a4452b89390fba237c05e83a70f260b541bb82790082200c41489c7014e0d8200dc701073500662238a34802f18ac32a40038012001c54b8887178e002c54480030982005c13d8705195605bc3ac80b907b1005e00387790006002c0048a97110e2f1c5488017000e1de4001800b00122a5c4438bc70042294c54484c100b600141e08018802f2a540148a8900422a5c52984c100b6001c004888707560f04454802305ee027403d8125038a199431f8a5b0a3a2e344838797050e1922001c00b1512005c06b816902de006c544800b002e035c0018a9480372a540bd8bf6802f00140058025152a12a40038a891522002454b8887178e005c02783fd164d005e0038a89152e002444380bd0ef2008454a80050cca0eac2548a370c5629145e38017152a00141d583bb078a006c64185131591005e641801705ee12c425f8123024a0bf2012ca89000e2014002800b13b6130c012804f00ed00960048007152e2a2440289db098600141d587791522008451b86650c56291444380bd178e005c012802706e60de41b380f90a1631bc21381a5035203aa013c2f7024e183400f830c804b00240038a9715121de403181270c1a007c18640179512008400b801906e60de407c810b0a16112463781a5084d005e2548a8900c604ac09080ff0e32320c00b4021849e18fa00cc4a915121c6464182f702ca15f41e9401782ca2eb2008c80f101a28dc51c400b800e2a5c02f893900122a5c008800b002e001c4438a89048e22a404e842b05f223941818c0d10f612ac137825504ea0f6c3af8cc50b02156a00bca91000e004454b800911b200bc43d89cf044a1de45298a890016016c1e0812b013a005c4838664802f236452b8887085a19244e387850ee62ffa008c00b000e2a5c0048887178e00443828cab04aa2a2405e805080232a2400583c1000e20142e58a9712721de45488a53098200244438bc71512016c5e6812b0242027404483fd14b6))) (q (q (ReplayFast.packedGroup 4 0x1bf41a481d9018d004e49c888711d228dc3158a45100a1de4283851b003e003430b8257138e1f542a9834911da19ec4dc88b91001003e01c8a970012000c3da8549005a001c54b80091272221c52d801f102d00363578779019214144da871b14e5001613b8800800700345448003000a02f40bf800b8ef20082002ca890006004c0038009000a2a5c4438317153100160048007152e221c5e388050b961de45448939017a000c08f8265000a0264123816f0a4a14e402e805507ce002c3bc8939002a007c12b8199033e1bac4ec800e80172e8411080010cca08dc57d89c6800b00240038a970ef2000c0108a89023e221c49c8a91000a2a541d38bc70ef2077431f8513063a02441a688ef00e2154c49787d506f2271c46a86af10da1c742824005946e1de4402893904ca221c014869108b6276c4f9862b011a154c3ea884711a2007c232400380122a5c0018007110e10cc54c8973086a271c3bc86368007001454b80070012002c0018017151202f434d898d06a227c402987fd13f6006200bca89110e0804402895700ba02f45eb8019152a00fc25487dd127205a4544882b006e2fa40bd83a717721da416c8379108a245c4204005800e017c00580031512008c00d8a95000a0c0c254829f04de09541d3803f05b20c0417f82d704f2) (ReplayFast.packedGroup 3 0x1524030874d0afd00065448007152e000c00480bb110e02f43bc84b9178e002c0028a91009205bc2928437053a16e444e87df001a11441ea806100061524548852502de1de40048007092617ec57683a70dfa0fac00089c70d5e1bd4282809301de00ec1fe8b71016d003654a800d10ee0072006c9c70d5e2acc5f083fd04ca020c1864005800e00244028a970ef228dc2dc862b148a003c0048007152e28dc0018887178e02ec3da85b90c5629142a489390ef2124c576863f0026296c00a8a370f6a1de452d84cf001a18ac4028939110e271c3ea8349003e14140d886bb1372001200ac4ff0a3600344e380010faa)) (q (ReplayFast.packedGroup 2 0x1c00086270b7100060018005152e0024000843d003900160008a971522295c00180070012221c05d801117ae080449c8191003e29ea000c7790012001c54b88871512000c000849b000a000c24d8007001220143bc84b9152e221c5e387b50cca282c4828a9513b605e2002ca910cca26bc3148bcb02d2) (ReplayFast.packedGroup 0 0x2a3c5468a871526))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800000080000004640010000000000000a0086000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800000080000004640010000000000000a0086000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800000080000004640010000000000000a0086000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 85, 86, 91, 101, 103, 156, 170, 173, 174, 178, 207, 235, 250] 0x4000800000080000004640010000000000000a0086000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
