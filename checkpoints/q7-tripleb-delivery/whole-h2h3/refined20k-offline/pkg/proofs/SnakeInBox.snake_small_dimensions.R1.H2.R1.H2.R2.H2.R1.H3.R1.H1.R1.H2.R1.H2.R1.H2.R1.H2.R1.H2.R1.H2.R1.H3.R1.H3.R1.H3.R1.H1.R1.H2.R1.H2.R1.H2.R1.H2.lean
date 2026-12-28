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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107403f844f03490cc6546816f09720902197ca91149a1cd2196c1c10d5e1a9a18bc16f08790c5654c8a2514190c46548816304510c360e086af0d4d0c2e4708b3711bd0c1e0eb8a8c8603216459a885c85ff2894513834285f325bc4b881a285ef21a443181a685eb202c4f8885485e32a542c7886910510bae47482ea85df0e9c1c782ed864e0ca40ce42eb91da069a174ca910a4a0b9e04d821e85cb047c09081a485c7222444681a285a7026c5488a4d152d0b3e28a870e859b0b1c165c31f06360672163c2a904ad0b0e17e830303490b060db8a89011202340d28023005a046a15fcf2d1e7909461288d70857309446b742b384a235b2153c2511ad50a8e1288d6883d707ac644429d83d6321a14dc1eb19090a660f58c82852f07ac64041ff83fe31ea14ac1ff18f10a4e0ff8c76852307fc63a428f83fe31ca101c20318b90a361018c5a8517080c62c42898406315a143c20318a90a160058c4c850708545fa427b842a2fca13bc21517e109d610a8bee84db08045e94207840e2f0a132c2071781082e1058bb48437082c5d941f9974a086c0fc8b9684c7086c5c9425d950a1b1a12dca850bf9096654285aa813f2a0c04f425787420e3a12ac115151109466b280011acd092662f86bb18c109060e98a8c847f25cc4ba81a2844b06fc3774027952a0b5c01382de842f2f2c5e6820d8bca2a3a102c5f9152d080e62881c118a507fe6378c7102e305c454641f798be2b7463041eb98fa071463f41d18c3e2a4a082cc3d1876303c56b40f7984a03dc613400b801630dc6128c27039e002c1088215186e04145f28bf5180e002c10a8201186e041461c8c1d183e303c6018bf3044a2f8a0e7cbf915aa2fea082cc27184a2f6c5658bdc801708fc082821517ee08445f4820d17b2081c5e481eb03a207dc0ff8203039e002c79d8f3916b1002e0058b66839f073c5ba420384062dfa0ffc1ff171907de0fb8b9c83a307445d641eb840a2eea082c21504220804103820b181630345fc8bfb17ea2f945f38bdb17ba2f545e18bb5020a07e40f58b95172e2e445c280e7170504165d28b9f1742041410b423f842a08441008c211846303c1118c0717ea2f9c112cbd317962b1c5e64223981e2fe45688bfa8437086c5c081b11705086e0f58b84842f199c544421597d6070c5f64211840208345eb42018422085410081f903d62e9c5d48ba1172a2e5c5c88b8501ca2e0a10ac20b176d08461038bc4841b08341058205177108361038bc684172ebc0018bb0840f2ef40db8bbe840b07441008baa83a307dc0e88b9a83ef07fc0fb8b8a83ff080c0ff8b7c8407080c1028f391e6e2d5a102c00b16c9080e0e78b72840307440fc8b9883a307dc0e88b8883ef07fc0fb8b7a83ff07fc1008f371e6a2d52100c00b16c507fe0e78b7083f307440f58b8683a307dc0e88b7883ef07dc0fc8f351e662d4a0fcc00b16c107de0e78b6e83d707445bb81eb03ee3cc47978b4e83ef002c5ae41eb839e2daa0e8c1d103d63ccc7988b5083d7002c5af41d196da073e5418b68801729fc5ad400980122c5c00541cd80122c5400541cb80122c4c00541c980122c4400541c780122c24005400780122bbc0054005800a2ad400341c5800a2acc00341c3800a2ac40034003800a2abc003400180022ab400141c180022aac00141b780022aa400141b180022a9c00141a7950a2a0455041a5950629fc54f41a395022a1454e419d94fe2a0c54d419b801629f40044191801629e4004418f801629dc0044185801629c40044183801629bc004418194d2002a0bfca67001505f64fd800a82f71f9400341798f6a000a0bbc7b3000505d63d8800282e71ebc00141678f52002a0b0c7a70015057e370800682ab1b7400341538db2001a0a8c6d7000d053e36a8006829b1b4c00341478da2001a0a2c6cf000d050e3518002827b1a8400141278c16001a08ec609000d043e3028006821b1804003410b8b9e000a084c5cd0005041e2e580028207171c00341018b8a001a07fc5bf000d03f62de800681f316e400340f18b6e001a077c5b5000d03b62bd800281d715e400140e98aee000a073c575000503962b9800281c7001c2b8800481c3001c2b7800481bf001c2b6800481bb001c2b4800481b3001c2b3800481af000c2b2800081ab000c2b1800081a7000c2b0800081a3000c2af8000819f000c2ae8000819b154c00440cb8a620022062c4c9001102d61eb800881670a6c00240b185320012057c297000902b614a800481570a4400240a9851e0012053c28d00090296145800481470a24002409384ba0002043c25b000102160c280048107060c00240818302001203fc17f000901f60bd800480f705e4002407982ea001203ac173000901ce0aa800080e3054c000406f82a20002036c14f000101ae0a6800080d302d4002406781660012032c0b10009018e057800480c302b4002405f8156001202bc0a900090136053800480970294002404981460012023c085000101160408000808301f4000403180f20002017c075000900b60398004805301c4002402780de0012012c06b0009008e03480048043019c002401f80ca001200ec0290001006e0028023000d00660028021000d0056002801f000d004e002801d000d0046002801b000d003e0028019000d003600080130005) (q (ReplayFast.packedGroup 6 0x2a22088c111151113fe27f8a988b0719ec544430b86162a5a2acc1b70ba1116e33f8a8888ab1dc4549428b8ed62a4a13bc7671525082e0048558839f115422d8aa28087010c54a8596817f0a2c05f8c45020a30ec61e8c470d12309c6158c1504162fe40e88bfa817f160c13b8c27184a073c13b8c250b0602fc1058c1717fa09d4274821704ca086c29a8263171e2aec5c841cf981e30540e7820a817f2fe405f8bfa8b43389c2088e288b3f1da4549459d951e178c51286bb0e1d166e06480c703390fa6546816303c207721a9c3e90339008e017802306a5045e08b8a888b33271459d89bc8a6b14d45d1427784ee30ba1c0c3811e0116561c08efe8b0709dc6184217842e2f3a274c4e917bd15f64f489c48af7209c54a4579951e1d1438943059bae0c146ec45779a1e1d246884575951e1d0c35a8716828b2a3c54887430e2e051439d4573951e2a9429e87470e2515c671388ef1c5102ae54a82d701560b622b7c005034915b66a582231a9115ae68e8d1f1a1e34446818aed19f515a66eb886b1bb1159e39a8a908acb0e3456783968ac72a644dc8a0c85b70b6c54a45618c4e1d9a2afc7790ed115760b784448ab72a5416f8ab905b5155e13983428aab2a44113821f088a01341fe405d80ba16a4544455393aa132226bc2f709ae069a0edc1db151915361118795151a2a24260805b0481150e0b58a8c8a7b287c50d8aa48a77289c13984148a730e4c57d838c8a6f23ac4738aa4850b09bc227841884f709cc289841484db2a442fb832e849f12f40c6849284472a4c111824f1519088e3ce8a88842b2a5407e8101104508461f284990829080e0d8857c84032a543f989d3105907fe5478717165a1c4a0fbca8f144607ae359870e81ef2a4436087430e6d03d66eb830f1bb1002e0fb853703d607fc1038c6d040609ec136800b0402084410a8c4d1876313c5fc822301ea2fec61e8bcd0c6503d65e98be701ee2fec5fc8c3d18762f6c5ee80f50cbe2a2207bcbf517c62fcc6048c1d01ee30ca136c26d18060a140828c1884f70a14082827b183a30d40058c4e8a6f322c64a41f79952329c29b8c9703ed14de1038c69052a0a74146cc8b1925081e146853704ee30d4103827b183d14de6258277185e30946138c49187a2b6461d4277840e306c60c8223041707e45ff420783f209b460241f984ee14dc29c8207041614d40fc4539842e2f4229bc4e917c114d629a8a89173e16a45d04535973e01745d045339aae001c6ac45319b2200146c9452f9b3e14bc6cf82ad1b4114be54a87f71b410ee61dc8a891cc20f1c73143b99cc20ee473145299da210ec76945279e3a073478f42839e4a0024793427b84da302414184e904222f92136c27b0a4e085c136452789d22f8a28fca971b061f7c6c2421f843e2a4228ac3dd0665140e35c870e89ef05940f081da89e32a340f2804f060d13a65ed809d17b9139e61d8c3d0d361a5c0d341d79ba237946f38dd71bb2372c5808dc283a72a340e9807903ad13860d381c30349136e54c8a23142513662c586ee89af1f0c41644cf8e8a1d0c17b44bf90da12fa265c9d9137d13264e28b3d137d131e2ef8718898b1c5454744679d66119c75a44bf90e6069a25dc171013a1cc410f44b78fe6274c4e144b390d62a52257c80510160e3a22cceb308b23ad2256c31906260692119c233045a2a8a114c229152112ae2818a9889432a645248967141512564af89610345122e3f983a7152911fe34281a681632a5416f8027083a1054058807f0349029605281a488eb200c40481a288e702f4544405d80ba2a321fec44f08a206921fdc3fd07f60672235c3b9151111a643f8885034d119628983e50a11118e4ed89df04e60b5a230c779151d112675989a51d6910fe4e987fb137d10ee25589dd152910de0ae8360886b11440ae841a8473343c11c8d10885f1a7434f8aa48853176432a4427949a0cc454844258f021da2208c8fd11ee069a207c7fb12e626fa206c75315490e261c48a9488170bdc414440991ba2a5a203c96b12d2068a202c7fb1049100e6628cd8880317b439c411982322a221ffc3df076d0fce4718b2311c10f6e54681dd15c20c1a1ecc36b104d0f5e35886a687a721ec1e941c99dca072477343d587ca141a1e9c68712a5046e544824702350f4608d8a88822b2a245648114840b0e44581838c813b02741028a88879f37ec70643cb9cde071c73843bd9e0e0ef21d6c3ad15290f26582850487871cf454843bf87ca13fa0e5c1cb1e210ef60e58f0e8773252c54b43b78a26141a1b4c17906d10ebe3c08150875b210441c882682a31bac0a886e88753183c2e8439d925e24741c7438b868e2bd41a44389834e0bdc3f787b910510e0e75984531d690e0677d851b1df90df654a88251672208a1bcc8f91549072e78581cb1e190dde4ed87f313810dce450837281432a24321864b0cf5005e00b80a08217042c0d14373913e068a0eec1dd15190db608e8153034d0dae432886715490da60a181a286cf28f45238aa486c3106457a841a86bf2a5c4708b4511b50d6e68782311a210d4e0b784b903bd0d0642b8b3910a90cfe3b78a92867b1fcc4e0409d813a2a442fd8a96866f1e0419b433b8a022a6219cc7bd1049027e5488a970bf6027a19bc59113b61ba219ac1a705ee1f3c42e4333882a) (ReplayFast.packedGroup 6 0x1832127c49b049d1b7e0628aa281871b7c54840c18182030c0ce47078ef21dca381c1fd03f61b12360c6c10c1916de4f985b68e0327ac4e689c68d4f0bdc3a786a68dfb161c10146f58b12080a379c3e307c206721fcc97707f22a6216cc2d915e60b72373c1a705ee1f4442f46e38d6e181a370c7790ee5135e26b8a948dbf17b43a283c3165e180a36ec51b0a2616a21f3c2230bf50d4e1f383528db7099c2f246d98066030c0c5802a87ff0ffc54c46d783fa07ec0ce46d5952a00dc36646d384d617920b4c1690ba51b461fb83f503391b3e0f081e503491b3654a827309520b5a365c9db09911b2628985088aaf146c16583a10aad1b1e01a819500551b1615d82bd03391ac64b1896503451a9e1b5874b05ed1a964b186a38faa1802153ce831cae0a9a350ce2d1c811a7e7008e1c8cc3380470b46439bba37ca318cdb31b8d14ce6d98dcc8a5f14cc297462f9a2a34a2316cd151a5d189e2f98cfe8adb33a467f455f99d23412298c55f19b1147e64e8cb6850f0a1c65842a3993a32c2148c2650ada377a132c2650a623722132c51f04ca0a441518d7a8a3f147c6da42658c4e09943218d408c4f188c3188d2a8c47187c3178d168c3f17cc3168d008be717cc3138cea8be7157c3118cda8abf0a5c30f8cc6852f0a1c14b8cb2850f0a3c1438c9e89c32a4c2af43d3924a071c1e943a9863221c443c831309c106de45085d7036e17cc1d441cd8f12073449389e7146229922d9c94d0b6517fe4fc86cc8a532974455452794ba1b2a1e6ca5d0bfd0e065308a3682970f340a541f983f2198210dc1f91856086c2948c42851f07e41478527185907260e483808cbb072432e46498c92197234eceb11d811a567578ec08d273ac475f46919d5e3afa347ce8b1d3d1a367458e9c8d17393415c46879c4a38ea33fce231c7519f67128e388cf7388c71c46799bf6383a33bcdd31bd119ce6ea8de88cdf37546f5466d853636fa128cd3504a119ae69b82508cd3343469046679a163482332cd0d1a45002e0058cd28cc7002c668466198560a3a0fcc66103f23002330cbfd182d0a0e78a8282853b3c4c14142959e2a3c62146cf131e3102fe05f8cba84c702fc65c400b817e002c65e420784c6328205fc661051a0a7414a80bf040e31aa330c2631949197e1318ca285073c5c14141cb9e12072a1c0cef90701197677b83808b2b3bd42ca464b9de616520e4cecf0391192676681c88a6b3b2c29a44e99d9214d21e5cec509d10ae672f82b88567397415943b99cb60f2c1dc8e6887970f2c73b456d9b8a14c628f8db08537360414d42999afe0a62149cd7d052514be6bc82908a3f0a8c29785311aee147c6c345318a623652297c52f1b4509466a382508513351414442759a8609d2299cd3f04c90a8e32182a30a6634f42b68d4c8a6714cc6ad46439a4e18c6689862f99fa18b6673862799ae188e661861f995e0a5e1438c9a851f310410d42878a52187c14b828f18c630fc143461f99163232294cc290a4f2ff460942179722085a15fcb8f042d0a0e15f82830a4e3c8a141c2831e550afe15f85290a4e3c82294c2831e5107260e48ee30a523b620e4c1c91dd914d629a8ee10a523b5a29ac1c91dd513a62748edf0a523b52274c1c91dd10ae615c83b91cd90ae61e58e7a85670acc1dc8e6a85670f2c73c42a7854e0ee473342a7879639d214dc29b054e147c6c742a78a62367214dc52f1b550a6614c829b0a3e363214dc5311b350a662978da885270a4c14c851f1b150a662988d98852714bc6d3429185220a4c28f8d88852714c46cb42918a5e3692128c251052215b46aa42918a66358a144c2b9051215b46a942898a66358213ac2b304ea15b46a842758a66357a132c2a704ca15b46a742658a663572131c263053602fc633829284c7322c648421b84360a64148828918c9086e6458c8e842f09d4274821704ca086c131853485bf259435985ca84bf251c54b40a580022a5416f8027014a097a235c1cd14c90cf64ed833c878f288c51382730839055e0ab83c708d5055e47f8392817307041f1815902ad02260db80b9013602222b0c561152514ee511853a87ab2a6428983d487af07041eb443788a210da30cc939128e251423983948013002453544298c2e10a230aca49149a293c18b8a908c2315244e0460f84461e82282ca8f0e2e2c8438a4187838a11440b281e102ba061a280ca990a0a2c1c2804115822a046205bc1c3016d13f627e8a988a0f141c54c460d8e762a42305c737152118263898a8e8c0f1c4454746058e2e2a3a301c7391521001e00387ac8c0300043db45fd800a1fb22a8c1cd0aa117ee3b68a928bf31da454945ef838618322f5c8e1152d17a646d8a968bcf238c54b425b813a096a12ec17104b91796000825e8bbb071c4a945db905a2a522eac82b1529174e0e081568ba306dc04442d785ae2a52015c1b1005507660ec8a8c85ab0b5454a45cf838a061a0eac1d5151901de00180768b9b05c454286c48b970704353422184422a42129c00704a5089e1138a908b930b7c54a42dd85ba2a5216cc2d91529171e4118a948b8b209454a45c3839a29922e0c829152916fe46f8a968b7b236454b45bb941e2a622dcca13153116de0048a6a8b6b282c54c45af8ede2a4a2d5c70f151d16a65088a988b2f283454c41138226))) (q (ReplayFast.packedGroup 6 0x24ae11f8920924f105c20e86bb08761ba2490ca2511a9247e3f281a287d70fac1f6819c87330f041cc47e581a6033c3f241199512045c55f81188c47188c346491b9b5e36da019c0bb031600ca48bca89022e2b041e8487b9c620ee643d8e450771244e3c085f88d1332fc0fa8cc0825b04b43448a889223389c1ae8e28921f30f461d812d10362a223b0ce1f0ec20aca350c569152918ae6eb8b011bb10a9e35082a68c5318ac3148406921b25ac4de42f58fba0bd23fbca9304ee2c9c2d742ad8bea1c320a0c2ad0fee2a5209dc737027605041fe490b815e0692483ca9119f215dc481cd031a31205e2c888168ea313a4439875089ef3aec274435b89ee2a3211cc23906b62a8a05bc2e5016d240621e80a90889227654787870ae9226644c889d034515362a1854c806b00d416b41cf824604940e782e48ad7347c2b58cf91a0523fe2c2820288bf117c55148f99a1e1d7c68848e39c6a3aec7248eab056623864398e9891bf2bc41a3416d82da110246ec4b90879236e25c844491b30444566811291af02742de415b951e056c3bc85aa91ab293450b48cf86962b141a248cd884a2a4a45bc8b71525232e3ca856680a3014408a48bd8ef62a3a45cc77b0bc6195245bc7790bf122d65128a16915f2a5413980b08fb31f6430048ad9446285a455ca8d03b22afc0ed48a793b62722452c4f1151122561238240883f0574228841e82eb095402581108217152416340ed81da05d408546839b8637846f185691b5e18c223fc68308fd224e13982fe91232a54139849905ad221609181251545220e05981a490ff1ae44ea86e8877f2a6428983be8fd33a84348864903963aac75d84e90c960ef43f447eb85961d5a39cc1c5034d01e621e844700f21ce23b8c1d108a91cf6492892d15491cee13c880b0c011a2e549861d0b3d0afe15f87708cbf0afc39d46238fd61a2a153c73d0fd60a9a1e5c2bf07950ee63f583b88493092432f452f8ede14ba149c76f0525085e12482170c4634ba14cc76f053119b63b7866c84c7092413142078492081a05fc249017d0996124876f042e0992313c249042e189a30fc249042e187a148c21704921dbc1488df2850f085c124828690fb085c12486231a5114c612482170a610a5e1248217052d0a3e1248217051d04161248217020917ce12482170be63412324c2bf0c91072615f81c88cbb0afc32e4535857e14d2274c2bf09d11a3e39e868e8d1b1cf434642b38fd60aca15cc7eb1c9e0ae243dc73d1d0d21ce39e8e8890df185c30d81a2896b24b42e1424b8a5612d41e2824b0a8e082a436c6170c3608fa430c1a507fa09c420b485982de089a424c56b19c633b23afc7630ebe069a421c4911d8520ee54788378e8a07fa416c4b902d60902415c1d515ce0772414cdd707523762413c2a505560672412ca99149a16d2411ca97149a20862f88408903f0e941c5481b987a1a2461d48198b0a205e3c386e8902b085c1248cad0a61204e49c890e901f05bc0ed4305860a372c6d68db68df732fc37d480d8396192c1de87e890171fbc3fa81a28ff31fcc4e147e78ef22a3a331c25f12720812005c2490cc61fe465587ed0fce002a3fcc26300151fb63d58c968e7b39f41fc8e7e8493092454742bf8e7a2a3210bc2170b260afa3f5ce531ca20eca3f4cf1b05051f9e10380be8987130c25c89c0820f0e941cc40e7820e039c0d147e58346101c361830c8e231c4454847e3949a296c28340ff83461abc07f4033806600aa3f0ca99149a16a2371c7d3163e1b8a3edca890d0617b42c147d78972124a371ca8f0e861b8a3e9ca8f0e861adc262446b93ae11aa3e6c26b0f9505ee2bd817b0b89054e2d581530c111f2e14085e4876724bc1d98a948f8f02cc1ae81a48f8b2a5417b81a70f8a176a184c3090349025e29285088117025c0454009948e00223e1c3831d751eee3dd86008f6f3a9c75c47b5997e07cc66047b382e21832303ccad0545100628c855084372a3c3038b2b0c1107e654882f7099e1002082c1f9020a086a3d8c04106851ebe6db8dca8f5b32fc37b8cc08f5732fc0f48cc08883110457b84448ddb1ad437b86ec8f530a3414e47a799ca33b2394c8690e511e864b9879a8f3f180c0a68566801327cc004479d93b626fa3cdc7bd0c011e662618a8c845f0884222844d07fa112c1178aa28f1f0adc158819c816f026405b478990b22ccc42d47858b4a21623bfcdfd1c091df602781d48ee33a841c186911d563aec39d476f9ae609e46ba470f8e1e2a5a3b6c3fd08851cde22687368d531aa42e5426d949a17dc136814d0c051da63a087688d832a443a186c08ed7172c0d147698e8e2a923b3ce1f1c69022e04585d08ec338d4724475d87822a2236cc0590db11c3e38782eb0b7d1d6617b81a70f9e217a387ca97164617c43874757874a0e3a07fc6e901fe1bb23aac9cf13b22a923a8ce990e9f3aac75d4565878215923a5c7dd13e2217a39fc35703491cf676d84c31db91cee32484e90396192c14683bd05391ce60e781a48e6f112c55147358e8a069a399c39315fa0e3a398cced1a051ca654a858f0e2d1c8e4ed857a8e2f276c38ac57b16621702100ca9505ee069c3e282008e27112c25884448e231d142f886028e1f2a5c17581a70f9e179a386c5d70ab11c2e2c7857b02061baa384c15f029e) (q (ReplayFast.packedGroup 6 0x17aa2c1ca89128a17dc2c148a78fe6229a534c59113b6054220cc41d0832146c5344821952e23b44104a3f947e2a9253ec6b90b5529c62f181eb946607aa2acc5f50ab11f06309861d14e11a8e3e086a28ccb1a44470866494d708540d247db93a61fcc4e447d1910e1f42332ceab1d2a3aec75386651019116e07080df08fe116c58e87da89af1c542c684d694bb070c0d349bb9376165a32cca5114d61962373c6e7034d296e43881a68a172a64285851d0a0d192e32583bc9423142c2878aa284a3296c52e82508fd329743f4481599aa284440a42bf94ba0afa32fca5d0cbd190e52d8642842f284466a82168cf3296c33c43cf94b60f3a313ca1119aa189a30fca1119aa187a143ca11050d21f65088cd510f914c65088cd50a610a5e5088296820b2844082440399aa100a2f9ccd5142217ca005ccd50016338467b41cb94ba072a1deca5d077929ee52d8df694f3335466f4a7799aa337248cca5b1bf11f4640289188dcf1f443738b1d10b500de0ff803694eb01743c44421883a10842834a739532141c57584fe94e32a241e0838c94df0e3c1cbcad3072d1cd63a1873494db02640894a6b87660b5a4d3c1590ba500de30485050a36269a015c037005529a635d85aa8487090c094895094cf166c1c649199232187440942918c3a1dca132ccd514b62844132864314be0a42406ca5d0cba2032532cd1b19ca15b2531ccd514220a1c20187ed0a6118b63168274805b019c016890a94c32a5425482d494bf18ac6e14a5d9e06258c7824a5b9bda0c846f7456b9a1215aa52cca8907fa05d41dd83c50e6d294e54c89670b71294632c8b190cb5293e0e886130eba081210ac749046e2a42080ca95042a040459d85d486db16ac1b68608949705640b44849952233ec6838848948b2a64289831d09fd0efe54c8549063a0efa014c029034929061d38a148ea338d43a8480791c23aaa400c801100e068a01ac3b1006928de1d88a36842309cc1084a3d8c6218be317852e947709cc289841c947309cc2e44a3780760b8251ac273082528b668782351a21289e1ca8aff072528861e080bd072128561e080bd0729284e3b7889b07420e52147c28f14232fe40e88bfa935333bc68189a8941f25946e74a0d8a260f941df8aeb0a0d1d464a3875094170e9405e839290371fec3ff81a2851f0a3c082881b184d0b6e0c9819505d90096012802d05b527fe0d28271066527f6549877b0b3d27ee6eb84ad1bb127e613a8d191a5927de6eb845f1bb1020604081a493030f7c13d497182ba114420949318af224c2144c1590829018e1a18063069509d64c0827484a3260432a8d0904a234743368d310cee0a241e789650cf6373c3118de50d2237e44b8865e8a5f260429749f593020a22335c9810cd527be4c0825084cb2604132429193020a424f4ca4d0b69279e0ce81590de60ff41b040c98fe62a5418e83a1095d00ae064805500551446288855093c71b0c0b888dd1519277e54c8a25111616ea4eec6130ef61dca4e8c961125d1e9e68e856b0aee1e9a4e6c9610aa525ee21d897b07f210523afc75f151d272e54b8a570bea25e24d8ccbf0dfe3302474ca970f9e23a41f949af9bae21e46ec49a99a36338c2b640f59bae376407a8308934f105435dc6bb151d269600281a6934701fc20e49a18f3227c418b499f8132245a234cdd708d237624ccc6c30b952656260831693272a643b785b4930f146c28985b8930b1d1c30549819a761e2c69c40bf817e32b465a487f8c361bf23b5c6b10ed518962a484d1863a1d5a1a4c6131511029e28d84d10b71028e05180a7069102b605980ad069109f613e85e48c431de443f43178a4a0c5a2ecc6210c4a068a0f3c1e703c62a8a2acc5d90ab125f65528747145618224bcca970b7a2cfc2f44977951e289410d4027952a0e841398026803f007c01481d492e3382475d896f9c3e3aac71a894711c124c60a981a691e71e54309877291471dbc163437991e60de23efc7df152d21ce3ee8a968edf228c54b4669821e24c2332ceb90a69195e3ca82768cab19a43328d0f1a22341c67d8aed19f1043e32b810f0ca91a3e3108625047d1a360e885f8845f08bc54842b985721a3a149c2b90d1909d613a829284c7098c66640bf817e333a347c8730d1d0a6e4398e9a85330a643b7829b1b8125b614c8dbc92cb0a646dd42b39c960aca112c5930449258e54b8a5b0a5a2a423c5c78b151d02de00c80b68aaf28942ab47cd85620c6c3e648c592522312490c88b124120b60c9882c8dc71b8c547426d84da2a424adc3e10f991e863fd87a092b3126421d84c88d4b227c35246c7855e1b1a1dbc967153225b41db455d8a4a15723f2c51b14691ce606b87e480670154019445f90e212b443c873888b33acc75a845908bd20ae4158a8c8013250c00447158e2a2a524a9c6af0b950b6616c8a948df71bec660451f8492147a4a8ca890132045a0bdc9db02f5253e51285a8929b29342d448c58bc623124a5c58d0ba923163e48a331189252635785aa87e70fcc54b49479c920aca18aca9912ea0c524a0c3f912ce13fa225c4a30896107249ec93d153124fe54a89db0b221712369c6d3033924f64458a250fc124ee54b888b149a16fa495c88b125524ce2c8859305ad24c60bd81a68b0b161443f492f8d66172a2e1ca310b85) (ReplayFast.packedGroup 6 0x2dec5ac47b79d420e0c3db4b7b951e1de425e8b7b15e6124c16d87c10bf12dee1278a8f04f22a544ed88170d5e2a5449485910ef22d94214868d0e652d9e0ca8b6680f701ec04188aa96f305c41204b778ef216ba5baca91048e2dba5b9c6070fda2aea5b8c7910b5d159615a856496df2a44292816f043d2166548852510b12db63bc85f896d733b4481c9031555181e28f860714ed267e544811f133d2da60b2845108812c365448195032606742cd8b0c94cf0f045334b67832606725b2ca950b22276c40d85c496c7257446a4b618ef22ca25afc88b152d157e6718ced0abe2a3a5a6c5a9169a165a5aeca89023e2542594c5f9165216ba5adc3a7104e18625acc77b16af18742fc4b2d965a2a3a5aacd1913e91f2e51986b30f9627420c3c18703490e5e0828c270f410b4659082c905a20e5a590c2c905a20e3a3b5c96516411ab635e86ad0ed52d4e06e86b705392d464e987f3138522e630d88b8826704cc0d24b4f8c26292a5a3c7910c192d0e2fb860296732ce45474b419bca19e259ec62f0aee2a3a313ca8f0c4e2cf259fc5691b5d2cf62bb862e92f725ec4de4b3b9b8615a454f4b33874e29ba234c86f14950e7e1cf83bb072503d607a81c308d1241e676890689af2a543f984d6962f0b2c58b46bf85621afa141cdcb155d072e0e582828b7f16fc599840885231dec148415382a62a3a59cc5e30ef600da59bc51b144a29ca569c62d15a6085a159ce3105650e6605e8398966b25b46e74b319c660aca044c1fd0111054e2f1877b02a52c8e11e851087872c8c1e14b2f987a10bc61d47358e6a1412596c5e30ef616aa2afc55f13510a7639a8718851b0a3414e4a3d880628f2345ca930ef61a2a51ec56d14792cae4838aaa964f1aec2e548b99252161c45c4b0f9666208227fcb0f09fd29c6547877b14e11a8e4af86a2964b04141514b219b9e2c7e6f28a78963b38443304b1b863a2c5e1d08a6e962b290c4724b1392c21ab435e85ca94f72adc53d89af0c6223e43174b119b5a2b5a03bc7d500ed2bb67108e3495b31e24077871495af14cc2b48ab6877b3ae41de4ac1952200ac0ce82e983fa0ba22dbca550b6d27be08f812302422bb2174ca91048e0ba20f5c1eb15b91f2e38d87188ab3185c2ac46bf864e1f2a22dc45b151119ae4b586be853319ac14c491993de0a62336c66b0cd90a564f7866c8397072c14a428d83960a3233cc9190cf12aa648c8e0a94f32464704426384c629e205fc0bf14f127d669989f494ef332c53b49278aa2249a26bc4d71529293e56c8a928f8307443e04a4b95ae2a4a506c9f115511a8e44486a2912f18745274035806a2a52416ca0d153102de00a80b68e77035406b873a8f9b0f740c6849b0fad1e865608a9287570fb452541018a7e0eaa07ec0fd0201089635d822487c30f843e6478d905a2a3203bc8970f4100e601c812103ca013c03b452f8f1a14ba3a8ce1f0ea1275e20389d694170c745054915922a204a028ca8902420142399c31d074a1cca465ca910bee232a440c8810bb92c3604d811096132bf4015c2ab005507ae0f58a8e960b07ec0fe88268f471e8c3074a6d831606240ce487d90fa14ba520c29f074e29045838a208057062c015446f88de3aca096ca89025a29b2581c80513792c066928aaa95fb0ca457e4227843e01341134afd85da0fac5254afb9a3218b2121c24315112b9e18e8ae093532b9c4d44af99c6209d67088e1a84af0c7412b4217842e09d22e3c5d51676171a57bca910d86182a4ebc81b153a068a2e1c92913ae170a462c2eb11892bd6201855e8f1b338c43e45c38f1a170a578c5af165217e253dcde314f52b06309879515812bbe11185ae857f238415f47938e6e1e4a576c12507be28441994ae795a63462570c3a107292b7e4eb878d09692b1633d8e1f15891ea60e587a895b70e8c2004793942215422cacc3d026630ea1dec1c90796072c2ca8295077a0a0a2a8c41d15b6105a287c79308a90eae253850f075608f42a84add8ef621bc2fc4ad98c3a2b5e3bd845495ab101c2cc497d92fa2a3a569c57719f529ae6878d11046b08d45354a4b8312292a568c24702212b3e4028ab8959b013c12a4acb85363aaa12cc05d04b1296e6eb88751bb11a0e6eb8dd9135e296a315ca7b0c561a0a564cdcb156d2b1e0e88276827f04fc09d4ac59c6a188c4a388e10fd12b0e69889f495831dec2fd4abd892a2712017c02f12152aee6648a76957327045a389bc956f378453d4ab59c0a386a26bc92909ad11be2378eb49567100c677497b92f627022f6c4030ad9116e2f6845a8f531ea41e58ab18b2a0ef251eca3d0c852abe6f08a7b1c0929966778a64955b001427346c791c23bc43634a6599f2241c6818a64955734b413a474f880633bc68146c79d563aec274880c85bb2a542e48abd05b911c634888e10e9e197a237c46f08e2069226bc2f709ad17662c6857a896f25544f884b68177015405d86c68b4f17640d185a704052aa64b388a68d7f1aac35f85ca949707ec5254aa78d6a1412036c06d082928c63bc8a8e945728c45158aa49543259c52488b4953f18c43214a9d8f7a1f62073c6e901ce16aa54dc0e9080d2a2e07781a6950f2a541d382d691b323645444a85953228942cb4a8395320c745064503951e28cc2814a819a1e08546884a7f84be)))) (q (q (ReplayFast.packedGroup 6 0x2a340c6822309721e5454484f10f221e5c0a082bb057a12241548a9513a61f6c58c8bd713e227ac2cd819d0e7a28642dc80ad152a070c04a85d109ba0d0c371840a815b2eac0568a8f02e21dec497886f0bf1136e53785490b72146c50c834317a609cc54a446b92ba3b0c54987f70f2a2a245ec889b11162d143b78bdd12ba3b0c5468a931142227c3fb82230f2a2a2444d8b450fe62f5c23582a900562c5c2a484db151d11ae54987f70fe625743ed89eb08d6274c3c88797168a161c35682010be20de45ef89eb06f217c41af8935106a2a942bd87530c8e19342f74bdf8bf217a41bc85f1126a20d4552857b0ea618d431d85ee97bb2a541d082a914de15242dc851b04e60d0a205c2790815161e30d86fd0b0e0eb25edc49b1d851ab6450889f0d5a0dca5ecc89f041a2a4c3fb88cd0f022e0c4368bce97af07043c681a310de017437e405f95261fdc3ca8a8904463b0c02f808d00922a3c3bd85f903a221bc43683d10232070402a86c5033a1f344c3826b06ca018a5eacec3151a063425c8a930fee088c1ad8795151213c41068a8f0ef617e4437886d03ee0f744c389fe97a71f6c4f5873c97a321bc436863f179f2a3c357830d0e361812545cec308f211dc3ab40ad815a028c22149d1874a023c1a1485f952a3b0c2e589d10d761aac1b082f7130e114c42f885d082a26cc13c85c10bfa2a2a354c6bd0d51080654a82f70fe617641004bcd963217022bcc5df0af1129e0f284a68fff1ffc43f4bcb8b72136c28d89fe969f09ac20b4253969e2a4a094c2450252094a5e4ca930ef62ca2141cdb705062ee2010c1db004209025a5cb4b13812f1e5bc8ae595ca07525e2ca9714ae17c44bc40e58f12039438a4bc383a218741ca4bc1874a28525a4cb49153100be031802f06952d264a68b49104916ee51185ba977f0d9c54b4bbd811e02225ddc9f10c2128e654a849914712ee671086870c461a4432481cb0c9613a45dbcebb1d5623844a38bb584ea38da5d9c51b144629ca5d8c2230fed09f647a88fb154905b6292816c80530b940e78028825b04b40d2426184c209f25d7c5f31555235e46b83d0975b091c4cf4237846e22ba087c10f05ed2eae54686cf034a0594455422b82de091c1154ba980ba21525d3c49b05112e9651186b1142d17ee03180b0842b2a4c3ba87910bf504ce0998a98816f085405b4ba3876a10025a5cb4b137d237e46f834496e709245468cad196a2dca5cfcced109234243d34b898092015c1a24a7d951e1e1c53e4805927220143ee8854935307bc546438d83a20e321a6c2730699169e23a85a6810705944558083088517ce1478249196a2aec67785f313522a3a5becebb16f713a44064b5f8b2227943784399874a0e6259dca8d03b62404367426d95221e54136494b90d2252a569c61f15a521f667d887c95a32a2404d8ad0943b0f141dd81e68e9b1d3435348919b5a2cea3daccbf19822a343da8b888ce3027433881108e131dec547407580ea01f4455468f8ef62a3a2adca9507422242253c1f30dd511ae3c18a1d08d5100625384008a5b0c744c9450395120ff439b804f048a04bc12a433b856a225a17ecea11d2e3a9c75e8b7c804b0ad401241338a4a0cea012cb7b15322a3c01283f9150a222c54b402596f62a64547802516be04ca012ca8f0ef200942fc412d87fa00a613f8446804b2a3c3bc802903a20bf430985e31512016c1e080250c262a241e081d116f62a3c25e812d152d00962968a9509322bbc5c0802500960ff428184188a5b24a42c88652825b2a2402d8a99144a222c4a6894f1522258c0b78247022a2da4480812c85fb0744547802905fa0744547877916f62a6425e8ba3152205bc54b888b129e14b430a8b691202236c3ef82810ab62dec54c8a8f152e222c3478a848ab72a2402d824705ca267c08a811b07fa1c2412f809d0136000c1af8b6705d6276c5cd42fd952a12642ad82fd16c22a245bd8a8f0ef20f045cf8aef129e0b944b18b6897472dec54c8a8f144a2e7c4a68a96974308fc45349158fe224523dec8e107723aac74a8ebb16f905de2c886ea82872a54494859102861ef40bb41438f0221bc0a186e882ef05dc2e24b9f96f62d7c54c4565876629ba187c5490ac90c26187830893af0b8c4eb49a3934610525cec2f913312e6e376830697331ad414e4b7b8a921e0418e8b7a95df2a2402d8aef04a90f6654a87f307b12d5e3c08b56972f18742124b7984462de2169c2d3043d2e56126820a85f709fc17e82fa8e13063436781de82bf057c1e18708818303041c74b938f5a26c40d3470b8e162a525c8c7910a6d2e3e37681d490432a5c52b8820971b1ad439a4b4d83860ff240cc819034504ce54c8a25169904b6544812d02652e1e494859106f92e0e3c08b8a96f71f042fc4b0d949a109c1238a90929b253454c426f82de236a014cb7b15322a5c445802907f22a145474029970e09a4137878117062dec54b80290f022ca2014ca991116128454c888b02de00a45128a8e805316a42968b690bf22a24123805b097a07441e08b0d04aa05d401481de971721bc2fc4b8983de0692173c24705cd253e4a78a98970f2a54494859104f2276c1be4b8582de110a5c1ca8f16f62a5c49e8a9097032bbc0884b7b856a0f942a48b7a96ff091c1984b7d901a1edc29a4b7b951e) (q (ReplayFast.packedGroup 6 0x88c3fb41b5836a2a447618a8d031a0cc402e8987047e1ffa0dac1b512ba288c2dc854907de025c38187cc836b2a447618a8d031a0cc402e81e103ca1fcc24d83dd13fe070c0da89f10f120bdc33581a30ffd06d654681e51d86126c0f083dd13fe2a440c6833103c6082c295852117ae0184031826b04ee2a34295852100c2150420081b484ef079c1a8838b011a067402a8bc91511082e1ee84b9088a01a4024838b049a151c3e68363041501861d1839b03cd01260308049044101a60348057044109361d1839b0e6d091612f894508e6289a0ecc2710aa1075e7618a8d031a05bc25c88ab15122d8207dc2230b5d032e71489110e7d03163e7834110ae21c42e4407f80fe2a245498a8f16c101fe44d8ec30552222c1d08b450ede227c5378549090e11dc240848f15262a3c3bd87f70bf2088c436886f0b72146c1e3853b0d7601fc13985cb0696018c0b880b300420692056ca230b71020e106809107fa106202fca8d015a1f74549805f0d1a22f202fc05f1b5e2a4c0ec8795015a1f7c761889b152a0aa43b7888b07422a2453781d7119238a47088e3d113e284c0418171066a25d41868a8e81072a4c3ca8a890782370c1dd8d25184e041412480bf00162dcc6798655052a3b0c24784b9090e020c2a48eef0a82151c6568ea11bfa076c12088dd0886031407d80cb1876079c5518c9703e20a8c660840319de34243d38ac312ca373c33783cf0cf60cd446689750d5220a46f28a791c3e38d44a382b9048a1e045e84245981e2ebc6db8dcb156e381470d8e3107720a6c755869d05fa0a9c33086430c622a3c313830d0e5633e20ecca930b5e11820ebc89b1d86017c54a82a9074202b446987df0ede088c54681d714de09341228abf048e15042438481091e1f741978ac702e2284c46e844303b20eec06586de83af2a245498b290fcd017e05688a10ede227c0eb805e8427099c1a141d78fbe3b0c54981d703a22a2413b80c704461fcc5eb859b0d8a0fc413585e483af2a4c0e8865680bf017c549413b8af22a3a02fc13b113e017c3c585f90b5e11ac437405f913e228409d878b1d86226c229888b0ede2d1405688f3151223247148e111c7a075c76184530936227c445876f168a2a3402f8bd483af17e42d78223151a06343ee8569097213c4109840b03ae303c5e8440b913e3b0c54685af044623cc4458b450bf221b44c3886f1512126c1ee8437031a12e427889ff0912370c3b7840b1b5a070430d87cd0d8a120c6078bd082772a4c09d895d015a1fdc3ed88470ffe0dcc235ca8f0ef608765478a2305be1acc38d84c4827711ac09d8c0f1d86114c24d80ad119238a4708889b1c7a222c4508b450ede227c54987f7151a088c0c687dd0ad21fcc5eb83dd0972084c0eb82c70fae36b415a86c51b86120c3ff805d15b60872241c0ad1d86226c3ef889f11422a4c54687f70f2a2a243ee83831d423a3471e88c91c5238444458dfd1a4a0a3c5b98249017e33cc67c8d070f4e2b0c4b28dcf1bca29e470f8e35128e23847558ebb0016195414c8673079e19ec311869107ba126c21b8c27195a2d143b78373047e261c4ff890f00be025453185d114ca2aac6db8dcb156e381470d8e3107723a543db8535101a3bbc2758a8f13c60c320ebc28f15262dcc12480bf19e633e468387a7001619546928ac305323b0c54684b907ba126c21b83831d421fdc3ca8c27151206346568e8d1bfa15042a48eef043a017402d87ff1b8608fc33b8987079e27fc33d890f00be188c531840b0d2229946d68aab12ca36dc0eb8dcb14f22adc70f8e051c6a386c4a38e310f79087654987f70f2a088c546830716f2078c52c83610d761a3c2fc886f10da172a109ca930fee1e545448ec3151a063411187df07ba12e4198816f0fba1fcc02a88dd170a2f5c109821d07fa017c2e886c50da511ae2298ec308d60634546446b88a611ac76184db09061f3454644db88a604fa029c053060d04fe549813f0fed11ae7618481091e2a4c3fb813f84461e54452413b913e2a3c54987790bf20cfc5e84139827604fc09c83fc88a7276c44f8335022e2a3a19acb831525045e3578816815b227c54980ad1706045c54988cd10da07445ec889b11162d143b78ec30742042c2dc851b04e60d0a08bca95066e1abc54740ad97b22d143b7888b08162a54445876f168a2a4c5ec840b015a21b42fc877b151d02b654988a1113e1fdc3ca8a8d11163b0c05683dd031a12e4111835b151213c45ed8b45130e27fc0e1889b0fe61dbc5ec846b151e1dec2fc81d110de122408b81c3130e1fcc76183dd031a12e412f83350d7a15cc5bc433590be0d7426d8346822f05d402e833504f20d145c48067022d0cd6547894b0bfa1aec355836105ee0cd40d384530b0d17f62e586bd0e360bdc302863b0ba9102e1d0840a8b0f231c2fe457385ee017442e44db86c60d943e6448995120f0402d817488d73b0c1ee8a930fee2a340c684b904460d6c3ca8a8909e21e443cb83b30716102c54a87f3124a24b45eb846b130e0d0c4ff826b00ce015c2cd8709144e245c1e885f904be017431e885513d615ca235ca9310da17e43bd8a8e88172a4c1398343130e2a3c43685f90ef102b6761889b1526228444f87f70f2a2a245ec87910f2e222c5a2876f12ba11ac1d984db076625747618a930fee) (ReplayFast.packedGroup 6 0x28c613c85c4943329345a142d392c6293416949e3874e0a7c510440593a61efc20249dd92c613942da49d78c8a17124d6ca8f145e1f4a086c10d04b507d654883c30f2e2e42054c1f501950136546855d062e02a4026483b9076389a339c27f089e044a337c66f0ce6297c6e749ab99c62e7a4d4c3f113ad0a8e14782a28d4f0c7447646818bee2514340440d8ef6178c5198518830b219c4328185081a1a9a3e2c7c51529176654a8743099e17624d3c2bb057a1d4a4a5c7f30eb1236602d83c111b11f1617b85d98bb21f124a4c31d07fd2256546816f112924ee67d8ce31a4a2daa49bcb1b15291d4e58086d70ea5245e65a8aba922b209c1d380c0920f349456148f38f2e1da2476c78f1781006600c801b0026144c31048e59512073c08c48dd8a262a644b3862c82f72a542c8817a8ffb2a4c3ca84548cd32a543fe866891a7381447e87f48cd32a544ed86689193341c68e48c7935626b4552417793b605da462cdc30ad22b22334ca95123a1644534870b0cd11e164d887848feb27dc55b447f88fe1fd242cc9d513891b564b185bc8103169436a404d952205bc010885916de0134040465b8cb62a623fac77b0fe922f60d187bf0bb51b663bd86d88f3f2a443ca85f70f3d22a6546805b151a05ac2608240914b0834302477f8ae21dfa1e4ca990a4a0f22444c81b137d221e02e8799048121ce35c86f090bf338c2bc47098e122a6241dc27d1c51205e23a868e814f258c053480f82ba104a406ca2d0ade23e219cc92906711fd62ef8a508fcf243c3d68aad0f69196624c87d68c5b146c28984608c0f2a541d8803f0d99164e2c9865880a72a340f280528ac30be432d455f8b221ba210bc81519c615b414786070abe2a3c3168217150223e400287b488bb252454744578446091c2b08a88839f073c22b845d11090c4e435831315291f6e5cb8a928f831aec13d47bd884a2a4a32bcdcb156e195c6ec4473950211ca3cdceab0d262df227eca8d032a015427e423d8a8208f2364c31d0d911b9e5c38a9488e715dc47c8a91000628b40d241f992d211ca061c0c30d8207e4373478b952628c421e404b8096019603282208f0b1eb452e87b48ea72a3c67189068e13257438445bf8b7e2a5a3a6c5a10006032a20ccb8b152502060408165034909c6138844f08311ac63588a988e7f1c4417b473585c62312358c6b10e13288c23045d1811a02542e84353857a0aec1a986c48dff10dc0ec46fd8a36144c4a646df93d627cc3b4435382d60d4a36ec9630db900ce15e803287370eec1cd8a268db32a3c2ef883a8dab21a41804353833a0d4c4d345b98a3613542dc46d390d21e1235fca8d0316091c02a83e88d5b0c742a48bb28d572a6428983df02651aa621d84991695080e2d182028d47202c3cd469d865e20a232fce051c421a1c3118691176e197a347c96713e226f2338c96713e226f232dca490b69195e55b8a7b10e2375a1bcc5f106f22392326c3b90c872c747194631952e17c44768a4d11162c3c49d44ff90061a8a255ca9909fe12aa310c3df03b306941fe81d88c1b08fc3ce41df848e016c0ef45fd893610da2f9ca950552009a2f2ca8d0972203a2edca95179a176a2adca950552156a2c9c65b0b25169e54c83730941165e0c687d68b0f1fd437e407b80f601d4209426384c632fc05f8207192e2ba4660458195320c74454457995a62a3a10bc531042d15ce1e0825f10e60d02298c5310be515660678b9c8a772e0c549452b961a2a32234c469152514660718b528a2f1cd45474245927209120c2c1850e9913f65bf8a8c82bf2eb4544414f829e057a275cb611525136e5ab8a92894f221c48a448396b22a4a1dac3b5164512063ca89dc88e7222454e446b91162a821e4ca99079213f2230ca990b722d142cb4325864a2ef211ec23d17450f0e54883c30c19114e1118670888f0adc36c443d96522a4a205ca1f15bd100e1fa86be87e322342ac41578766055a065c0cb1c4d0f4e54a83a10da90ebe2a482a916350cd6009800f0f690cbe00d80150f690c36549877b1651024e28d853b161628d2043c087012610f215fce8d057d0bf61fe855c854f14f42d4427796222a52127cb6d1525082e5b68a9283eb07142d0408183b6008404041e191e224dc1e941b584f21542089c44715c6110a087c2b5178103fe1f2824e80ff276c2c883ae80bf2a4c3c0805f15222a34761807f01fe123c5948a8900b62dfa07fca930f023b0c03f82b50ede1f042fc40fb93b6045a03fca93168a017c5488a8d02de01fc54a87f31136222c450876f113e3b0c54781b513b61de407d84b903c201fc54a889f11161dbc44d8b451142017c54781b50ef2276c3f98a8d1d861bb408780ff0386044c03f8a950b21044e31086e9094e1aec35783dd07fa169c1b08a8908f211dc53740ff913e2284547888b0ede2d1402f807f036a2a543bc8a91151a03ec1058b190ef22a544ed86ed01fe069c00282f70fe6043c76186e90dd6170425386af03ea07c44d482790b4e06945448063049602644c385190a2e26e4551878902560eec02e8112841701fc54a877913b61bb417b87f30af616420f0c1db091e210c27081d1071e29a408741d780ba0cc207fc0ff0b021bfc375410f8ef22a541d983a5022e1644437810f0af506d65488a8d02de2a5476181d7036a))) (q (ReplayFast.packedGroup 6 0x30417b88231522025c36b84fd09d62a22060ca8d0a262a5c1f7854902ae27441d28b67048a179c1f9885d12c62a4402e84650542109c0fd84570181055e2898a8f15261dec2ea8a8d07de15240e886131512055c5998a908bab2a4c3bd85f882af2a5c54a8a4d10460fcc20481a704be055c04e80030b1a04642bd869b0876194c28a820d00ce1752300ca970faa227c1c78a950fde25cc300450988a21f1a03bc38f152a01dc54b40d5871e2a543f78a970d4a1f5444f800101aa142450186a30e76280428d8a97152a2a3425c8a8f063a071454983ef0a922d1c1f78549168a025a5a3ca9104da1d0c544807f0f9a06345d386c50eee166c310806317122d1a284ca97113e0fbc2a4800116a605cc18e8513151e285c46a8963152214245a24b53871e2a543f78a970faa227c4b9860096672ccc04b4b47811a0d8c1a2806702312d1636b84eb09fa2a221c7c3a1063a0aa42a48a93084a1f6c0e8838e96870a8c2f6862f1b862a7c0cd8264957f2a5428983a1157d2cce27e86d69027247440942af855e065432c40c18a92030217dc4c100b60f0417d46a58f7e1a924fdc2a91665127e24f84928d4327ec3504b3d952a0aa430347b39682297c33c4777951a13c40f282230f6622aa287c61308490d4630987770a1d0d1e0f3806106a20d1a161ca95034a0b0c16cc3a705b12ca67028b239d422ee258ecb1f14f2297e52f8dca80a32a241e0805096331e64546824702de013c45a46038c062de430542118d761ae428982108abf27942af4a7781a6035429d461988ea26f2147c28f14ee32b4151439184be18645838390946b209c5498a35151e1de45784a35864a2a2245aca35151915fe6718a8f13f222d42bb8cfb0bd90bb62bf86ce81132a4c15582ed160a0f7c04b8a8f0a361de419f8a8f15261de44138b0505560bb41118089041a00c410d872116de2a32044c089087a2a22588ca8f155a1c8410d4b0f84e6144c4e842d980760b62586cabb0fda0412585c3730cb52c062f687ed0ad92bfe0f781d4938b1e6425e89c495e7217c424441788362bcc20b48839476268c4414ae59a062d5256dc5490d61240e6d78a95163e29e44148dcb065e28b46db8ab3120504160828a77195a2c92532c51f1566299464b4253984e094a555c81510be19544648b009553205442f865510922c022ecc7450bb129e66f38a7893eb379c55446799bce19e24b6cde5155119be4b6866e92cb25b46e8493792ca19ba46fcd1b13e922d668d8aaa84c7098c679400b84c6002a05fc0bf19e1217e05f8cf2902b02fc005456d902a15b228fc81519dd0a3e147851e84930a3c1244105820a147a150caff1169064615081908bab237c2ea45318a62217a1a9c18d06a52006400893687a70f4c54a45618ac22a6232cc3dd0cb12ab65bb8a928d47035c35145798a6215e23d3c7a715251f664b487d891b32364544433986722a52056c0ad153102e60c480b88d332ab45494405880a2a520c1c6990305006e00d8a8c83f31fec0fc414f829e2a423afc0dd0ebd204e3f888129233276c5a548b7916e184c6138105049202fc6928b7315ca33cc48c89ab158522de3bd859e8f4f186c45b43979a4a32b41318a9119f22b6c1cb891916e61e9a156c8a105592c0656189188f4f1e9c5614ae9820a0922540c4950aa523265488cf90aee2322406ca81066a26c4406455981a61abc2ac4ae5801633cc32a4ae386e620923d3ccf31a0e1e9a56fca9304a71e541294adb99f22a4400586670caa15dc6728cf095b30f743394ad391162a5a1fbc1c102d606241fb847514ba2cea568c30d151d02e60b580b890fb0744466461f8c3e21f2448c89115290afe746867d0c461d8415f4aad8ef217e2510c2b5144129ee54483c1155924de0a0880b126d21662c889268fb3200c3ec410b93e2185c30d82f903a229ec30e8859019226f44e4831d02162a544ed48b58e06025a42cc9f105f2152427784d50d1e13242cc814108762a5442c82f9152e222c45a8a8e90b30e8455f885895932a341118171178d2b1e14f8ae6957f2a54139831d0bf5235e12a825f11ad21f659e887c806b2a54139803482ab2a3c3bc86b50a0a05543774aad9512016c56845c78b8e2a522bec9cf0af92a8629f83a3072515be48785950ade139a482c3b3120a0e4a54ec04f023529ee5248a9693432684546477d951a07cc3be4a69951a13040b78995048e016c572477d951a091c3be4043808600fc37446439bfa1a7c32140fd952a163407e865294cb1eac546462b8c562ada391ca9510361c8a531ca9510d22b6251bca8d03ce06344554995951a016c260889492a32a4c44b877b0bf10a06140899492272a644508b488b7729242dd47c79102000c3e3490982820ad41548a9505ee1d2c54b45d5868e0d141d982790ba922062088a96830b2a440c28b4706d515fe1aa834f03cd124e15485490925006e0c6801b002a004425c8baa840715fc10146979526187448943fb864a0fea026ca8d152212e4026419b987a30ec487869713ed0646139849907ba268c19982c3146d063e0a089090729060e0c8818f0306066c39e88808ebf038c3af40659512254404c806494bb1e6425c8ab8829b05342e643d3895209cc14483a107a60b2c2fd494f9532222c4a74a51952a24a40bd4a3595ca09023cdc8e10f35) (q (ReplayFast.packedGroup 6 0x3c6560820d042502ce30e877b0bf100f654a822301e209cc28982ef0f2a2a241d88b1b07420c74152836d00c620141ef838d0952154414489a3110602cc413859b007a010401882c105a90e363bd8a9501e203bc6568675192e2c941d8831d0742201410682ef0f2a2a2458d829f1b860db40a085130a1e3b0c6d78e11152e002c5748cb5161a098c32a83ff03a2186c30b83931a4a097c14a84fb080e0e3227dc45d14e626ac44e85a10b45117630d8899041a1e5c3c88a970ef621b44de84cb108e09f41f98bcf06e50ffe3bd85f887631dec30e85f885df0f7c177438d8f722c6c21e8a88864f0ec4047880485df2a442898a9505de0c7404b84eb160a2c6c544430588a61c3207ccb35060903be07c80ef0fb61bbc21d87c085df1dec30e85f8843727e4406857e8317146c35d841682b733ec3988a9081e3384454b85710fa238f42878ec31b5e32b4005867515d232d458682630caa056c10d8d25052a1dec2f180f103160bbc4648ac3126e2a543ca8a89064e338c6768b2b1b6e25943d98ef110ee0cac15f873906510cae4b68ab71636372c14f8dc284370f7c18e8cad0cea325c59280f10bc6143c6d7800b15d232d458682630caa086c464866d071903c61ef80f0865317e429d861712d206c2142cdaf0cad03c618e8a910a4a0ffc3bd85e315220a140b08b37152e143c54a85f9111611743e881d10c2e21bc436853908ea1f5450b84cb137a097c44c87bb02fe2efc41c80f0848336dc500423599f62a446d78a0f12062c743d6857f1b6d056e18e83df02b608d454a84a90446017419382730a260ffc51d842108560902193ca970ef624844ba897308310bbe3908afd050b0f7c59b8608846b056c111805d15222a543bd83db046a2bf4015843d151108d60f28a9102de14941ef8a950952178c111877b166e16ac30486bb050a1b3c11a822101322b44544411b952212a41ed83df0a4a05bc0d982850d9e012c2fc878b03a22a2404c811a82b70f7c0ad41b193e218620adca970fa223a41948327065632b4005867515d232d458682630caa36bc3bd82ef0f221e5c3aa88c90cda0fc43ca8c97164a178c2878ec31c2201743e38a25125613ec0d8815a8f8f212c3e38795151215c42f18dc31a4a168a28fcab30fce147a3e3ca9707e227c43ee873914ae11d444c8b4b137a27644b4853710de21f41f9840904be1f1a425ca97108a214c4258851113227041f989d90a6d21de6eb8dd914b626bc43888770f3624c2474ccad001619d45748cb5161a098c32a8daf0ef60bbc3c887970eaa23243368c97164a143c1c648e7887209022d1cdaf158624dc7788cf91c7a2a545078a4516360a94155875311cd0e3654b87d107e2178c54a877b071a2a5c512888b125629342d1887d0a72097c400438d8ef62a543ca8a89152e1f441c683f10f2e1e442b885e31d86384447587dd0e7211d444c8b4b13b221f429c889d12fa097c5e288e891d71dec54a879515120e346e18ef119f238f42f18daf148a2c6c48382a5055624dc50787531a4a239a474c4bf0e95239e671889d1b6e1ecc6e5869d13ea0afa1c6c29f07820e32189cac3126e283c1e782bf163a2c7c6db8dd71bb22cac18988710f0a2aca400c70f11d22e623aac5e3152e088c02e872d0e5e086c19585bf11d6239c3aa87db05d61bb41ed421b8e422cdc10d46578d3a195c3d685ec81e314dc49180f10bb91a766d78a951b96195c55b869d0bd90bbe54885e30a1e2a54111877b063a09cc2898b3714e605bc21e8a7708ba16744438a89100225ea044c08905dd1f6e07c80ef0dd5143e54a87db0a1e0ebc5444b5f87ca2a5424c82a9157d0bb6139851306da018c176458f9566163a33acc270cea30925acc10b0bf113f670f84fc8ba727c42a4873915ba25a440189bc8a872a241fe81310a05056e379819d0a86056c2e946a3944a178c43686a30e3e086a5abc16f098222d25aac6b9066d0e361c685f896a71f343c686c4968f21b43654b45831a1a3a4e1ca770c19204640889c29403259458e473199c61cc45004b33822e068a569c2df09722b2254eccfb1a062a445aa88df101a29e667185ec940315fc40689f88cbf37f432f44d981f2136244cc9eb139e2702409c8991025157e35c855e853b1e6c14e490d93e224322eac691163e1752471c6b916bd233e6ec8dc30ed5208e1f68288815b2a644ab80ac86db09cc289834a81e303c41b6480584e6144c1a147ef8c0a131410688928f8f2a242298a4a8f7305044f889bc8f371e5c3c88a2a8c5318a42fc47499512026408f83d08e772a3c3a485048027004c0088a8905ca02f454e46a58fde1a922b6c89b102509962b6862f1b5e2a5454f869d04c91b6624c843b137d1a8e5698a168ca715245414305963e0c1453c46018d22175670f88e316f5163e681857e8a3b387c33e84fd9c6a188c4a3879a88cb148c28e8aa288af384c70d42e785ce2a42208c9f110090e3e48787b486bb23246728b9e82af144c53941278db22a3a06ac279124d030636287cc80ef0e3c54a87ef07de2a5c3528a9301aa2a3c18e80770a26180413c80c10ef2049c1ae84110006163c1fe8926824f2a544678345069608341d985910ca6049c17b89db0af503061c78a950c021ee413c8077063a03543f78a970d4a1f5444f80010a262a3c54a83ef0a92) (ReplayFast.packedGroup 6 0x36dc4a3821b1c6a340c41d86fb156503ae247833080fb2a5454c83a10e1209cc2308959137a03ac049402f952a0e8454c870904e61284524896708d6294c3b789590c5a024c03181490666145421987b903aa172403e802e829317cc3dc802681672a5454b803d0ef6017424180b302922a44111802b02de22d43cc84b90449052621e8a88816713ac2418a91152a2a5c01e8a9907421c2413982230ef6017454480b302de1ef453b81d110da11844ac862d0126098454a83a100d6052418f82cb104e007416b414980d61aec5128a1f14362a2454883a1044629bc29c82c7095e0bfc03182ab104e0eec0cb8899137a0834020809b13a206643cc81810c0a08a41e8814b003e08c4217814884c30cc444380eb1379089654c870909521dec2fc886d08c226f4049814102b22c5a08dca990942259c3b78a6f01df0aa43dc40eb8d761dec0a080eb10820b5c13084d9044a09640a385b10a4e1732059c3a1153212844b3876f10fa29bc16387b880972da4096403d807a143c05982c1152e012c08d879504461dec02e80ee84671b3c2cd848882371dec2f184ff0f962b72077ca9509520f7c1398513083e0e842a2853f160e0bb4402811b07b60e141ba82a514da00c45c040b38096017401e80b3152a12a41ef8795044609cc289827b0d7603bc1e9838507be2a542548a3b0a260e842a2853f160e084c1e983750a860952077cb39165a1c7c38e88bb116616fa06bc1b303420f6a059c04b007a1a5c71e87bd0c2e1dec3468cad0cea325c59287a701ae0e0c1ef8e8d1d4236bc0058ae9196a2c3413186551a4a0a5429f87951512143c7618a951c222a5c111805d04e6144c07782590b5a16c41c08529046615ac5618267007a3494656867515d232d4586826300ba1dec111804b0f2a14fc06b83df192e1ef4592868d152a09cc28982330ad62b0c07783a11d4236bc0058655052a2c1c3cb87910a1e2a5c3cc89eb109a20e442388531bb2370c33b8a0f168202cc396872f02de25e42f481d506da09f444089d90dd902ce4298dc3107237641d086971c7a1ef41c18e8d1a4a2c1c7618e11152e2cac0598db70ae21a8c6e5867b1de22adc31189f50c0102ce4298dc310723764420884d1d1a3b0c6fe880506da02cc58f845d16563bc41414267926e093c6e18a0f04ce178c2b886a31de20a7477883831d1a20c423a8dd90d5e2d0433d86230d222dec75d8eab11c2251c71a8e1f12da2adc16f8dca853b25ec44c86bb05ba2cac6db87b31b9619ec311869116f63aec75588e1128e38d470f89f5156e375c6ec8a5b0539099e2898a9504e60e843de8b070ef620141068267152a0e845838805041a0db43bd80ef0f7a185c34b8141107a200c41f8abf12b221b42c083f30aea2202133c9bd138225ec43689d90d76181413385aa876320e442988ce8727338c5cf429d90e20a7216fcdb716560b76390850484cf1d1c3f24261847e0cb430c424f87822b1a119cab30a3e32fc6608335181e07c43208a59124d035e01e804b0ba5029635d898080970174111824f0a1e00f406b82c10ef62a541d08a9102de22d425887990a8a14fc58385250d1a2b3c2fc843d1572012c30d8617151205041fb8abd15ce2b0421d83bb07ea099c36d8261014a0b5c21186cf07d2067c11985ce85830b0430b87bc849f035c16e850f007a035c3bd8b07049d0b7654b84ff14e22b72127ca95074220141068955099226244c585aa82372a541d0827304260db4086c02712160b7206bccad0cea00f42878a951c222a5c111805d01ae043425483df0ef6046c0d0827a821b0f7c548852502de002c5748cb5161a098c32a8daf15e619b454a82230ef6325c592868d0a7e15145788d25158624dc025810d02820dd412a8543088a130c21d8a3a821b2ba4579877b152214941ef810d1a4a2b0c71e816f0e263a8476182df0ae21dec5788a891a4a17e42a2853f1c7a1a341c183df1d1a33ec5488daf152a144c1d08ae7115e093c1dd89591b8608e44368a0f1de224ec6718db7050a1ecc6e589f50a390b7e5748af31a4a2b0c3bd85f907060f7c7468cfb152236bc54a8dfd157e02cc1d083cf12b2340c127886d0436370c7788db7046a338c0ee425b9b6e0a12025ca891522026402583d083bb0e4c5dc410d8c3a17e206bc50f007a035c02e8223152a0e843bd8329021a25ac0dc87b90d9904361d0877b06521abc4b585cb09921ee40b884630352077206bca970fba2a4454a82230ef6035c4f886291605035e5ac85f915e20ca43d3861701ae1abc4b5890d0cd6172c26c89590f7220fc12c85b10b660f3429487a505be0bac13983a112661bbc0b3860f02fe17a42f3810d04b622cc26342df960e2a5455f8581074213b426f836d097622042f5424f960e1ef4578875d178502ce6718cec807b2a54059824f0f2a2a2401e850f0ef60ec41ff850f007a093c0598a950f2a2a2458d83b102822a5c3bd805d14462d8c44f8a5d15920b7c20c43ff96360504111805d157229744268847116a05ac41383ff0bc607fc38f871d12f10ffe18e83a107be20140208a4487631dec16086170bf10e4e1428e04849f0174111850f007a2a44127877b02de22d452e868d0191093e1608617049d0e3667d8d0314f2237a177c523078a2e52160c9d50d72154c4e6895f1031084e139851300c5))))) (q (q (q (ReplayFast.packedGroup 6 0x370c5078b411d420e0c7468ef11b6e231424f865f0ae2384415f415795320c740ab452b8c6e18d42024529921e16543104527944a054a160c1270581030e3ca80c2825b27fc36e812c8a3b1874334427184e2069205bc0b70989143e6d68a951b8615a43b544fb9b6e231224ec52f07fd0ed624e83b489b31e5c1b544c7833614ba1ccc7ad13620e62128c61301be0942258c95f087d127e4b68a5f13e9124e61e869b187511fe4aa855286531de439c832888e319bc1d683cf0a3908b61168a1081c71de406e80e317190eb66e18b35075909a601f84a904d22a1a22fc45f10ad11765828abe886705043f986068863153c2a5441f90da107a213c7ff0c19107e4ba823f08ea23fa200c3831d1a370c761866f166a0eb41e78ac487ff36e46e5862a87f71dd45b843f787d22a7a1fac1c70e6d0fce688875f1a1d0fa606c80dd0d050f4e07080e30d05003e00780110d410f46111833e879b1df41fe43bf9532255c2dd43b18b520f744b18900875b2c7c59f8240873b244c3584399934a1ed21c6cab31a4a2caa1c0cdad04ee14cc4fa436390be26ac4834331928e3bc423843258d66172a181c9d5060507ce14381f285bf12e41f782de860f2a442f887450c0503a6074877286071de443942ed856a0e6216fc18d093d0b6e06e80e317310b461ef82db05a10b6602e879911690b4625c849909250b0637187c4853b0a7c44b4283953229244ef426795ea15fa118c7f30461098619288ec84b32a4452b86c084a3038423f42318ce22a62095c12b023107ce67d858e83cb2a5414f830305b1075600587f683772e6c0d3419581760fea0bfcab3071903fe15a854901fd04460bf8a3e80c3066c58f402f951202f43a4400b80162a5c088854100c22a64111877b00ba1a3421e85f90c36185c56d81d5005e063424d81bb03c6079425c83dd14b22b244368361164e2b8a017c06115321dec2fc886d0222018454c8a97005e002c3bd85f90c36185c56d81d503d20f7425c85910f2e1e4421e868d0a82088c02e84610c5a2b8c08b832d0d5e10ec4f081710d7a1c9c37784d90a7a20ac0f781f103e624d44ff8a590386110c0d387df032907a654c82f90ab22c2a0eac00b02220174548822301d506ee25c8306822300bc0308a990fe6044430d86170c1904463bd85f880c3002c2a4802f0ef61fcc03089d3022106065a889830bb504462fc89bf00cf186c30b849480c300bc00583df00c2088c289833d0fe6017441c89db01ae054420a81ab03760f6a030ca97160e1fcc3bd833701f6164436587bd13b61e9c309861710de18443ed86eb11320da43ea81730302213441c825902ce20bc2e085b3076624a439e836d0f4a23ec1f9860e808f29c40a987348017002c01782230ef601740ea818d008e0f6c0f488e2808f002c0ea818d00ce2a6418e822300ba0efc54183e509360f545488795151212e45a983db0a16148c45a8047008a0184215811106c228740d684008423023453341d5805e07544e987f30ef626fc4b0895f10de17e20eac06715320f7c005802f0fe6019c54c8513063a141c4ed822300ba27042618839116a0544215855082eb27c456a408d95120f043c780c70461019e03383dd07f200bc365406783aa184c54486170c36002c54b805d02ea0634295808d093606343098a890c2e186c0e8822309721f345a9833109e20c7c4368a910c5a24ac03386fe82eb075430b861b005e1fcc306408d974a2b4c1b9406782ea0254046836300ce0f420eac77b0bf106664a78dfd079e3bbc4a782bf1bfa2c7a0cac8f106bd054613c82730bb5002e017877b0016276c3ed400b805e276c54b802f03aa0844130861b1532088c02e811706e60a7454b802f03aa084413382610c2e186c54c811706e615841c1822300ba1e3443785910ef605442d0880b1a4a07441128e3d1dde06646e18cad0cea15a47088ae9196a2c34131800b032a0b341658dad06720e246fe80e111f20944421828317410a76213886d0b690a0e1ce83ac84cf1dec2af42519d423a341288ce319d909863bd85f884bb2494432857a846712e44734231808a0442112c61d0ad9084618e81d5005e164454b877b0fe60cdc03f80fb13b608443ed8225105a0f544b1823115221e5430d861710de09641c485b10e8a17c4293860b04ba27c420389c884631dec2fc4225805e075407d819900ee14ea0eac77b005e03ec4ed82310ef600bc07d8b55066e1aec0ea89db0fe60c7434c861310de2a2419e86cb02e620e411285da84632a642078418844b0b444c041d58c3a17e20ccc02f10a621140cb833b0d31065e4ed89c0829707442fc413d93a612544df403d84660f6a017ca97007a00bc54c8a4d152a0e843bd85f90f4e21b4571852d065a04f438d87ee81671c6c2e5407d80c61bfa033c067071500be3bd843d016600f454b822300ba00bc548816f116a1e645448a99152a00ac38484a901d61dec2fc886d08c218b44de8a25012605041e9815908621bcc2ab804105cd00be02e8223152202cc54b803d01d63b0c54c816f005e3a843848383195a002c33a8ae9196a2c3413186551b5e2bcc3368cfb1d1a3bbc708877b192e2c942418e3d1a4a17e453b8ac310da24dc2308a1f144a37f41e784c900fa273c0c0883910a60ec46ec8dc31c3e2ee43438e050c462adc3f48dcb11c2) (q (ReplayFast.packedGroup 6 0x3aec5bd8ef11116293431885bf05ee17d438e892b12ee162446188bf105d021e544804d07be144c043416d8fe627c44ed8a630fba20840fc8a5705ee0bac20480e50bea247a0b5c49b0d8a165a076c04d02020f7c50583c5017a0c741cf84d10a2609cc59082c5083a105401c83fd0e6e1aec3bd823b01d904a63bc85910bc61b9c38a88b1118221a440040ed8e7604a2043c0bd04e62c8420a86bb066d015e1e4816b010e015c54b804d0ef217e408587dd063a2a54587851307be04cc22e81fb12b21aa45ad899712d611d407681090b7905ae043804d00ae2a546718c2715d202fc18e8b0f00da325c0828b9f151229046e183a5100a08345af8ec304260db445b8daf1bfa38f454b8d25158624dc1e7816b19c6309c57480bf020a2e7c0268d2515860e0c1ef8ea119da2a245208779116e144c71e8e8d152e15d42d78cad0e422c9430486050d76105c13d844f08a225643da874d1c22280c13381aa82d738440b58cad164905ae6718ced19f6340c1c18ea11b5e2a546fe8e8d02b608d46db8e1f050a1a1c7028623176a386c348894711c23aac75d84e90392072c55883cb0f6e3a541dc86431c6238a447b88fd06ae11cc3c289f71479021e02b8a95009a0c74587806d010e01345488b5f0651021e02683df1522015c54a8a8914820e9418e8805041a338c5af8ec30a26325c3bc85751bfa2a5445b8daf184e2ba405f88c9020a33b42af8937079e1de402683831d4233e46e182731c7a3a3454b8d250bf22cac65683ad1b6e2c941428e051c422ed43438947052623843488eab1d7613a40e481cb15620f2c3db8e950772190449384510e9a2be2036ca9504e6144c30384a90581015e02b87790879015e036831d151202f43f983c100b60c3c3998aa10a8a015c130811507da24640e7816c80af013418e806d15120f0402b8a41061e1fcc28983a507be130404380190d9e05ac35389d10a9e09e432086450b8e171421d84350dfe0c2401c4057951202f408f80910232015c40f408795221fcc54b879d00fe03ec04341ab9de211c2061c31d074a2a5c19381d505ea29ba036ca9700da06ac1194081928a02045488a57018508ce4f88a0d114e0cf44cd89970ca6232a0d5ca8907be01b44f887f3063a0e9454b8a0d13b62eec19e894902ae29bc50583270b5a12442b9822300ba08ca036c06d0c261dec2fc406d80da2a24026831d074a1fdc111801907be1fcc28989db098606ac289821300c609e415041ab888200e402784f110d6035c0d58151082911065d581ab0dfd06760ae86bf08a22d3c0ce42fd87be1fcc4ed833d09862c6417e42c98b9621ba150c9db0b22275c3de420794ee109a036c3df0fe60c741d28a970ef2276c261806d0a921e7403f80fb0b221bac0438a910aba05bc3c585f90a762a2430b864502e61df45b2821307f9021e2c889db0ef21fcc2fc853b0c72185c322863f02e620bc5b284cf05ee0db42f888fd0bdd01b64ed87f309861de434684d100da021c54880fb012e01dc20c4097952e1e742ac857e810f1a341ef8513063a1574150852502de0c5c04b843d0b5e113c228879d010e1f7c544822305ca282450386d700aa235a036c779009a0f7c34684d1192e081c40a89db0fe6144c18e8dfd152e055c2558e11152233e403685771b5a199c19b807f0b22120435d8c27020a217c1b183930532143c49b83cf05922a2c20a827913ae17e2164c9db0b221bac6d68ef10fe638f429782bf134e389c71485a1067a226447d870b0df227cc39e42c19046209a0dac5a10e9a0bc422881b480db144c13982c900da0b02134ca95075609a40ce43c98ef210f21dac1410fba122c23a810713950e4624f84fc8053073c260802902ca1102105c7f305ee152a026c04d12c2257c437820a809b01342a9425387d22ada0c4cb2504a505ae0c4816b11550c9e12f893914150bb654a8dad09f50b0618e82a5064e2452026ca97009a152438441958da61d62026c779009a10f4544410792720e42026ca970e120b042d98a9509c2063425c8195048e2a5c18e82ed020e0e9418e824507de02f444a805d076a1c0c17a804c876b18941124107863a0ed41f7818d048e02f41e48a730e0614340838a1d0bc916ce54b82df0e110b0654b87090d721de427083ef0d5a16ac4ea86e90c9d065654b8709074a0c740ca8a950b7613841f786ad152a2794160419589c2065435687790d72131439085b289c32a5c27085490e11173654c8a4d129d16ee0a087f114dd13862708a8915221e543bc85ae89c313842d7877889c32a5c54883a5017a16ec2e682a909c22a543b2814113a618fc32285d903fd173653784d106422d222ddc61d0bf21de22d9c7790b5d16c65488a5704b21cfa2d6ca9114ae09643888908858329f432882c087af0f5c56485ae8b5324743e245a58bfe1e8a2d1ca9114862612174ca9102de0ba2140c6d1050206720f7c16503de22aa05bca91009201a405b42659b8636bc1328a9483bb33ec6fe8dc31b5e338c0ad8db704820772132cb430f5a0992056c5490159163e54b87f308161fdc1fd800b09b21e222c0c86d0bf115fe43682ad047d00263cb80088adb0a7c57045618b4a1a14340455f952233e42bb8ae48ab31dec3ff800b01d10a5e02c8b568337066c14b454f8ef617e22a5c78910ba1f7c4d0452f8ad2) (ReplayFast.packedGroup 6 0x1d3406580ab8e861dda04ac49b031a2a5c1ee85fd09722a64526877907a213c45e5858081170b2c12240899dde10045958ce319d902163ef80210ed9020e3f98a91012d01b64f887f880af33ec6e1884919da2b0c6818a0f126e11c41e789f90cf60fcc516862310521752014c78b005100fe3ca86130ac100a602b804d152e2a2405e8029152a0e9c036824701060eac01f84a900562c240448a35015615141348395020e07f404d808b0776004c0d2816302ba02543ee8085152e295c4bc872d15590216188821f010a133426f8416812b058c1ef8525045610d4389822c810f25643548809080d020e0148a95010e15245838057152e02545448a4100da091c026816f01062a243bc80bd155a1ce416e83b50d761aa44c0408385d214941ef87dd08d61de454a83a70a261aac0fd8b050bf22d6c0418779152a02740848221016e202423a84070d5e256411b8504810725e40418997133a22344a981b081072a5413987dd074e25e4185899711de25640a48082816f27c44de8a9b10a9020e041834c810f01b40148a95151202f404340b587521e2204ac06d184e2a240148a951482370c02b8e3d016a15247618095160e178c29283df0ef22a5c55680b716221cb439782dd0a361abc2808add03f607f43ea8b5b12f102567088cfb1b5e2ba464b810510be338c5cf8d251586283c54a88b7126e01341c183df1d421de454b85711d1a144c13980c30ef2167434c80951301030e77885f90c8232b40aa8927164a11440ad88291b6e2d04142867b072102d60368a8900522a5405e8086812b21b44ac402f9d7600ba043c52507be134458286c880db00a4043804d012a00a45448087009a0f7c54a84a9007e04041d380bd063a144c505827300da28ec1cf83c5089627bc04780c30e6d02562a28b0707be2a54254803f02020e9c54480bd0a2609cc366806d14760b541ba808f11ca0d3404a80b50a05030e11d80f2810f2a4404380c900522a2454a8a41010e030a064c5490651021e026838307be3a8402b8a8900522a545208a91016e3bc42f18c2715d2325c082885f11921de467c8dc3116e36bc54b85711c7a3a3467180e319da157c49b8a0f01ca2d0404385491d8634946568b2b164a36dc34e849f0cfa188c34880e916f5021e0148daf15122a545208dc3184e2ba464b810510be23246718ced0abe283c45b8937009a015c548877901c62a5c0438ec31c220f7c2f18a91017a15c471e831d0a26134419380c90fc60aac152812307e2222c490892b0e1e21b410141239de229143a98db70f660afc195868310ee1c42074cebb1c2225ba072c3e907a620a428b893108a2062a05bca9707e21de4490892b083e002c074402f89d23a540e487b70f5100a602b8a97005e11ac01489db07be1fcc5dd8156805f2a240148247017a0f7c292802f00a2267c025402f805200bc05b80570a8a152408087f302de14941ef8a89048e02f454b89db0c220bf42618b1905b202645ae80e50776038c11740b7805e00a402b80b707be055c01440b782021fcc29283df1512091c05e8a9713b6130c2ae831705de113409c87df016e1e744908a8902de12e40c685e5167628740324089817a00ac044402f8fe600a40b7852507be2a241238057152e1de44ed84c30aba0c5c48084510fbe0b9403f80fb0b221bac091805d005e0f32091ca89017a0f7c12387ff05c603941fe8003009e004c1758255013a29fa072c1c316ba097c10540b78ef22a241238a9711160cfc50388d7016e013c5a640b7944a2a5c445877902de14941ef8a89048e235c02e804f07fa2d7412f897904161cb435a80b6810f0b444fd402980ae00a404380e5004a1fcc48c40e580ae073454b89f10fe62a4439c89db0ef2038c0b682e301ca16c4432886705ee1e443cb85e112f903b60768ab2805304a42a2853f009a0f7c54480bd0ef22ab411181ab039e0f0402d8aef01ae048c0928029027213340de8464839f06ac0438dad19f2309c5748815152215dc33381291a4a0a546568cb5161a217c4648ac3126e2ab43cb83fb00ae07342a48ec3009a3a8454b8dc30fe615a444c8a0f0a6e2d046d68dc3141e1fcc4ed83830ae238f47468e110cf6188c3488e110ef236b4548857119c6038c6768b2b1b6e231424f8e1f1c6a251c4708eab1d762dec778888b149a18c42df82f70e3a1c543728504837b128c20d41ab810e04a43bc85f913b6015c2a486cb028504a618e81288097130402541299522021c1ef8a89152e015c3f98513064e1f8c4ed812881db32b45924087951229043f983a7152202f402b8a97039a276c043891914ae2eec3ee82a913f6041c447874b0b7a179c2d884cf10ce1c9c0fa4087863a013454489db07be1fcc2618779074e02f40438101007e12a42d7822301da15141398981147606840de81cf09e2020c07940ed9522015c3f982df0202276c26183df017a0bbc1cf80970a16079c0764087984e325c0268a8914820f7c02b81cd116e15a46e186770fe62a4471e80870a9214fc2a28aad1d86226469283fb195a2c94289827315221e5c54b853715d2041442f88c9158638441c18ea113b61de42b487f30aee33e42b88e8d19c6038c6768b2b166a2d0433d86230d2206ac67185ed197e33042f1885903e20fd44be41ab8c5e36e41ff849f1c3e38d44a388e11d56))) (q (ReplayFast.packedGroup 6 0xf7425c801300a2057c1e08ad9056a012c0d28aef040a14842a0848f110a07b40ef401380ea12e43bc801702de2a2401480130076008c54a877d02ed00ee3bc801700522a640268a970d320cfc2c08a770c8219142308a1f143600ec54a80fb02ee229c391816713e60daa01dc62d074a0f745448247017a09cc05d84990552010c28a808506e22d72009c4b907ba1de40b78a89048e02f454c8a97129e222c5128a8512c618544dd8563076226d413787df08a20b9401d83fd0006004c027809d022a097c1af8b8f05d500ee5ae874904be2ea2011c3a507ba091c05e8273017600ec24c82a905c20214247802280eb00a454c87790d32005c0b78a89048e02f41d2807502be13041e0805b15de020c4ed840f01f621ba041ca95053e0bec161864101b6118c57f86ea80eb01d4190803300522a6434c8017009a2a5c0418a990fe61e74436408381062a1443640839b5e2a547088c2715d2325c0828d2515522a643bc833f0d323b0c42f83831d423bbc71e8e8d1bfa21b43208461132613244ac8a1f148e273c04986bb0dde059c41d8ce300ad01d61d28017151202f403a805114f6057c2608a1511da0ff41f182f3022501d6019802915321a6402683831d423bbc71e8e8d152e01d40148a990d321fcc3ce886c80eb01d44458a8510d901d66138ae9192e04146928aa915e62b0c6d789371d8637f41e781dd195a2c92021c2730c5a2564031833280672a5c01480170ef62a6419f869900661cac436832c80672a6434c87a710da2b8a00bc4eb152e00a454883a51532293454480bd002e259c250899300ea0f04087818f0d1d005e54480bd152e00a454883a5153229340268033152a010c1e0805b0ada0a7c0f289e314260c7c29686fd07f21de41e88b810912027c0c888af0096005c25280cd0861010e708804280eb00a454b8a9912ce29344c98a531436287c49e83a5009a002403a83fb06d61fcc11882450e9501d654c896709422284526899311ba2a5408d827312b2018c0a483fd083a104c24386bb1332205a021ca9700522a4449e804d00662a5445b8daf184e2ba47778e3d1a4a010c3d58b3d0186217c67188c919da2b0c595807480873494548893d152a22dc6d78c2715d20e946fe8a99149a33e47778e3d192e1de40828cad10be06244648ac3126e0f3c0418b2b075a36dc03a83dd0ab60aa424c8089064214b44a689b50086024a044cdc3152a09cc1c18dfd1d1a17ec67186fd050a017c59440438d76010a042c7d703261faa041cc27192e04146718cec80eb3b0c6fe8937079e370c1c18ea11d1a0eb42008db71772389c71489111b96234a019ca890066016c1e084c1009a02f401483a515321de41e88aef091204843f9807507ba043c510848f08ee0c840e9812c80eb2a4404b40339c2202442b48dc31c222a442bb8cf9184e2ba440a866715122a5c014893d1bfa2a645268eef1c7a0134692808b1a4a38446138ae915122a5c0148a91127a0e946fe8a99149a38f402680df01b2070c2f887450e221684305822302e232b41cb8cb5161a217c4648ac300ea02241ee84b9031a1f3424d8033057622ac27886cf07fa279c221831f011e028a03acc2715d22a5c54885f100522a645268745195a32d4586885f11920e5c30581710e22088c06f80d90b42070c69287f31c222a2405e893d1bfa3bbc0268c9713b60624261808307ba02141ee8dc3152238f41548479092236b4010831307fa017c37e89ff00ea106a042c7570cc60c8418d831f0b7a2d9c042408b81161eac04a83dd097217f40c687cd055236b414a8677079e02dc061885f11922b0c28782bf00be20944a689b91436163a04ac7f31522025a045cd250fe6370c0268c2715d22a5c0148a91127a37f454c8eef1c7a325c3bc89db067e04141e883fb098632b41cb885f0312232404180950552022c6d689110626017c412858081172a4454c83fb0ef20cfc4ed87f3184e0e9471e82a9057a1244064805f104a25344dc8a1f143613643c4805d0fb62e6c3c6808b129503266928ae9192e041442f88c91586370c6d68a0f152224f46fe850f0ad22a641cb8677079e0e0c7508a4d1dde3a340cc865f1c4e38a446283571b6e1ed40768b2a812b2a240148a990ef20f444ed87f3017a2a5c52687570cc60c8418d831f0a5a25345b389b9143e286c26c878900ba1f6c5cd894a812302543f9804d07062a2405e8a9700522a4449e83a515323a343bc89db0d320f4426180e50a8e1504247847701220f744ed8779152e2a4454c8a4d03860c1c02783fd06c21aec03a89ff1796146c4ba897301cd02460648cbf19821eb44d88689073207c417b81a70122047c3e780e30ede289c40f83bb06b22a8a071ca99149a038a064cd25184e2ba464b810510be23245618a91127a37f46e1856915320e5c33b83cf07f61de419f89db0fe63a847778e3d01da2cac1d68e1f0d0e188c0748a91195a34942bb8cf9019218ba074cdb9118a38145918e1b176a017c4a38825129a19944dc8a1f14360ee426c8e310f12389c714805d0fb623dc0dd40e58fe62a4404b409580522a645488a9700122a241d28a4d009a1de44ed869907f6039404a80910b22102c2c0864508c2264c50d889307b103963f98a91012d038e41288d7137229d2064cc97164a338c2f640c3957632b465a40b79522) (q (ReplayFast.packedGroup 6 0x2a3c05f80fb027a144c3bd814b152a120454483c100b62e0404e89db0a761f541ef84c9067a14040bc884f0da904f63558a90817f02fc547877b152a17e430d861702e902fe09e85131d1a303c1248ce303da02fc18e8a8f0ef63b0c6fe8dad09821aac1ef80b907c22a4446485011c2219b44b18d2515be2b0c5448cad126e0f0402d859b02260f3c6768b2b0482096c2d7848302462b242298e3d116a182c31181650e86061c076413d863a1aac54a8a8f15221204544805b13a61dec2fc85af0c36185c09e849510362714564892e8113274c5aa812f0f4e185c24a89c5087e0972041c87b15961a5404481cb010613a41c18eba84c71fcc1f8813c84c31a7c326425d95261e041eb853a813309d404c425b9c22025a12bc5650f8904e615981391661082624b820884a72764264406d93b601b2122c2e707d508f62df85e70e4e1f54164419b83362ada0ccc947156e066211dc8a10b6908de1d082cb072908ce50c8a9083231d9c7028190840f065c16c8206843f087c3654189831218ba117c6130f2a116a115c22b153106563cf8194845b1e4426c422b9bfa381454b82251c7a046a110ca93025e21b441240bb952a164438b4017802e02ea10fc86d025d082e3c0851c8147283454a400f8146094c007420987461442102ca950ff60ce2097c7810bf103a67598eb508ce11bc236812f01d107c61e0856c83db02fc04841919c36064205dcdb70ece372c4a38ab7156a02ea098c0c90ecd028e24f80a281e70f042cd82048147025c06181ed0efe1d9a017c0a3100e00ba074c131154502ee33e887b0c4602ea05bce95016e07c407480891d420a3422480f2840718dc61e4199956a06620fac3ff1c0902ee74a80ba826b2a544ed86e6819b30f461d80c9026a04dc3b38947019903262ca8493015102ee05b80bb019107c6051869508923a8209cc139015107be1548256801f025c6fe81ed018638143b38ab7001e02a20f6ce11012e386c04c80c283cf2a6444d89e8819b3a8422c80cc83cb098c42441df85da2ad20eec9db137d073e54c8a4d06e616d20cac945032907361e7809482bf2cd40af41c981f60dca0dec78702ed02f633e8ab70c4602f20ddca910aee33e46d68ced165636dc120867d0bda18bc13b8e0515da251c15c8691011e072c04584e91d76201c5658e8d10f61c2422b40bd8d2238140478aed0179036e7088a97065e1eb4414874d01b502566e18e11012a2a5a0c4c44f0311036e58f80da81cf2a6444d89670cb502566db83ad1b96025c04a86231c0a1a4455b808f001e0fa40e580a901cd0526264862d0291036e33d80da817b072c4a380bc8357022c0e54155997e330434487b503e205520c3c187128d03a633e887b0c463a5434a8ea71d7a03a20ccc8071d7613a433e887b0c463a5405d8ea7077904961c18e8d1d42042470985710cfa2bb409241919d1a19f4159829301d9063e2978a968227044c147418b9d8613a20c4c5ed071e2c020c3c74d0ecd040654a87f30e51021675d8e1b010a21ec1468e95020105b63a18aa682bb25b40ae849e82bf2d043d9815d8ad2246a0adcdaf04b505561a78355154505264ea89db087617ea09cc3f70cc1027e746809e81b7188c06d412d8f2e16da094c49f0ec203b2092c623128e03b67468ea1070603b2091c2230b5d04063db810082430d9c153411f87f20f7c41240d581aa170208dce110129033634880cc8193023c06441158a862b32089c7ed122d03a604480e8821f3844084c0971c36188c04c8691128e1b1a083c61d1025041675d8e95010a1edc14681018a6a020a009c0130905027e74a809e81f319ec3b38623066103a6074828c817b201c05e40f389ee020a076c0a30d8d03a6274808281b71d9c06d40e78ea2022a04fce8d013e1f0c2748083051a0724072c3830145038e74a809e81bf370c33b8b3f126d025604b8e1b0c46025406dc691128e033604788070193072c05ecebb0179030e31189470d22201c0478ebb051a02f6274808a81770a6c34940b785363ab2051c8e10d25027e4708eac8133388471b40979c3e19fa04ace1f1c6d024e40a86668123205432a408f9dde1922045ceef0c9502267788648810b3bc432e40839de2192a03acae3153101960328a9080df07bc546405787922a4a028c25d152901364a48a988087041428f403b8ef20b6a01ccb57151900d651180928067186c47f40298ca62a62011c3511525005e07c83ac802713ac0148a970026013454c89670942228423583a51492264c3168a53141a2a5404382730292018c4e883fd078e104c0378827006a1bca009c0171512091c05e816f0026008c0288a7b02be130446c844707fa1bcc22286730412061a011c0231512004c01c8033002e2c6454b84330fee002c3c44033863212ca011c013004600cc00b8029009a08f454c877b07ba17f424d84b91512092c0b78247017a2a5c2c0862d13fe2d7404c83bb045e148451b402380522a6454b802311162a1418a877b12e61062011c01300522a64219803b152e004c54482730056008c6928c2715d200cc00987ab009a00a454c8eef002e10cc6568cb5157612a467180bf116e37f476183831d4238f474684370196384402b8daf0ab2270a01dca950ab22a544e1402387f21bcc316831f13a1004e00b816f151202f43bc80750496) (ReplayFast.packedGroup 6 0x48c0a58b810b3202743cc88b502e2086430585670e0a002c3ff80b315c502e6436897512e60ab40d187ff00161dca053c77b01f6276c207814b10de01d437088a1060901d607d86e11036002c213401795262a5c00380171532089454a4017952606dc0038a8f152e005c30b861b014e2a6417c80750d860cb2053ca95026615a46e18c0f04922a34656811310be02446d68195152606dc69282950cee001c08b8a8f152e005c2e68dfd079e066454c8a4d0c26309c0e8818d0f56126c0bd8e3d1d42006c1c183dd097202e4205886d0fe611844c9862d027e286c1cd80cb03b21fdc116890f0ba2002c3c4828714ca03044d9856b0a8e15040a88ac300fa15441b28ce30e6e090c0dd4017822e2a3c5498007153206dc6d68e3d0266370c54a856902f606545068c0f04922a34656811310be024469282950cee07945618a0f16822a441238613184e06343d58a9715323a3400d838307ba12e40b784f110da38442aa80cb08c2258c0538a250b6a37f402f81d9002e243c0f941b7951e2a4c3bd85f8830b303c0218ab3184e09445c94177952e05dc0c24199953221b40614195951e2a4c0038a970f7a1dec0bb833e830b1dec19f4177952a164454c877b10da1fcc4ed88a702ee118402889eb13e6059c29e417b95122a3c549877b087904ce0bd8133000e2a4c5478185030e03320c2ca95000e2a3c0998a970f4e06120c3c1d1056a2a344a88a99031a126c54b8a4d0902016c25e886d090e04fc5d881d309122f2a066c77b0bf1022e75083830d22023c0e5808b09d23aec4038947184e12246078e11019a1d9c31381551c4d061654c81c9044105ee5498a8f02661204544413382662a44549814f951a016c12387bd01d60cea099ca8f02630c3454440cd9c22033454b40c39532293402f85b4801f384404b8a97181e003c06181310a61045e0038a970e122a3a083cdfd181e21ec1308e271c522444064889106ae1ed430f400f941e37f46db8241001d02f658f80bc801f372c00740c7952a16443bd8929117210a40bd403f93e216c43ee885a804b099c3d74007800e2a3c5498a8d018e00fc01280bf152a01dc083886f13b6045a094c587034504260d1880b10fd041e38387f30016276c37a8b32818f2a5c30b88a1036e0ab43868a89013a2dd205fca950d9603ec4b9853a807f02fc1f7803f0a4a1524364403f800e2a3c54980bf004a2a545488a97018e2a24136803e818f0c7454684b9031a152400d810700321f341a980c70ba204fc0d24107952e1dec35285f910de08743fb40bf952a001c549821e810722e41f8892a807f2a4452687f3081609443ca803f032a069c11981e10dbd001e05f8b070d560424547802515262a5c05f80830a260e0c6e18a950ad234946d68c0f04922a34656811310be024414a86771bfa0f3c4648ac30a1e096c54887a1184e2a242a4807f04c6120c71e87f31d860f7c2808e1112c6001c08387dd121a09644f880f7085a002c2fa85510682068c13c88d10fb1001e5488743152a1fcc3bd89d3162604a44c6897f145228bc2ed8701138e21944f98aa5030a08543c8814710de14ac003412995222c4c35b8a9513a61fcc3bd8519096a175c55c8495034627cc3df85db132221940a78791118d04260418a93017e2c1c0848a970ae22a3454980bf0a922a54041807f0f560714547802504c6120c71e8dc30ad234946d68c0f049232b4089885f01220a5433b8ec31522232420681990f422b0c7468a89184e283c5a085130a520a1c7088ab30cf62cac3118db705da04a2084c3df0266146c0a94083817e2c1c3558187004a370c54a8569017e34946d68c0f04922a34656811310be024414a86771bfa0f3c54788c91586143c12d8a930a92098c2898a910f42309c5448a97090638f47618b0707063844041810713e20dda083cea11d1a303c1248a8d195a044c42f88c91586143c54a85691b8636b404882950cee283c5a08623021203b4702894705da1d9c59580c9050e2992041ca950ad2370c6928dad181e0924089885f01220a5433b88c91586283c5a08dfd0a1e096c54887a1184e1fcc76184b713a62d54750825d0f56041c71e820501b203842d084e70ece0a1c4a38ab30572020c59581de840b2a543f989d304ba1dec17b87c502a2176c1d9892d124a0d0c3df898f1306263410684690e321c044794187952a00942b48dc3017e34946d68c0f04922a34656811310be024414a8677151e23245618a0f16822a443d08c271526152413187f31d862a5c2b88187040a0fc471e8e8d02f61eac1348e110cf6188c07689470ece25b41768b2b15660a1c52884e684d31fcc48689a884c71dec30d87ff00160a2a12ec961137d081645c8262833319ac4d441878c3a129a05fc3df1489009654a80bf151e2a4c45c877b1252061c5478025179229a454441878b2210a40bdca950b2203ec4ed82050345050e4f88ad4804b02fc0a18a93004a2a320a1ca8f15261dec2fc80bf152e2a4454983f1151e2a540e88143151e2a443d08a89078202fc54b817595222a3426087a11512016c5498a950b8624a42c889db155a0fec3cb8ac908a6168c1ec414393b6050c09e40bf817e0ad42a48a8f12a103d63a680f50ece066205fc0bf152505960bd84e6827b03ec4ed8888817f2a5c05f8a95043d02fe5468a95063a)))) (q (q (ReplayFast.packedGroup 6 0x95a017ca8f002e2a4c017810b0ef617e2017ca93001a2a5400b8a8f00ee021443780fb152a001c5478a93002e2a3427a800d152e2a4403b808510de34940e08613184e2a2430d86170706089471e8a4d09f213742b48dad0aee303c1248cf9012632b4089885f06ba19b41b189371b86283c5a0831d0ef6126c3e687ab02d6006c3f980830816002411f89a7008237f43fb83fb19c60bb4287800b043a38147468529050e17b43178891005e017c46a8a1b06d61e244d989eb02a214f420a8345126a23d435d823c810b1dec2fc4017952a00345478a91152e2a4c0428a91152e2a4c54780890c360e747468199001a303c1248a8d195a044c42f835d1a4a2b0c2e68dfd0a1e2a542b48dc31b5a15dc67c80930cda19dc1e78a99044a38f400b8e0505da2cac6718cec81132a4c547877b0bf102165468a99149a1fcc2058a5313e2286c3fb800b045a1e2203cca990fe6276c0ee840f10da25d415686e1001604a2017cea11bfa096c04c82610c46251c01740739d420e0c34888071c220212038c8070209016e04c894704b60a4c34f8261016d015e2ef883680972a543f980ba808f0a8c02140398386177c138401f952a1fc42d4400d801a2a3c00f80c71525007e0068a93152e001c00f804703fa07ec54a80390a922a3c45c877b151a014c02581f90286034c56e404b951a0a5c140404795262a3c5488a97001a1dec3d085f903a22a241e081748073007c003804715262a3c3bd8a691512184c22a82230071011e54980470c3a003454b801f000e2a5402582b1056e00f47468571181e09245478a910aee2a34656811306c61d4c6d68db712ca349467c8093052a24dc3d98141125202843d58ce30bda18bc1c080ff1d860fc404188b900ae07e448f4057870638f47508e1101f1012e5498897008f2a3c5488adf15122a3402d8a930ef6001c22a8223008e0234039854c808f001c547800d15262a5c00f8a910ef611543e8822315be2a24546805b098222d403880b301e500f654a8a8f11721dec2f189290f9203f45198046803f003454b8a9911162a3c549877b150a21b42cf400d801a022c5478007152a2a34549877b007a014c00f803d14d201e200fc0fb13b6015c3de886f0d1a2a2430b87fb081e122402d83c1027a2d2c4e08a99170209541fc879909c6083c00f804a80f32a4c547877b087a2a2202cc7091d1a005a029c24706920f9a01ecc0f04922a34656811310be02446d6800d000e2a4c6928295152a022c5478a970ef63b0c6fe8a9119f20d740908adf013a2b0c71e8a89184e13b427185450a7e24dc1e083cf00b22a4c5478a8d000e2a4456f8a890782016c3bd803d0d1a2e0402283e114d900f6006800715262a540458a8f152e2a4404e84d309da2b7c01e805300f1016664b80fb16aa01fc4ed82a300862b74746868d15de048c59587fb091236dc1208b4b01d23a840258b691c220cd42ca80f50c4e14ca029ca89151a13041ad8053096e076402c848880f300f454687ab1bfa303c1248cad0226217c0488dad001a001c5498d25052a0d745618937079e2a540458a8f152e2a4456f8a8900b6027429f854509c613b427a8c27024238f476184c106b60f6c02980cb1c2219ec03c8287071a09043b38947057203b4044407983c6130461e8c3b121e04dc367827f00f100f65498a8f0ef6048a00bcea10706046a006ca8f000e005c00681fd03f61e3c4a8400d8116003454a8a8f152603ec00b831d152200f454483c10f7a074430b890510de2d940b9813c80b30f842cd8073115100f65478ade801b005c5498a8f0ef6001c00681fd03f61e3c44b85f8801b00340988007002e2a4c5478a9100b22b7c3fb83e1151a016c18e8223007a01cc108400d800e005c5498a8f152e2a44098805915be00341118a4b024e0f0418e877b0ee2241405c8b130e8611a40ff863b080902865478adf184e303c14380cd187a18cc44e400d951a130402d88b500e20234079800d014101665448a8f061900e6546803900b20f8436b40179526022c5478a95153204cc54a8a8f01162a4c54b8017151e0c34544413381f61a644ed840f10dd04c62418a8e8243120c547403d951a2a2402d82230a9a006401e401192222a543a685a10022163437f83fd087628c42a84117828e1bc205bc0b7013d0336607828702c902e654a89d30401022e549808b0a920cec4fe8a8e81670c8c4ad408b81162a4c547814f0261022e6928dad181e09245468cad0226217c0488295151e2a4c54b80b91c7a02cc7468dfd152a2a4467c835d09022b0c5448c27126e0f3c08b85470a82022c5498a8f1522120454481870199022e64b88cd0f4e0a8c0e886170332010c0f48b2b1d4236dc120838304b6046c3118e0515ae2ec4045411795262a3c3bd833b0bf102e654c8a95152e089454940b3952e1c2454740a7896214ea050c78f112e02cc54a89d315222a2405387950bee251401187fd14aa290c2c187830c8e02841ec40b381e609ac20140a7952a1fcc4e98a91151208bc3ca85f7128a1ff43cf80a10f89005e04e8a691521001e547800715262a643bd801710da17e203aca950fe62a64205877b00ea16444ed81970dc222843758051113227cc0b38120802f2a5400b86ca813b2a3454c877b09022a241e0805b01722a6454684811512029c526877b08c2) (q (ReplayFast.packedGroup 6 0x1fc3d581c5001a15a46e183970cee36b46078249195a044c1b18a0f1682120c71e8adf184e2a2426984f50fe63b0c3bd802f1522006454a801b1626029a017ce8d0a520a1c1c68db705da127c12d862301da251c2c889db1132026402885af1c0a37f42f1879b0075006e54a800d151e2a4c5488a8d152e006400d87910f2e002c01e803f005e27c41bb402f95222a3c5468c0f049232b40898adf184e2a543f987ab005e0e343de80cd04060a1a017c02f1d1a2a4c548801b0f2e1e4454a800d0ad2370c5478011000e005c1cb86771b5a303c1248a8d195a044c1b18a0f16822a5c00c84831c7a13d47618db705da127c12d862301da251c4ed8377013238146fe804b09ae1b9c2e1810105d622c4419883506d617c458a403f952a1fcc07d89db06ee1b2c29d87d502f205cc2ed893f05ee20d4496873d14860de2017ca9500321fcc4e9825d014d006e5478a930ef616ba008c00d152a00643f98ec31526005c18e8a8f152215dc607824919f2024c54b877b1b5a2a34656811310be0d741b1866d126e004464b8b550416031c03f89db05463a3471e8dfd07be144c28787e3003e00bc0708711030a002c01f8d2516560bb400d403f951e2a54549800d0ef6005c18e80191d861fcc5468c0f049232b40898a910aee0d8c6d68cf90126217c1ae866d126e00445aa80c700fe276c64b82a3041638f400f802f04a2309c07084e701b2085c0c7402f8a262a541ef85070b2236b417b80d502a215ec1d9806307320e34216818e803f02fc54740119b5a2a3c5488577181e092467c8093151a32b4089885f06ba19b400b8363126e003454a80190fe63b0c54b8a930a2600bc022803f0f2a002c5448c270ffe00440e2801f09062a3a00fce3d003e1f7452b89f101ee19ac02b401f951a1eac5488577049233e40498cad0226217c1ae866d06c624dc0c78529050e0e32008ca9300322a545478a8d001a2a5c00b8ec3181e09245488577195a044c1b18dad19f2024c42f835d0cda24dc0178045007e002c3ff8795184e3a343d585691b86283c5a087f3002238f400f8a5713e21e244348863099e0bdc2d084e70be20a1c57b838d135236dc1768dfd093e381412d80990c46251c04f887b1c22386a00fc02f008a2a3c5468a93001a2a5c00b80191d86303c1248a910aee32b408983631b5a33e4049885f06ba19b449b803f00161e5461380111c7a3a3428987ab152a15a46e18a0f16821fcc750818f07060f7c1c68e1113b603340da8929003d015e3c483410bea23440d1840710221f62008ca9300322a5400b8513151a1eac00685691b5a2a3c5488577181e092467c8093195a044c42f835d0cda0d8c49b8dc3141e2d043f98ec3152e24743e88411019a37f41c6850f07be004470882ed032100fe54a831d15221dec1488e3d00ae2a3454a87f303aa00fa02bc0570e8616444ed86b5022e0f0a02bce8d0a262a542b48dad1b86283c5a087f315223a841c183df0fc638444ed8711036a135c00f4045952a0064549821e805f2a3454a800d151e2a443f98a93152e274c017808315221d0c54a83c3028e1644181402f952600645478a91002e144c18e8127005d00f63f9886713d61e22017ca9513a61fcc3bd82f709ae060454a89d30fe60bdc3e285db076624b449282790dbe0d0c10681fe803f03e46fe850e8033005c2a480188037338c5488a9714ae00343ee8a950ad236b45478577181e092467c80930226217c1ae866d06c624dc6e18a0f16822a4c3bd80d901c20944388813b0b42139c61387910f2e2c0400d862f0602216c448893513da381c5158dfd00b5006e671800d152a219c431886510d215a46d68a8f152215dc607824919f2024c089885f06ba19b41b189371b86283c5a08a9715261dec17b85a109ce04ec1438b01145618bc6fe88911c0a016a00cca950fe62a540038a8f001a2a4c54b801700360c7401783e50a160f5421c8523085a007c00c8513152a164454684b90ef627c419b807f13b6020435d81bd01aa2a241b085b105ee11ec11181c300de00844304019951a12e41f2849b0f9a06344f880190fe60d8415d808102b22a240b5859b1156011436781ad041228dc50e812a803f007c546401b807a3a346568c0f0036325c0178e11152200345498a95152e0e0c75085691b5a2a3c2bb824919f2024c546811310be0d743368363126e370c5078b410416031c71e8dfd0a1e096c311869119c633b46928adf16562a2461382ed1c0a026470d8947020e01c201ec01b15262a545aa8a8e80372a4400b83ef001a2a5418e8a970a261f8c54684b9005e15a46d68a8f0aee303c1248cf9012632b4089885f06ba19b40038363126e370c5078b410f9a06344d38ce31b6e0bb424f8d2515be096c5448c270036007c7468529050e2c0431788911c0e0264149803d1c22386c11184f101960acc03984831c7900f65278e3d128e01cc3a680ab0195007e54a8a93152e005c00383ef001a1fcc548831d0a261f8c547877b13a6015c01e808308aa007c3e98145131a18ec31e837c81071dec02b8a950f221e5c00587ff01060bdc3e285db0f1224b4492898f131a1b7c262401f8c262a2454a831d0ef60bdc3e2801f0bb60ecc31e82790f7e21bc0e086b30d8a0b3c3d840838ef62a543a187d3135a2c4c0ff8a290bae0dac45e401f803e) (ReplayFast.packedGroup 6 0x2a64549800f152e118401a81590d762894139862d12e2286c50f801b091a05043bd8481149a264c1c283a106ea0aac4138557137e26f41a5820d006205f44f9860502321da43a28743085e00b449a84bf11ea177440e8a61037d0016548816f00a60e841bd82ab104e155c031834b0082026c10682290c0a1d7c3b1875b137e26f43cc817d13e62c64552827d034a24d400280af034e060c530819f035e22aa012c30d1511006e00d8a91004a2a4c00384a915322a5c13983a1005221b43de4029953211843658035037e0b5a012ca8d1532003c549877b00a6001c2548a97091e17940d9803508c221b42fc401b9526003c54c877b151a004400384a9152e120449e8a89024600ac13983a10036009400383a104e61dec54681230952123c25c83dd09e201f434c886d0c59009603c802705ae00a40df81a90372228401a83db08c2017420f40118e122a5a007cc0f04922a34656811310be0c346138011192e0a8c021856b15261dec54c814b000e34942418699158638f4436800f055e0b3415481930cb1003e0078019800e0a72007cc0f04922a34656811310be0c346138011192e0a8c021856b01220a6406f8dc31d862a5c38483831d1a2a640128ea1000e11843658a251b5e37f45078019079e036c2988061001d00be00383a1152e2a4c1398a990ef6293449e802f0c3621b40e7862d0a5a1abc2e583430e4a2292017ca990dc20ab4005872b083e254c01784750065004654b8a93000e09cc254830d151a2a64012877b00560e842418011048e05bc01d81d10c3621b431684610072289401a876f06e61aec1a182c7095e172c10687f7137a1cac30289f302c216940a6403b95261dec2fc4011952e2a4c384800709062a3469283a1004a00ac13984a91d1a2a64548893d003629bc15487bd03a221b4008403989522a6423085b5006a056458b8557104e0104169402f95320ab411f81ce80531c2449e801b023e1bf403e4025861a2a22010cdaf000e303c6db815d1b96066c0ad401b95321dbc18f82cb0fc21bcc28d82888033037c0e640178f0e1612008cdfd181e09245468cad0226217c1ae8ac31556338c6768b2b0cde0f3c7618a9115322a5c526800704e60e0c1d08ea103ce11844c9862d1c7a0bfc031820d03e2370c1d6811b1c0a001c3c384c90876276c01a8daf0d7636dc3028dcb0e8a1fd2006cdc302bd001e0068a950032001c2a489f106ed00365498a8f152e001c54a801700520042003ca95001a15a46e18a93000e00646928dad181e092400d8ce303da0a5433b8a8f0a92120c71e80171d8613d45468cad02260d8c50783831682008454a8019003615243f989d304ba029a010c0211b6e0bb424f802302a6230409a40239d1a3a846fe8e05021d00866718a8d181e0924656811319da2a4c00b8a9500fe1eac3f98d2507e6099c49d87bd014218f444e401f928604b200dca9515262a3400b801b00fe00440b78a99151e1dec02987f3040d006e54c8a93151e1dec2c08dad001a370c54980191a4a303c1248a8d195a044c42f8a8f00222a6454b8709152a005c03f877b00a603ac6718b9f1586283c676805d007a03740b784b9091e008405487ab0bca3a3420583dd070615a404882950cee089471e8ea1038a11843168a2503b237f448783cf00362a642308a2503c60f742a0854700be030c2da89dd0092236c2268737068e071c1b8837f06ce008c032401b8bf2184c6138287004a02f200cc0070022006c575804d152a001c008801b002e2a340b78a8f15261dec017801f0fe60064103402f951a07ec0fe80c100fd006e5498a8f152a2a5c0088017003600a65468a9904621dec3f9866b00fe169c5a2805303ae1ffa00dc01b151a2a4c00b8a9500fe0044547877b1532014c0b787f3040d006e5498a99002e2a3c2938a95001a15a46e18c0f04922a34656811310be02446d68011152e2a4c54c801700fe2a3c38487cd097205bc3bd80531a4a0a5433b8ce3173e2b0c5078b4119da06340ed81e300420f741c187ab09363a347508dfd0a1e17e40e8861310da2a24613862d04961bfc487828704ce0bb4115805f018616d44b188db00ca01a4024824d06de0e2a00bc0070022006c54c8aeb002e2a5418e802900362a6418e800700222bac2a483d480531fcc4ed806d17760eda00dc0a3002f004400b8a950fe62a4c547877b151a05bc00d802f0036001c5498a8f0ef6004400b8a8d003200a454a801b0fe6274c12e80a6805f03ec2c889db037a0f7c5788add15121b2c26181730aba1df417883fd03860e22014c3df0a262a5418e8a8d02de07ec0fe87f30b22276c1bb878b09862a2445a819d163201540ec86d7038609ac17b84d700c60ecc2bd401b800e2a4c547877b0022005c0fd81fd001a2a5400d8a8d0a92030200dc0fb005201dc20c40198446091c1a48454802f2a345498a99152e2a3c54a80170032005c0088a93151e1dec54c8a8d00a605bc54a87f3040d00665a38074802f2a4c5478017151a12e45478a9715261c241ee80110ef6014c0b7800d152a1fcc24d818d0bfa22d42f2802100ba00e417b8789136626e40a8862d082a06ca00bc1770f7900465488a97152600345478a9500321fcc5468263003600443ee8a5713e21b0407b866b0016015a008c0071522005c5498a8f00222a3400c8a950036))) (q (q (ReplayFast.packedGroup 6 0x665448bc8802f05043f98027021a0ff4407401192f217a447e836c801b038c07283830019003e0038c0f001e131c557400f9b8607d2006c00d001e06aa000ca8f00022a2418640099c220022007cebb03150036761808e801319e404b400584762a62001c29901bd00060028003152214940008007151e0f7c3648b0509062c6a001c003151e003454b8a4d000e00140008b1b02820e8418e83af1526006c3bd8009004a0cfc34c879103a221b444c84cb100a1b641b6853904fa08344c0825f0d7608f450285aa801b2a3c2414001951e0014001854915261dec00383a10a8a14fc00684f509ca13bc26a8a8d048e05bc0008273001e2a340008a8f000a000c54b8a930ef6001c1d0800d09e6006c402820d025e0cfc436872112b20294302400f844e13ac34c868d10da1b2c4ac8a3b066600440584001800a2a3c00184f5152e2a4c006816f0ef6001c1d084ef002e0004511895d15262d8c44f87f715ba1cac192400185d200040078a928003000427984d5038203c40fb4001883200045608a6d02b205a2006ca8f00062a44002854909de13cc26a8007151a2a5c29f854507422a4c00d8adf0ef600341398213025e0f44346886d12b2052451d833300230dd408a400d951e000c54b8a9115261dec526895d115a227c56e821d0fed000e008800507be000c0ab8a90800732b46078029192e0a8c1248a8d0226217c0028021151e15dc4d5809106c60a640088e11152e0f7c1c1800704e6144c7468ea11a4a2b7c6138483003a38f41d7831d074200640ab8ec319c6370c06f8cf91656003459a802f01f2389c7148571003e23dc47e83430006008c0d34029804200141ef800704e6144c00884a90aa226040d081b307be144c18e804d084210ac4554023841a227200cca930ef6004400c85f8804300140038697075e009200bca93000a001c00b87bd0906185c1d78a80803f1e1c48880a907fa162c49340119a4a2a346078249195a044c0168005063a2a4c5478a970ef6001c34b812f155a1e9c1d7861707420094289827307be0044390872d0e5e1aac5828bc304be007c549877b0a0a25e435787d50a75007e1b688050292083430285750d760da420b85090b7d00465478adf184e32b45498005063a2ab45468a970ef6048c346853f0a8a001c34b83af004a00a464b801d181e093c124811310be0e4c0488d2515860a6406f83831d1a370c76183a11c7a33e4595800d00462a3c2f18d25181e09245468cad0226217c002831d000e1a5c1d7802507262b0c549877b0d1a093c048829901be2b7c6138aad152e048c0148c97003a2cac0068dc3166a33e4761800b025e185c71e83fb003e15dc671816d0022170c3f9892901f61b2c2c889db007a04240b9882f10ca25f2008cc0f0546370c0038daf02b6008409280111c0d008e6fe836d04260eb40aa825b0046188c1ff80ed0c4e251c0648e110ecd00b60f28ac3152205bc0028525155233ec18e8a93151e2a5c3bd80070a9214fc2a283a11d8600b4746851304e60e0c1ef86ab0e26338c0fd8b050bf21e2c67684db0d1a2f0c6138d031c7a093c70883bb1b86037c11c89f9166a003401883df04e6144c5468a9102de12a42a88ac10f26260436d81e30342108c4554031992e0a8c017825b0c4603b44a387671c4e24442b880c902aa1274011402f95261dec6928c0f02ba00841ff818910b100b62a48a93139a154c4af8adc802309940088b42805300141ef800704e6144c1d08a8d0ef612a44c086bb01ae013c03e85e3006e2cb438e871f116622ec2df4025952604bc0338552803b303c023401b95260fc43bd892b019e034420c4011865e15ba007c5e30ef613fc0f54005951e2a4c54c800510da1ef2002c01b000e2a5c0078005053e370c1c38e3d091a3b0c0a08a8d195a303c64b82a30492044c42f8091153211843ce8a251b5e37f46718ced173e19b40088a9119f62a7468180df079e349411a821b02b6381402c4011801e006c246814115322a4c002879d1b5e303c1248a8d195a044c42f8091000e2a5c1d0837b002209cc23082ff0db200d46718b9f0cda33b43bd86bb041a181414f88990996286c4de89f3165e18b451280631bfa370c1c38e3d1d86325c1c18e8d1d42120401787690e821d14613855f14b620ec1cc80df141e2d0405e85790f5d006e5498a99003621b43de401b95322a4c0078a9708c228946fe8a8d00221dec002801b0246001c1398cad181e325c15183831d1a0924089885f01223a841d0801d000e0e8454c8a93152e11845128dfd1436287c54680110c5a006c139877b000a1a346568c0f192e0a8c1c18e8d0492044c42f80911d42120452681e70186309c4c98e3d03e2010c17f80631b8615ac106800912b200d449986bb066e1ba43028ce30aea36bc4e787450d0619b459783990cee00bc2bc83cf0abe025200eca9119f62bcc00e8959000d007601a89330d760cdc37486ef1b5e0b5c2e4866d004a1dec3468007132a0f04035801d090608da012c4eb184e010c54e8d0301be0f3c692833f0906086c0058e3d012a3b0c24784b9136e17944d9806f0dee02d200dc4eb1511001654c8a930ef6001443685f8800b003c00d848d004a2a34008800704e605042548a9915261dec54b84610c5a289450f8a1b006a25c435d8159000a2a3400880070952) (ReplayFast.packedGroup 4 0xe6078249002a325c147885f01222a4c0088a9900022a5c4b38a49000a04f46d7800708d60e8438489870a5a09cc1a5877b029603bc1ca8e1104be1184449820d00c637f47468e3d1b8627c43ee8087102e009c2e487390d5e02bc5488cfb15e62a3465687b514d60a8c3a7817f19c618140018a0f0bda2bec3d782410012188c0058613184e34943178b43001e098434f809902720032005c77b000e1dcc2c9800b023a117a00ac01115322a5c000846b000e259c524852d07421c244c3827300c60d2c25480170ce1004654980010022005430d8617080e1ce40d8401595261dec2fc40119526000400d861b0c2e27c456a8a930036184c544800703a2093c30b80010c36101c4f88019010e2a5c3ee8a8d1522091c2898273063a0e843bd8011000e2a4c00d80190c262a240e8824f151a001c5498613151200ac30b80010c36101c4f88087152e1f74289827315220c741d0877b0b5e03bc26489bd00162f0c2e4847504be19ac0628857075221e400a8163034e177c00e84df09da091200ec8af131626242d540118afa06c423f825312a61abc2d780ef0cd6002c5e185c91266097c37780c510ae040c0b388750752069c08889a30022137c27684ba80372a4c3bd85f880332a4418e8001000e27c400c8b1b02822c1428989411379)) (q (ReplayFast.packedGroup 3 0xaa454986170c360be414180110b7216d44c98a1304be2a340ea800513e20002002c007001e09cc1d08063000612641548a97000200143ee834110ae17ec51c848508fa01ec25640118012002c00080070d16000c0e88a97058e0c84250400f80022a5c0058a99149200240e8868b0006001c1df80ad114500360048a890c262a4a005c00903a21a2c00180070a9207ba004ca930ef617e2002ca93000600142a4833b084900165498005061a2a22002ca990ef6000454b8a49000e259c0738993029607c2001ca8f1526000c30e877b0bf1000e54b8a930ef6000400380111532259c524852d0296000c0f8830d1511) (ReplayFast.packedGroup 0 0x2a3c546800100262a4a000c007001a000c0008a9700162a64524800903a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800000080000004640020000000000000a0086000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800000080000004640020000000000000a0086000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800000080000004640020000000000000a0086000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 85, 86, 91, 101, 103, 157, 170, 173, 174, 178, 207, 235, 250] 0x4000800000080000004640020000000000000a0086000000410000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
