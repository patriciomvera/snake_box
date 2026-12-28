import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45d89d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a23346588d)) (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3a473867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x104147) (leaf 0xc758723e)) (leaf 0x1de2bc5582f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0x1b21642b849) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x10a131) (leaf 0x2023f470881)) (.fork (leaf 0x19a2744680d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb6d66234)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c69893)) (.fork (leaf 0x1ca1a432825) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2844f88f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd55a3344)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61bc3584b) (leaf 0x13683c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc6b8d3)) (leaf 0x15a2a452825)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1c61cc35863) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1422741081d)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xced96242)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae31c61847)) (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7506a)) (.fork (leaf 0x16228448889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c428831) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbfd782ee)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be3646b857)) (.fork (leaf 0x1ce1a433827) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b124a)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xb215c23817) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14622c41803) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a432829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619431823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xea1541a815)) (.fork (leaf 0x10f195) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d439855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcad8e240)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742a81d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x4e01c)) (.fork (leaf 0x11318f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x139842))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbbd702de)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd8daa248)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xb215c2a849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x110a1f)) (.fork (leaf 0x19a2444688b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb2d5e2ba)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469893)) (.fork (leaf 0xea1b434865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd259d338)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b234464889)) (.fork (leaf 0x1be17c2781f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11620c05803)) (.fork (leaf 0x1a625c49883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc357f2fc)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d875) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdf5b724c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xbe1642b853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043c871) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1622bc568ab)) (.fork (leaf 0x16629451883) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212423809) (leaf 0x120810)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0xc21642a849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5)) (.fork (leaf 0x15e27c4788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c4f85f)) (.fork (leaf 0xe21bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb8d6a236)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca1b432825) (leaf 0x107607262))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f81f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c5786f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x124818)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15623445883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc53827)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1d432863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd0d9a244)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2402803004003004)) (.fork (leaf 0x12e25449883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x109145) (leaf 0x11e80c)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e638c69873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdd5b324a)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xae14c23817) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3545a875)) (.fork (leaf 0x18628c41803) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61b43584b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c234466851)) (.fork (leaf 0xe619c31843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee15c1b817)) (.fork (leaf 0x110197) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1cc32855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x121892)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1aa33462845)) (.fork (leaf 0x10615d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x2023846f8a1)) (.fork (leaf 0x108a0f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbdd742e6)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xde1ac2784b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12589a)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x118a2f)) (.fork (leaf 0xc21642b849) (leaf 0x12a824))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023fc778df)) (.fork (leaf 0x15a2744888d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4d62234)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xea1a432845) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd45a1246)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021842e851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12222408809)) (.fork (leaf 0x16a2644a893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc29833) (leaf 0x128649276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11f80e)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3345688d)) (.fork (leaf 0x1822844e899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b924c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043e879) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da394568a5)) (.fork (leaf 0x14e29451883) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xce19431823) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2744c895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc7d8830e)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b21e42c857) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e470881)) (.fork (leaf 0x15e2444788b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb7d68236)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ca1d436865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2fc5089f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0xee1cc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd5da4346)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822fc5789f)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1922a444809) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61ac3184b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc548a7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae35469893)) (.fork (leaf 0xd219431825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d416825)) (.fork (leaf 0x1b22844c889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x122814)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2102202402803004)) (.fork (leaf 0x1a22c448889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x125643274))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4e891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdcdb224a)) (leaf 0x17e2f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe15c29817) (leaf 0x128820))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1b43582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a233464851)) (.fork (leaf 0xd619c31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcbd9031e)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x5602c)) (.fork (leaf 0x11718f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbcd722e2)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xd9dac248)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xb215c2a819) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x11a804)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1a432825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39857) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x123816)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d236464889)) (.fork (leaf 0x1021842f821) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x14620c11803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea39462865)) (.fork (leaf 0xf61cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc4581300)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433865) (leaf 0x134838))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ae1642b853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043c841) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21e434865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x15629c51883) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1c61ac32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2744a815) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc9d8c240)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x12b826))) (.fork (.fork (leaf 0x760d419823) (leaf 0x7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1101df)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb9d6c236)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca19422825) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2fc4f897) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x114a27)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd7da8248)) (leaf 0x3643c85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19623c45883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb1d5c2b6)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469853)) (.fork (leaf 0x1ca19431845) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2744a81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xea1942a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd1d9c244)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a625449883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61d439853) (leaf 0x126645274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc2d7e23c)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be35c63857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4c821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e634c59873)) (.fork (leaf 0x10817b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12689c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe15c23817) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15224444809) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61bc35863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcdd94242)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10c15d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x6a054)) (.fork (leaf 0x14224446889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11d88a)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xea1cc2a853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdbdb024a)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21842c857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3344e85d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb5d64234)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219422825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd4da2342)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x15222414809)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc658523e)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a433865) (leaf 0x110619430))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1422744c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043f879) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da334658c5)) (.fork (leaf 0xce19431843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13a2340e80d)) (.fork (leaf 0x1aa25449815) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c71867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0x107147) (leaf 0xc758730c)) (leaf 0x1de2fc5788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xf21642b819) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023f460881)) (.fork (leaf 0x19a2b44680d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11b806)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c69853)) (.fork (leaf 0xea1b432845) (leaf 0x106605408))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2844f88f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3345686d)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd5da4246)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19226444809) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61bc3582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c728e3)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd219431845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x14227c1081f)) (.fork (leaf 0x1b22644a889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10314b) (leaf 0xcf597242)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x79072)) (.fork (leaf 0x1a228448889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce19c31827) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x20238440861)) (.fork (leaf 0x14227c4e899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdc5b1360)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1ae1642b847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18622c41803) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61bc3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba354668c5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2344668c9)) (.fork (leaf 0xe61ac33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2644b893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcb58f240)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x4f01e)) (.fork (leaf 0x11518f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1181df)) (.fork (leaf 0xde1ac2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbc5712e0)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd95ab248)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf21642b855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2744688b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb355f2bc)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1a432845) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d42a835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd2d9e33a)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d234464889)) (.fork (leaf 0x10aa13) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12620c09803)) (.fork (leaf 0x1a62cc49883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da39452865)) (.fork (leaf 0x1e61dc39853) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc3d802fe)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c48821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d85d) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5689d)) (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043c861) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235464859)) (.fork (leaf 0xf21a432829) (leaf 0x13583a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1c629451883) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd212423809) (leaf 0x120890)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21642a849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x85)) (.fork (leaf 0x15e27c4780f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb956b236)) (leaf 0x15e2ac4582b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca1d432825) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124898)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x129822))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15623c45883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb155b2b4)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635469893)) (.fork (leaf 0xca18c22825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e88d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd159b244)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x640a813024043084)) (.fork (leaf 0x16625449883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61d439863) (leaf 0x125e44486))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1be35c63897)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf61cc35863)) (.fork (leaf 0x14227c4e821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e638c59873)) (.fork (leaf 0x104a07) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12681c)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ae15c29847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13224444809) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61b43582b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e234466891)) (.fork (leaf 0xe619c31823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4207c0e81b)) (.fork (leaf 0x13225c4a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc32835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcd593242)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ce324638c3)) (.fork (leaf 0x10815d) (leaf 0x12c828))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x6704e)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c436851) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11d80a)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdb5af24a)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023045f8a1)) (.fork (leaf 0xc21642b819) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc778bf)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b435865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb5563234)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ca1d434865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd4da2246)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842c851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2644a893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61ec39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11f88e)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c32829) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844e899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043e841) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21c434865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c578a7)) (.fork (leaf 0x15629451883) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1b21642b819) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x20238460881)) (.fork (leaf 0x15e27c4888f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb8569236)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xda19422825) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2844f81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ee1dc39837) (leaf 0x140850))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd65a5348)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2582b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2bc538a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xda19431845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xda19416825)) (.fork (leaf 0x17a2844e895) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x122894)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b232463889)) (.fork (leaf 0xbe15c2781f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x610a212422843084)) (.fork (leaf 0x340580a012223846010) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61d439853) (leaf 0x125643484))) (.fork (.fork (leaf 0x105145) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844f89d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdcdb2362)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45689d)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61b435863) (leaf 0x114621440))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c234466891)) (.fork (leaf 0xd619c31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13e25c0f817)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x121812)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x5702e)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846f8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbd5732e4)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xee19c2b847)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e434859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10c151) (leaf 0x12581a)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1161bf)) (.fork (leaf 0x1b21642b855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b435865) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb4561234)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca1b434865) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc39837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x123896)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842e859) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x18620c21803)) (.fork (leaf 0x13a2644a893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea39452865)) (.fork (leaf 0x1e61ec39863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc4d82302)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c22844f821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21a432849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1662ac51883) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe619431843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x13a2540e815)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439865) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19a31461845)) (.fork (leaf 0xc21742a81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x760d419813) (leaf 0x87)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1141df)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba56d236)) (leaf 0x1da2f4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x20230440841)) (.fork (leaf 0x17e27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1161ef)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd85a9248)) (leaf 0x10f1b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc21642b855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x118629450))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb255d2b8)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca19431825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xde19c17827)) (.fork (leaf 0x17a2744681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd1d9c336)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16625c49883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf61dc39853) (leaf 0x126645488))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10a17b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdedb624c)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee17c2b817) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19224444809) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac3182b) (leaf 0x115623444))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233448851)) (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xce595242)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x73066)) (.fork (leaf 0x1a224446889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbf57723a)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x1ce1a433847) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdbdb035e)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a631461883)) (.fork (leaf 0xf21642b849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1da1b435865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xb6565234)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2844f897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd55a3246)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da344668cb)) (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x19222424809)) (.fork (leaf 0x1aa2744a893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xc6d8623e)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b1a1a3cac905e90d1670e84371c3d0d0e7498e95136626d409b412d825a294a093ca531526049a1a0cdef1c09057672c815d1cb50cee773833a867f294c1988126867b296c2a983ba82c30584778433b82c23bba18ec31d14b90cd62348a5a85671cdc39382b28667288450d8a6e864f297c4c88b2713290c962cc85848647167c1248586863f1ef4389431d88022b44201431594ae154c10543138f2a1e6453743119d2613f474a430f9db616bc76e41619dd6058477642e58f961f2409042118422295a16ec78716121e22169c81f052d0b4626a8ad109ad0b3e528880b05750ade4e182b684df09bc52e42cb917e0482164c3bf14b50b160b085dc857f0cc417e42bd8b0a298a15dca51125e1aca15bc47f0a5d01ee26884d900f613e409a42b382821f1438b8712855f282c4f8429784860bf2149c435086204d2146c28d14da08dc10b8788851b086c11e87888417082c52b428b940a2704519428993ea298a142c96512ce048213ec6b714a109b647c826c84df045c469826d91fa04da135c6bb14a109a639389670e25099e52b8791160e1e2a132c131026604d212cc58104af0f9c1f2811e84ab0a7c558829a822f2974467811711a5094e450891a84833c3478e41a98352357211fc1a91ab508b60d48d58845706a46ab4227835235520b4c16918cd088e0b48c64841305a4631420582d23182101c16918bd064e0c98c588403064c62b41ff832631520fec19318a507ee0c98c508337066c61b41f7833630d20f4c19b1865079e0cd8c3083cb066c61741e38016309a0d2c1a517a507860d28bd083bf06945e741dd834a2f3207dc0fb1759067e0cf8b9c83b3067c5cd41a183422e3a0cac1a1171905f65bf817d032a2dc20ebc17d16d9075652980a9039f119c09141cd8e4a1e3a0e5ca5b0a960dec1db41c1824e294a0d9cd751aee06be1be8a5a835335440008d52834f081c52b402994a6048c0148128834704f445488c314ba0224041419d974a2e9c04cc68d013229720cdcc2b028230b20c9cc4d189e06460c887290326297a0c8c19114ad065e61c8aa9187506066348c6b037905a662d815b18b9059e60b8c1517d62a845f6400b97b2002c0cc81a51822059c5e18bd317ca002c0d280fb1822059c6098bf917f62fac5f68be117a2069c5df4167980630045da8a97176d002e0d481af034a2f540cc8bc703462ecc0cf8ba3033a05a40c081970336059c0058f1b1e322cca005c00b1681059e0b38b4e8337066c5ac4197832e2d9a0c0c18116ed05a60b48b86833b06745ca41af97b22fa20d4c1a5033203ec5fe8bff17d62fb45ec8be517a62f140d3cbad174a2a3c5d3417d82fa2d6c09d8b5c82fb05f45af41a5979205645e5419981f6068c5d840fb834a069c0cc819502fa2e045c18b7b16de2dc45b58b5f01f62d720d3c1a1172106960cf8b9e8347068c0d0819d1725068e0cf8ba083432e240018b8a833f2e5c09e8b98833b05a40cc8b8482d306040b48b748303065c0c08b64832f066c0cb8b568337066c0ce8f191e2e2cc20cec00b167d066e0b38b4c833305a40ca8b7282d306040b48b628303065c0c08b54832f065c0cc8f171e2a2cba0ccc00b1679065e0b38b4a832b05a40be8b6082d306040b48b52830306040ca8f151e262cb20cac00b167506060b38b4882fb05a45a8817d03023c447878b288303002c59b417d82ce2d120b4c16902fa3c4c7888b2a82fb002c59c4169968e059e5268b428017292459a400980122bcc005416380122bc4005416180122bbc005415f80122bb4005415d80122b8c005400780122b3c0054005800a29fc003415b800a29f40034159800a29ec0034003800a29e40034001800229dc0014141800229d4001413d800229cc001413b800229c40014137949e292c5354135949a292453441219496293c533411f94922934532411d947a002a08dca35001504664388006822f21b400341158e5a001a088c71100050436351800682131a8400341058d3a001a081c66b00050406330800681ff197c00340fd8cb2001a07dc627000503e60038625000903de0038623000903ce0038621000903c6003861f000903ae003861d000903a6003861b0009038e00186110001037e001860f00010366004860d0015035e004860b0015035600486090015034e00486050015034600486030015030e2ed8008817f176400440bd8abe002205dc479001102e623a8008816f0e5c00240b5872a0012059c393000902c61c88004815f0e3c00240ad8712001204dc3870009025e1a78008810b0d340044081834e001203fc1a5000901f60d1800480f706840024079833e001203bc19d000901d60cd800480e706640024071832e0012037c195000901b605f800480d702f4002406981760012033c0b90009019605b800480c702d400240618162001202fc0af00090176056800480b701fc000404f80f60002022c077000100f60388004807301bc002403580da0012019c06b000900c60348004805f019c002402d80ca0012015c063000900a60308004804f00b40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8b61a48eca845708ac20e8e568457057473142098412107472a420982ba3982102c205041206cc6c04209885a363a102c41f1b3907fe0ff8205036635fa102c42d1b1907fe20f8d9a83fb07f40ff81b31af907fe2168d8a83fb107c6cc41e783ce07f40d98d7a83fb10b46c441e7883e365a0d4c1a903ce11546a041e7886e353a0eec23f03ba115469f41dd886e35320ecc22d03b2115469e41d9886e352a0ebc22b03ae115469d41d7886e35220cec19d0412068462181fe833b06046384195832a08140fe81e7187d06560c08c6e81570774055819d03b206540eb84488823010c52842599d76112c75e41c594c6171412c4165828207140c4816487ab0c140bc827887a706ec1e94001800210421dfc141090a05bc0b24173854a05cc1ea83be864b0c9453143af827a0eba0bac4fb02e90f861f08a628a2b04f404483dd0105062e0a081c303160592283c13d0ce90b4e40582d28a070c1c14b450194c628244b089f084d3050413444ff8f4208cc60b8c150dda1bac22b814d14a113c62138ad70851105e066813d014a0f741278416825707b455281ee824f049c09542b392ce0aca060c159018113be2c48a6289cf139c52f44ed8f1a295a275c78f14ad0ff61fe8a5c89d3000442244e5931e297a271c1630bed042e0858a5089c31acc52844df8d6a294226ec8d514b9131e4688a5c86b300041ac44c391a6297225fc14102c90fee1fd8a5c87ff0ffc52e440188022972202c40514b9100e2018a5c897b056c39a44bb827a020a087c10f14a1041e0838a50806f04ec01b4399800a0e6225cc4f114bd12de2768a5e8967057c2b144a78a5e2982251c1410e250ee61dc8a5a894314cc530449d82c628ca1e0c3c114b50ede1db8a5a893727d4531449993de298a24bc9f714c512564f98a62890727c45314125824a294a091c12314a512062c18a6283d304f433a41df8dc2294a004c0090c0106860f481df183e308460b8c1502ce12040ef8c1f02ce305460b8c210dd6300c6038bf117b20682240ca51027230046038bf117b206820efc1df0902120c0ef8bd903422fcc5ed81dd015606740ec81950892075c5b48a8316d5120e0ef8bed17e22f640d0448197d62fc45ec81a088fb090c23dc32b05fd0d9670e83651c3d11e61cd839d023d066652f85cf14be063c0cc447794ae07140c481a688eb245458c891a88e732843cd8ca288e3122c08f446f8012179430041298252294a0e6ca570f26073208aca5704ce04543cb81368777296c1db83bb06de00e409a444988922df2187c30f1dc111b61878ede83bf077c606419d833a2ea2055c0ab177111a610e87ab14ad118e3c48a5688c309dc555827a810305dc040827888bb387447f8e1e88b724bc1b6891710f6048222cc397122d115e3d4823b026e001409a44559a6e0cbc69a444d9a0a3384674444b8aaa296a107c20f14ad0fae0dd830505f50f4e18582f4877b06ec17a41e3889a23fc52e419b877a296a0ccc55707d5065e09d862e832722ac453812082d310cc2178a6c81f7371c1e98dc88017065c22581690326067c625819b00162f6407d8be103c6059c5fa400b83c6059c0cc8bf9181e002c614444b830231d20cbcc8b1912112c0cb8c788897067c6238201044607de0c08c72833f07dc22581df181e067c0cc8bfa889730940ef8c0b1802300c6118c17154630520efc19f17ee2f640d0c17d17b9067e0be80fb17c505f60ef844b08aa067c0d0844902f911560ce8baa889702ac5dd444994b6112c2248a5316f6192c5bc444b94ae2dec02c8b7888932de402b8b7a886f350c0038d44885b360c0028d84883f36441cb8d92883b393419a8e4e870b3ac41c28eb2861f0c3c76e859d1db50c3e1878a6283c33bf40b18efe834b3c140048f06833303ec5f381a5015606645e140fb83c210740ce80fa883b02ac5df419d974a06745288095174d02ae5da80ab176d106660a8c170e061bf409b44178116020a20ac87b125e18d4444441382b204d2208c37507360d62207ca6311520f82206ce930a0e3a52203ca5d080e2c7446a4407919a29721fbc23d14d9045652b8381022a1e2a1fac38f07e7028409a43f194c627bc58e89f487df161c53140ad884202b421343eb86f6139a1caca530db60e541f4c6e5026d0f8e1228247023d0f86503895b13ed0f5e35c8a5087ab2a4413c43c3836205cc10a81f0877f0a940b9827a876716941548276875f091c04143ab8a7a122426843a989f213ec09a43a78192032c08f43a394b60cd41e043a1912a227c09b439f94ba215c49388a9140e0e4a1cbca61073e296a1caca530db6041436c4393919e29721c8c599090e16321c7c295053601cc1c6c2a702690e2e74989a51d290e264858911026d0e1e13a8a8b04f10e1629f8a6082eb05d41684383873e14ba1c0c78714ad0dfe530853115b214aa192c3db0649015e02b8a5a840f295c52d833d0aa60c541db820701360df6038813485972304165437990f204821b6c8bf06d90dde77185d11dc90db643c891686d3230448b430f9db63b741878a0d14b90d9e52f854b0a5d0d964818901026d0836556820c86bb0eec52d435b994e32f21abccf5055633da1aaca510d7e1ae2095c12b14a50d4e46b8a5c86a327241a6434f8a1a29b21a6ca610a522b9c296434b8a5229821a4cec502be)) (q (ReplayFast.packedGroup 6 0x964113420384b202ac10141fb84b202ac0fd41e584b202ac0f2416784b202ac0b3452d801614b220ec1e1083908fe0f0823e8a470784291422d83c208b22aec5d30ab9156e2e9855a8413172c104422b8b9638fc11546438ba639aa31ec5d31cd90d8e42c836314b918ee1958502838f07ac01881f08387070c0e3811e87272974090844310960e4a31cc1d103a6047a31bc4a7157a1282319c3571a050e5652980f10c8e0e52318c335128a296c1bd84208c5f0c2c0dd81ea888722bc4588120887710ec2218a6c8c5b297404985ad07f518ae60b86eb182905f652e8df5068a05f2314c1c90c4f0ca417d46258656031c17c4623861606ec17e4621812602541c9461f90f6187649389168c370234153827a8bef16b42fb461986520bf230bcdbb0c2b367c6d345f39ba6367c22a452b866a0eda005c2590a56002c646821c8017068400545d394c239942468e6684b330e40bd8c3a83c3096453040ab815617cc528864103c113de27b85d314b9172e7218e410b9624f452845358376152c29a45798c9215e2309c47318f1184601f860f8a7a05e40f5460d8372180a01dc047007600da305c44f08a229b2304c931122d181e19a89450855065e32481968273305c09c8c148c0b0144301c03f006d16be52886e50c7616bc300cafd09bd16be2d78a508bff2bfc1a9409981321a2c18e42dd85ba295a2feca570f261c94231407f80fe04d22fdc3c90269170619485c08bf33a6c74e83111d023a1a2fbc0930bbd06562d082c482fb37f47088e2482cf05f40b381948beb010c31f81068be7078402180aa8be3369c6dd45ef99421ec465145ed821600bc083421d9942087465145eb9c3a111c70f45e99cea3a1a2f1cca10f52328a2efc17904e517762cd858c871338741c48e1e8bb705e426b410d86a604341c945d984b6097408f424f849a093c08f45d79bea37f22eacca10f42328a2e9cd5f06c635822e5ce4108a6390a27bcd5f10b2358227ac4f709e9053660b8c15029a054c09a45c98e3a12f22e3ce151c51170e7148e388b83072417945bf9d163a6a0f1c1e3026916f620e822d02c211b40fb833b044513d627a8a6c817302e408545b98cfa07a22dbc2f3156a0be22d9c399026903fe44480ff112116be31d86e507ad169653081bb06ff298429e837e8b2b1654530459d94a224dc31f8a510d16206427045958392154c1a54589901616222c8c299155a0a6a2c7c1210b02065a2c5c8030b131ce43fd44718b3211c20f9c1ed154e07ca2c3c15702aa29b22c2c635032d160e1528183053916063a38745024115fe0db811e8afb0ca417f457b94ae099c3cc8795066515e631b81968aef294440286e30d0a24bc13e457594a21a1c371827c8ae725744af81208ae3213427442258b8a174424c421f843e0894149456f8132294214ec29d15320a7a106ca57041a082a238c5af09050c8e244847084c70c8c531426184c6098408f456b86be0d622b4c189097d159e10a8219026915960538529810e0eba229c45312722972290ce291c560d147088df31bf90a2e52e89270725058e496816310360a2a273ca5f0b9e0634273451f811e042a28dcdf91c2514666fc8e0c88af37346f144559b4636da21bcda31b79107e21b841e889333ec688442d99f6345a15bc2b719c90e166688ce4869333446754203840632f20c0c18119310c7e63e8c98844f060464941e798fa324a0ebc1d708aa373a0ebc1b3085a36e20d9c1b303ae079c1138d66836706cc6d241d7863e075c2908d28863f0c7c28f8d12863f0c7c28d8cfc863f0adc28c8ce6856f0adc2248cd2856f080c1c28cbe840707ec1018ca883f706040fd8c94830307940c08c7e81130adc5304083827a0324044825d01050c3e3d0823308ad09063a2895f02821c9c38d831e82fb05f4294419582fa301c0ca8349183907960be81e50482302211fc23f061d148e11f8522883b107429145639d1e3a822b0ce911d3d157e7478e9e8abb39bc73f455b9cde39f22acce3d0455155670c8e2e8a93386c71645459c3238b22a1cdef1c0d14fe6e18dd88a7337146ed4537840a36ba0d4cd1d035114ce68f81a88a6333c4683452f99e63422296ccc919b9002e0058cb48a57002c6594529980e07920bec52902fa2f7a294cbdb17e5069677a81a484473bcc0d242019dea3be20fbcef31df1067e0cf8c9c8343067c64d400b833e002c64f419d833a32020cfc52903ee088c10081a1033e3122294c19d190d149e0ce8c82834b3bdc0d241619dd20582187ced9061d148e76b830e88db3b4c236423f9d5e08fa20ecead047d08b6754822c8457392c11542099c9208220aece4702ba1074729415d82ba397a22acdb5085b06cc6d042059ae208120ffcd6d03fd07f66b481fc883f35940f341b3844e107c2168d63036635e2216c42d1b0d107e20f8d94835334c40d441dd9a5a07720eccd2b03b110de69381d6844f148411384371a4a115469c4437886e351a290cd0f0a3f33e428dcce30a33333c224ccbb070b3294101cc9103f7060463d41e5983606520c0c3490302080c0fd8c3d183207920c0c18118d90d26602824197b62fba055cb6b015507865b480aa834b09040d281e11e0506960d28f0a848309041a481e11e010d260d28f08847f08fc76183851d7108fe1a48ecc845b08b476083851d6d) (ReplayFast.packedGroup 6 0x1ade05486b68bb71a6c6df459f8a7a176a131c5c507b6167c15e8aeb04c51c36243848083cb07940b3862b18051c2e53084870bce1692384ca5d124e0d4a2bcc87b0af11c1e2d6853d02f21b6c19184d68e0b07242be43bd860a09441de45cb807e172a038c441121601c203dc13506c201ea381c37b0b9e191237fc0a908411be60ec8cff1a290f661ec811e8de701f409a442188422b6c2114297860a0a5a293c52709311bc60be815c877f05bc268418d831a0efa0ecc55d03b106ce2ae81b283bb15740ee45338aba14ca0d4c55d0351075e2ae81d68ddf16b40bc84cf15ca1342293cb11092d01c6293813480df01c403781f08b83179c2e046ed84ae0af21efc3df115a2972374ca6108fe1b9e29e84a68dcb063c279404f809e016c21046e1860a15f236fc2cb028215aa36eca51126e18fc27042af94c622a415746db82f20c14127808b04e51b6653188b509311b4e40287fa8d9f05dc27d84d68d9b117470446c78b5a09ca246c48d14c118a632485848b8318a454e85c08d8332843dc8ca28d770d5c67f44fd9d263a544da84fc8bf7371c6e480fb0bf5196632c8a5c852b1f042ff407386560a6c03982948d730a9413c46598cb209ba35bc32b05291a3e04e868e8d6b0aa41518a6c8337296c1e08a8703351ac63e287c702410e866e383a11b911abe14e82a507e915d652886a115ea15d2356c6f90dfe0d0a2aecd23063234820cfc55d033e1aac64b419f833e32ba355cca11946323c5608c8c8d53377c6ee83df115a297227ece9309fa3a5210dc6ed0de604da10bcac304e103160df80c480cf086c10b8a6c80c704d41c6809100bb018c033805d01811a9e63c831f195632b410e8c8d03cd0d1e740898d1d050bde1a382f68afb090c2be46a582ba14667128e2708ba382428c4059860e0e9c17a405780b2015c52946a387be22a452e46a194a21a1c37183d6845309e4548827a8443088411482928d3f1bac32a43c3860a0f0a2d5c5ab09c513c619a8945052613c231ec2f5153e0bea240ca630b361202297c52f19c233b230cc3df08e9042626f810909c1156e0e48618831705c40c544f79b8e22746e4422b845613da0fec22b0ab507660ec81fc83430684657455d833e32c227bc63d0ab9081631e8e7a83ff07fc27b82051b611a760ff8dac8d3707fc6d54207807a081a2b5c479023e0c8c2b54605866a1a5a2bcc73b0af10e560758394818b0314302469994c6281c4ad89f0875f0f74053808b075d13f628884fc800312241ec835f00011836065860c8c6f18dc53044a38f7a1c5c39f84a2863f096418f46979256246a28fc51f14a11a5651184968d23282c24a44918f82120a184c5810ff5082671c8208806f014c01b430186120c045364253818e094c528425586560952247c48f0922047a129c92b04a5192e06680cf023d107e20f855a84ef0e2c52f41fb879a0f44536412d83f6080c1ad821d1919016602c864b14ad04a65298129150e04b202ec05d00c209da321ce2502bb190c71a815c867f249c22c413f827e1bac529406d94a6015419f406780ce01b413b406380c601a413b468f803e005c195838e8d1b294413e8af507ad1a2600f801d182e30540a6813f14a218ac52945c38b860822341c3110686297a1e8cdc707a237221e6cdc91b8e0f3452d43d187a2296a340c8ad07b629722acc4e906f321ec1bc448194c6120456f84ee89eb13d45ec81671806300431580c717d6079227aca5117da2f642ac41b9836a06e408f415189ea052c0a883a88cf702cc09a406584e6019413c467799d233fa33aca5117da1562339c041043207d21c6c2a5071919c649388a90c3e19be1b6812087230f6c2e2839085e70bec54e82f28cdb22d44a284748cd7296c0cd8ad306b915ae1ba83d90ad519a652888190ca9199e51183e08ccb0cac15485bb01520a6a30ec8a90c391956528892f0c7e137a327c8a91256245a1a7ce931d2a10341a742398caa246a11ac235047229b227ec4fd0a1e297c09a89b30c9d198e31e8e788cc302a4212465f900e26ec24e465d86da245c43d82e48cb7024c1cf46598d0e04da32ac917066a195232bca5d06c21012145c093012a0a2a212c42715a6109232ac39700790df60f881c706f9194e1b78134880b29742028a8d07fd15be1b08134862b24c448b403d94b6295c026855306ba00f418a41278096049a04ac0950add0e8e1d1891a8ca3000c22081348c9f000c09b464d92fa25e20b6c16d0ae30c5c13944e9925e245a1fec8790ae10b3e498892707f907be090828510be21e427441c1874611d2098ca510c7e0b3a01ac035005e07ba02fc1c100be048a08cc131005202b409a40ff912203fc08c81368263294c098809f025108ce6508ca3046608ec09a464588ce02a421043e98dc60fa203bc1eb00ee07b2316c27300f209da2ffc8270b151456053851480b3016452d45d380d2018c13845cb837207aa2acc16703ca04e460043fb94ba15641fd45bd94ba024c31685ad0ab32b6c1fe452782b604da263ca5d0bfe131a0f0c1e10b79107e2e5855882bb172c0ae425984b2149a0d9c4f7083d02ae12c84f7015606cc6de41fd89ee07f20ffc4f703fd14de27b8536834309640d0419d84b206720c0c0ab04b206020cfc259033d0ade12c80ab056d075e055825909ee075c6f142278156))) (q (q (ReplayFast.packedGroup 6 0xf8c0b247c390161fea3dbc9350f6d1eee0ae876b1c491ee60d886e88ccf298c45186668f6f280c24e46e783621b9a3dac94508e91ece0de834c8f6308743be47af9d4a08b23d6c0530cd50176046805c8f530c6440581068cef335433b81d88ddb09242cd81650b8a1bb23d3c2a502ee0e1a3d1c0b107191e8624a8b2709051e7e67f81dc8e7b305c60a81430d121cf4080444b889629823cec17b0c5d1e6e6ea85428893115422447898a7a0c143c4479989ee001c0fd47978bce22a453147938e16296a3c8c48706fd1e260bc81f08f0717ec0ac83a08cb314f40bc862e898f196442884c689b7093c02c41a58a7a05e42d684da82c305840d2458d8b8a095c2c641018202305a07fc10d01fe0d4a078c0eb01e10e0652b882707011b6e34e8dbe8ae71e241d043fd8ae60ff4090447b8d0e23f446c43bd9b52367c36d42fb83760ef454f82fa84470c1423d41f783ee088a23dc64b08f5086e60b821b18291dee0b381e68eeb37543984627835a189a2c3cc170b0e30523a6cd9f0db51a9633f8558816f146c3524075816e0e3403a8134816f02dc39dc36f08451cd670b8e28846f328411b8ca28db710dc26c8db308a914ce3bd8ca0890b005400686da83171214126818a83ff14cc0ff41a9835207fa29bc5330a6d08060d4853682c3058410041f782c207da2a1c7350a851cde39a8e028e631cd470041a183421cea0cfc19f0e75077668d81dc8e3732b439b46298e9a2942247c249091d0e4e58883928b27164c53145198a3229722c2c71b14a111b63988a5084c7098c53142b78e8e18a2135c26b14a106ce43d858482fb11b40be4133856e06ca093ca530266049a3b1cc17182a1e440a647438e863a52370c1ad0dc11cf6285850902691a9e04880c08c1b1d8c749442d99fe10b22e1ce170b85077e670870e81e3294c07881de85f70c1412882fa8bbf018413844578b36177a0f0c55f03c1112622b8dc71b9203ec44f841286b70d6c1a442b7856e0d5c22443818c920e022b4c6a70e6d13666e9873c89a7369c3c14463982e30543ba814c8357136455384d2828f06ac2b4414580ae1832080cc15028a051a07ec10101fa118a3c4c15b0bf51dde3bb8a528a1f1e240d944139d263a541a185110a1e104a3c8c00504351e3e0dc82f48f1b0ce4091478b840a3a2a3c4c76f08911e1e19581d48f0b00fc52847839b761de20abcc1702ae30523c0c32b052d1dfe70e8e1f087b10f42228a6c89031204531414f829e0542223cd1903b901c622380708efb32ac39b41b5836a06323bdc30f19450a8605082a08ef3374439e4777867207523bac15b04351d5e49389168c77031c31d42359c3a387c3ab8445087a08d201ac035025d1d8e3b18e948ee70d6c66b477184860f523b7c35b07090a6614983f280eb01d414c44f79b8e372427b889914dd1db670e8e1f0bd601c2247c5c5091d01c648880708ed738443b4cdd10e7a37f21e4cdc7079237222f9c5f30e7901ae164806b08450e566508ca3046605641ca442b9c22190a1f9c42b084e0dbc1f941d99a2a07623b3c35b19ae33a23b2c0a900e5177653186b1055d051e0a38a6c8b7f16a453645b58486168c15483d486b30dd41ac45938b6a164c1f7448f891e17720f0c5bf03c11d8e28785110269146642b8a07021911b66ff8e110a3211b4712475f84ae17723adc0c7060e11f2132c2650251075e6cf81d6864f115422b41af835e0c9a04ec09d02691d6650d84968c8f05c425f4115839a295c09b864702291d566468a57044e1d52081c10302411d5e2f58135088338742208e1e8eab0d6c309812c8be736cc6d48dbb0be5194670e8e1f0bd619441c4427f897e09fc13c43e18ba217141f043958f421ea409b42c199ea0b0467b41df87d20e543238b0303bd1d4e0ac81368e9f05e41bb474d8d1a0f5c32081ea87271f143e383928e9705bc3174743935626c4537471b8c6a1382236c3451be50cee236833a8d53251448e455d9142251434b43778b62281c268412d8e362f6409641e186ee078222bc6a908ad02ae38d8bd90aba02aa2a1c6a90a850d06354834083032f640c042b797b21c6c15b422797b2089a101cbd90e36080a0b3cbd902cd0d6e38d835a8a5b1c6c296400b8e36002c6648cde82c30ddc0b0433b86ee0cea39ec6a91bcd1cee38d8cc48e6f1c6c66047358d5237aa399c5b10b36120a398c9370c821382397c16f097d1cb60bc859b09a11cae0bf84be83af1c6c3548bd91b66075a394c29314b91c8638d8bd9044e0d6c10e442d885a0762248ca631412124238fc335128a108a33dc1710d8d100e1ef88a9080501ae03580390cf5002623280088d23215c384459994c622a4348444d82f21b1a110ccef0899087e10f822102d111c62c088270ff50b0e2cc8a630b6211c4593849484d709f457b826a85830b0c160813489030944240456982de15a238dccb7049632e2319cce119da18ca26ac4d91556135238cc38d08c115fe3318e8a837f06fc2bf427b82e609ea38bc4490365020e05383dd010516de195864b0b6d1c56497887b123109ee1c68135012209ea389c429153210aa388c3970b09186e0bc861a8deb121c2cd859e8c370c5c30d4675982e305437b86f514dd05960b88164896712cc53644438886297214fc38d053d07965ec81e50ce91c3e66b8ce90d75) (ReplayFast.packedGroup 6 0x19aa07dca510696156202dc2ef0d5e2984244848b074e192c5298a510e42121c5318ae705d60b54497836d00b616240bc81eb004a1894191405b85c20bbc17886af14c2121c23f8a5f1d02122424583a70c96294c60084f517d60964528862b030215a40cf8cdb001614bc531892f1b66296c6cf87211c623a941758a5709c6154c66b834d04420e5c23c85370c9e246402d804514ba0cd42428df514ba0e5c5288ecf0b5e15dc1a180fb14ba295c531848d095a282411c849b029e10c414740fb9ce20d1452b8e0919c2160c38781dd0d3636fc29c83410a8a107c0f08663041238a470a87311baa371c07d83a505261c4a312c13d008a11c440282728697294440288c10cfa18941a584748e4329842438a6308fe0d9452f46af94b60bc42d24699812619ea2abc64702e209e210fc21f0aad053e52b8219029d126614284988c5b019403f45ef812619ec2b540db982a1d8c06d862c8a13208c3fd416b82d61caa271cc8f14ae29445f5862b0e4111be454869886cf12344ad836688d70de448c421788a2085a221c827065e075217dc5e705f50fee5308397094e152c52d43db94c6256c24843658b6216b42cd8a5d11521272108c0f501de0fea107ca57041e2a24108430d8bde1d4c11941e9812a024c22181e883c70c34271400386ca000c0f141ab87b6120a0bac1750355109e235846e88031ec420043bb8ba20eec21387b6858b047c191872e8573142415c82c487570d7c1d5426594a60cac132449994461a5458884988a2b14542b546a782ba0d14712463b891a16921fac0a10d4d01be1fa806f0d5d0b7616e844b094d02ce0598abd0c7503b65f680ed17d506ae09a83a90355120653184870bce1202379c6ad09751a4e29e81748bef0aa428482c4862f0c5c2fb46798cf21a4c0f444d794be0dec27342758b5a09d210dc37b09ad04e600e80170d4622a4394842481e703dc07981390436294a352c1210c92163a0d0c1a11942067c0ce8c79157e328a0cdc19b14b509fe564827e8aaf1f4452b44c794ba24dc26342238486088a101c0110d490666454819883bf080c0ef43bd877a296a1ddca23077512c639f8a60880b202c20240bf896202fa143c557050d1b9e2a687b88d231b9c53046558d222972134c74504d10f264e083c882cb122c0b240c5873a03120f1c1e31c3915a62b486548d2b1a5453146298036005c11945ed8042007411944d78b9e108a250c8c10b7109f613e83190c510ede2e685bb00cd01fe26b807f03e10d2e35f826a805b0f0401683b6858f29841a58ab7094109fe16382db04fd16ae5078a1114dd00ae107802b0de512763d08a628223207424e41038222040a2a0ca510bda1bb225cc5ad06be1cca25bca5f09722ac425b42178a8216aa0d5c3610355082e0bc85ad042e11320f1ce1f0bd6078a0a8c7c11412126a03fc1c700fd053e026820a829305440a78149075109d604882748fa7294431f881d09bd1f46106820f009a1f52015c20f0056069a3e1c33508e91efe5298467024905ce121830502e51ede03981348ad31df423985688f6715e415981208b5f294449785ae8513092c12f828886d711746fa42698f9209a20efc1df03b10d7604a80930261066e0cd835d0096014409a836b023d1ec62f682928f1b22a452e836103311a5e45486968eb70f1435a460788620dbc30341ef916a07ba3a5c4790fa11d0e0c187d2877f14f41df473f8aa61b9a087ca570362154c08744e58896152c2a984e50e4e295a399c179075511de52b855300aa11da36cc53d0e951a960e180368cab096452b8c8f192e1ec2213c01d002e027c149842683bf079412c8c970efa077a312c7bf03d1184674089811d0512ee3a18e928147294c051878c87c7021c2b843b986460f8a164ca5b07722b6416444b5811612ea202c31902f207aa1ddc5d1015202b211cc3ff07be24bc48b420787be245a0deca6314461b620ccc6a3086210120c9c3170c21043e10c804d041902ce18382430c4900f631c875a806700cc1ce83970c3a298c352833e806712d4019803d091a0aba01ec4b514c600cc0cc88a90f9d00ce019803d0912122c52980550c961dda01ec5530a7a18da019c03d091a12d42a980330f660bb4171858314c622a43f6873305ae1cfc39c81bd0326249c23a867104720cd409e805d0646007c0298206807b154c37340338fc6123425a848b0912298c45485530f6e249c23a865d0caa0cd41838329044a1ccc0e48243074e160c0598553002e013401d803d07760d7419185890066043a059c05d06de0e8c29580b300a6108c0538322821f021c087465594a2246c40586550cba1b143e147e38aa61b9a3f0c5a305891f6e33f86dc8e831a1c35e46ed8f4e01722c4c8270b1115c60bc85708d4b121c45486ec83271d0439f81930d490e1e0b883868b2b249c1bc8916896b121c2ca40bf896a02fc1c3409b86ba026c1db47d986e213ca352ca510d4a04c22cac5e70b291f5e1a085448d1b19fc34647d5830604d21e5c38d07961ad23e9c1b10ace084a3e8c0c5023d1ede45087b4879320343db43bd8ef20ef41e480fb05821c5a23bc33908ed0abe53187c1055d00262e680088f9f298c3e087cd94161e82147c5830ba20fd202ec38d00ba04d2143c5cf0f9909e6143828f04f1059612281648f9b0dec37243e3823e)) (q (ReplayFast.packedGroup 6 0x40e68173072e0e7423c83b906460504497836d06d2295c1bf81210ad21c4452980570f0d05ce1f4863b0002016c12181cd0c7200a414d835106360ac41ea829b04c2000402d8243039a18e42d6831b125e1f0c32e8589044a14f4182817902e61dc417f81c70526018c140873a87d3000402d8243039a18e4529847d06090f5645f88c10b02000402d8243039a18e42d68029125e15a436f82e50596162423887270f12064c18c84eb0d8212b4371830e8563000402d8243039a18e42a9834c8537000402d8243039a18e452b85530699098618d866d0002016c12181cd0c72294c23e8304839b029c1ee84b4838b02842dd82b50535068e2d88a0707aa1e8c2cf41878562142c0ca4115839a04541f487408273295c41387390229013e0c384f2805300a452f847f0a9618dc29e403b83a600ea014ca5f08fe0dec2a584d7072e0e6c1ce84790bb2029c0e28029066a139c5288083074e068c52e8927122d00a652f854b08fe135c1bd84b702720ea41cd8479014e00a41ce85d9038a0e5c2e782610192013c52888b50925098652f85cf06f6152c23f84d7096e04e41d4839b08f2029c1ce85d9038a00a41cb8261014e0e6c1ce85d9072e020c0d18a5d124e245a130ca51125e098452e867914a1139e4978918892724bc354426188420984354402994a6119c195864b005104e609c853c8723097c1c8413994be173c050837b08fe152c26b863707360e7423c85d9038a04e42498a5f0b9e028409c8637072e020c52e8927122d124e528892f08b10c963b9861304b1098645a8a6304c20c920e2ca5f14c6124c2f384e703890b5616a84ec8637298c124831a8b7f168c2df44d588fe13522bec53d02f21354267848d08fe16c434a8a5e880b14f4202402f8ace00bc09a412b891a12c2017c02f025507960f2877d0e361aac0f341c383860c1c2be421f843e295a3a9c71704661dba3a7ca53180218ac11344318efa087210fc4350862087a340ca5b06de1a0225bca5f0a9612da394c3790e510e0652b874707011d2602d82fe879f0f2c1e7838c8e8b111c38143cb8eb60f2a39fc3850c651cde2f68782839f01540e7473399c20d5c674879e81ab03543be871b0d561dea398c30d192e1c6c35d8c790ef514fe296853e83530d241c2852f0c6606a21ddca230775060618681808e57375c398469d9bae1cda2a1cdd70a85142634e85088e1b1a746e0469b8d361422373c69b1b81076668081d88343068466c46018342336a005c1a10015067e0cf8cd8870b067c66d4349833e002a096c12d06910c7e096838484b304b466b41e583ca0c7a0b3c1e504b103560b3831e81a3034406a41e981be07a20dcc7bd0c0106360dc818c8933126453145998b322982214c8b508510956054825487bf22d41ef46258f222982256c01d0c49109e2568a6285c322d4170415182a2298a19bc337084d17de2d185f68cbf284c32f431b8e1a298a10bc31b042d11be2378a62827322d409c45278a4e298a1ebc3d714a10af615e8a628d731b9c530453f8a5e14fa0d4c447035114fe35c81a886131f0440283088a6333841ab8530861b059c12c423599c20d5c186423194be11fc29f422f846a08bc118877e8def305c37b8c148e5324bc0bb445394a2114c085437f8e920dfa0b6c09302d9195e52e84310cad1c8625c8193023d1c4e389807e858b06fc16244ed94a601543bb40af86de02bc21144eb94ae13ac27680570885046652980a906561d9408c471381621342387c32b01520a6a046c01f002e0c1c1c6808d04861182093ca53018e049a369ca510c7e04221fac2a7086a0fd21c8c5e707211a0652d83c70781136634086a314c5115626c8db308a918063a286d28b330c8c1bf42af94c60abc5938598831b17640c6811e8767024c1d943d78c020f5a381c5091b3e1a6a360c53d02f209cc04a827c887708f421d4203823e11e401f820289870f1c3ad440794ba101c26183630e9d0afe0d682be8ad321ec15b43df87be22a42b4871288530f7c4548429086a297235dca57191a11cc27146b98c66111a0c1ca57035a060a35ac8050f091abe182878e857b0fbc57582bc8d1b0c1423e4679872e193a1b4c92f06d1196e46086788c4b005c00f80628aef1d541c245698862297229fca5f06e213e425b4539916a1a8c38145098a7236cc6df4309925e0db41b4830883cf07940f344f58d760762271cc970ef912be528892b0d1912b64ad81bc895316b43d3420f9412173c52f895b041d119604a865a874b0c841968a6c81ab035435a87e0868729744508352861b33b468142f19942328c3d287ab14dd0bbe360830c85d70d1452e42e1814204e210ac46514d9084e3fe8508841f17442e2849a8307060c10a820e80fb013410c821280f301e403e81f085ab11dc325428f94b636cc2fd853e83c3298c3e481bc82ef246458f8916827b24bc235405b8d5e016c531848714c1016e02d813d019a19b4529413d8d5e04f402d88b50f6904f652980cf0646298202dc05b0fd21fb43578177027a03240668a5114a60a3c3e4892f08b60de41658919036618d40f0428f94c6121c53041778d5e05dc2438a60847312a4257827283c31b0c26f41dd82f2071a0bbc05b14c61f2c3e486af14c212242458323074e04ec52882cb08b5053e0bb86b8805700ac14e4027804e) (ReplayFast.packedGroup 6 0x5e43b88031071a0dbc26181c10a3a01a60d18376806f1b74236860e800b00f417682e300b600140398037039a15aa033c1690b76061a01bc029006e00f42f38abd05ae0bb40028a5308ce02a4171805b03aa012c03382af091605ac14981410252015c2768a5714c601ac01e85e7157a0b5c176800514a6119c05482e300b60754025803700ce122c0b5814100ae13b452b8a6300521ce4034826506de01d41ef82c280eb00f455e82ed091605ac02d800514a602a42f38a6305c6075402b814105ae119c025803700ce13b452b873900d209941b080290f1a0f6c1df406b8a7a05bc0f5806b14a602a4132807501ea03bc1b08403058501d652980a904ca0d84108406b94a22014497864106da138433e83790b1d01a652881b3024d019e245816b005216b42ab806306de0d842108427077d00de002803d05c6016c52980a90252075402580730002179c53182ed05ae2af43e087cb0f920ebc08f83230b5a1a642ab8a510e5201a2002c001007a179c53182ed05ae016c00280850aa6295c03387c10f961f241d78379023e00dc34c8a5080cf02142a98a57007a1474289844b000a179c53182ed05c60b5c55e85e10bca016c04781410176298c2a98a57011e05ac00981410cda209c2a3854b15b2112c01485ff02de1cbc0e381f103d6064414983810dbe0b0c1ed80fb0f8611d41df82d100860d8409a80a100ea019c23a88050ab224bc2dc867d0169019e28f8097029629b403385bb0a1a06bc03540bb8cf61a640b8809506ba29440f583d50ab224bc320847506aa141a05ac6bf0d79023e0e6856a810b001401e85e714c60bb417182d7157a17842f2805b0052021405a80bb0182041c08486990f820f6c161808f007a179c53182d705da016c55e8005016a02ec06081070d321f042ff816514ad023e29e816f070607c403f82d1122e023c05e8453012e052c0e28a6c821313a41c1853c820f294427483830a79030628a8a5109d214f41c140bb839a0c8a05ac0b5039a0c8a05ac8bf118200040e683b9023e1b7c52b857902820de429e814702de295c0f585810ad210440cb4085807a179c531800505da2af402d808481330c8c0a34085800207341dc832314ae02141c1853c810b16b41b0861d006e29443c683150b7900de15b86df09d1001601e82ed05ae17842f2805b073a00ec01b85ad029e018c04c8005010a19ac1e383cb0ee102162a98a57007a147422580370b5a0bb402d839d00760b5c0a7806301320014528836106de179c53183d50f860b2405a81a4800b2944002839d027600f416b8abd0052014c0118a57080a24bc04280bb14a2042436986410c1d02ee2258513027205e40f5408586de00f42f38a630bc21794497836d05ca11c446087c3038202143b84099807a0bb401b805b073a00ec16b85ad029e018c1b0836f000a179c5318abd0bc2179401483b30f1a064c0498461054602641b7839d0aa600cc02986570a56186204cc09900461f0c05d8a570e72209c049844b0a8e182c2de81070bea1ea44938114817702140e04099873a17842f287c308ea14ac16485470795021634083ca806f003c006800100b600dc0428037007a179c5318abd052a064a042ca57040501d604780f50182021415a860a80cf028402b844b0a8e0ed438f85bb14da0a341568191053900de033803d0bce298c5288037104e06e407d4037807a00a4033805b073a294455e8a57006e190440285e714c61f0424e87dd0575019e014803d0bce298c3e082af073a04ec00082e305ae2af42f085e500b6136446088bf05960a14033800f001a016c03a813b059622fc46087c1052a11c413486b502f614f4317407594ae080a033ca51100a11c452b855300a600dc10f81a7041a19040c884a30a7a076c15d866b012a026405d80670b76168417083ff06c20df201ec05b005201d401e824b04b62b2412e825f059a0b9c23c8a63055e29742b5813b007601cc0918827052a14f431d81bd069a16940a288c1117e0b2c23881b904d21ad43ce8a50828b0a54413805b044a1f0c0a28603007e172c1da83ad00ee12942558421052602842d9414594a206e407d4123807a097412d847905ce295c2a9834c80e7294c02881d480d3119c3878073084201a4329403d80ea016c01e839d0246004c0e88598807b016c03a803d02460744009859882470c6c3e0802902460abc52e81cd0ad500f603a831b00b6051401e817300ea0c6c3e0805b0536162c2ff844300a2294a0b9c59d14b905160e981930dc209841588a5114ae294c197834b03720de4184412794a204c4497867d0cdd00f6008800d038600f452b829514a5048e24385c50ebd02be5298467024d01e6225863680eb016c03a8a51060e1c14014831b00f2090c0dd831704c20ac452e8a53065e22a419f831714ba22a431d8a570e72249c32e83c908ea1c2c1b2894107e20f8c2bd81450b3101e6121865903760c5c01f8a5d1152249c32e859906ca0f8a03ac05b06a20c6c0b98a5d11521814495824300b600a4091855d0cba16241b28771037614f418281790f260ac403c82a70506071c2378281026a01d405784ce86a3295c37042b183760c1417f412394a605cc52e8123002600541114123863622a452986050656016c054812300a20c8c2d2426183761a32111c1bb044505ce18d824300b6)))) (q (q (q (ReplayFast.packedGroup 6 0x117407886831d4a38c42f9870b05dd0096530853d06fe0c140bc81bb03d60bdc012824307d601142cd848704fe1632022ca610a7a0dfc1828179037607ac17b80250062090c686835719c229441be8a530c56300463c8df314ba296c6668beb1d4a166402287191c6207b4055437f94c2296c002437d94b629841bbc1450b4a12241114365999a1d341b2877883af075c28d436583da03e41b2437384860cac1f5435593fa1d620bec77502fa07b40f482c10df101ce3258072824b2fac1aa8a5081ef323452b8beb18f2079c07b409d999a2fac5288779077a03e42bb84190d12049200ec32b0486007400f868f156202721b2c39503450bae5f5874f14a10b9660b8c150d121bf42b942cd88420dbc1c741f1999a17ac22081f10ea509ee30a808e845b0d043cd8df303da07a413d41f79ce23a04104857f0456158c14681f7050608b42fc8e7514be0b9417586428157059c0cf80850c66111c29f8cd519d21be428485770e2e36a4386808f1d02297c7048e71191a295c01e829f06961de405586290bda178c2ea865105990d2e7408a5f1c1239c41a540f78ede184c07b435d83da03e41ca435594a63004315857686a30d5c3cf42cd88260b3219bc227066e146a1a5c21f1bfa384417242c99c12087c14f82c885cb107c104857f0ac60b241468e931d2a07dc28889b5050619441724349841239c42a4864303fa08fa1a1c26d098d0cee74984fd094a09d61538274862b020425c831481ef2fac52880f70edd03ee1ab8ce1199a2fac52881a30e2e03de2ea831f01f603dc20c433783460c9a192c227034507460b481d10c2604b2135c6e304d509de18882768563369c7388e090426087c1a28e11083e0824321823e849f0b9414140818b5a14f40bc84b903760c14242803103d600941918707049e134404080650add08fe7388e75056217e41168283047e0582031c243079a07a41808062862b16b412184850d5d02160b38084856f082411582050f160a3474d82b702c10c2653188bf0a010bb6704834505d90bfe1b085bc85df15246fe82ee85770a0c0b040038ac60aec1468e931d2a07dc288800305050bb62a282ec85fb0a3417e4185830a13ec279425f8496097c530415f8b0e057c33a425f84be1702176c41f05d9000e00182e485af152439a81fd05ad0bf615b816085f31524177c735059103a670880e90ed1060610e81808577158c15d42ed8b8e0b5a11fc23f05cf158c15783111d010b96321822d1cea17e2156ce7505590b8e14f8e11083e0a7416bc55f04120a342bf81611d360ada166c5c70593107c104855f0afe0aee1468e9b03ee0ade1168282840b08142b042b1840a3a32157c6630ac10ab63318e8c8557385c715429f9c2a155214ece151c550a6e1a4852e8017002c29742958a5a14ba146cecf08390a1e767852285073b3c19d42819da21072134ced1067509962008a5c81a71bd42be40d181a60342123c4c3079d073e2f081ce836706cc53140bb8176294a01dc39d0075073612381cc825b096409642638f8e196a12cc1e504b109860ad84d2830306043be425d868215220cbc6f30df6065a125ca61000a296a077c55101dd073e29d85a708a2078a052c0a5039d030623f85cf06e613e40604249801614c211dc0e9082501a60348716846325044918918843f382410f422587520a1a10fc521006e3852109ce090aaa151470a83451be605ca01bc0370d39080e1018132842326d4288865080e3387470f81e901d201c2106c0a1086a10920d5c4d90355076e674825903b61dca101c0f903da118a0fac7c1042507c667b82ab19e907b6010801f012d03a607480eb074103e607b80f9074107a600b8019012d05766cf874d086e1a72057c0af02b90776496865e83b717b43b141d5924e0d0a0e8c35b02d1071e22a8dfc838b325c218415b99c2056a0e1c20f05c1070602d82fe837f1d0c09a41bd8ef21a720dcc6db02f905ce6d3803c82b71dcc0b9413f8ee60d6a092c15b012d027e529809f027e049201ec70d007906de32081ec82a3298c4ad81508367092413141af9a1a016a0d3c11f037e064a0d2c3a909a902ee0358c8d14ae30045288beb0c56089c05d41a399c20d5c28741978d5a1a0c38084ba82fb185c395417b86ae19da0b9cce902d30d5c37c414b94be152c118414788ba3824708407b8d9e01ea0a2ca610026003c0db8598827332846518237087608ca036c05b00d9049e6d386e6824736a421b41158a7a1cb2084c3dd07b1041e1cb891881f70c7c3b786890a6503d617e8abd05f103be2e6833681831534372409d813a0a7a05ec53d038d02ee3b98ca31942294c60084ff064902be704817c812f17ec52d408f806e150a042c1e50d7631e203ac37b0b9e119c37f406b991a1cc2034c2ef0edd00f639580379b6636ea018c30503b900160188029007a179c531800514ba1e5c3e789270cba0d9417682d7157a14f40bc8571006e043c0e38673008202bc413873903ea245c3fd823b08ea1d7413382690d9607a41bc4037807a179c0028a5d0f2e00a43e78a63124e19741b2877105da12742f085e5071a0dbc26180370a3a14941d1403782f214f40344031805200f42f38a63000a29743cb87cf124e19741b2849d05da0b5c55e85e10bca294433c8031012a09cc0bc4031826200dc3c484050a7a) (ReplayFast.packedGroup 6 0x1c5c2998125003e1b2438c809504f900de01e8003157a0c140bc80bd0f1231e40118e310bc217942f38df314b633345f58a5318060d5c67080f7045e0014686808519aa3384674842d02ce067c31987331b6606e414d81ff0a120d047408a5f1ce2323452b8717006e17cc2f18dfd08260b5a01eca510006008c52e879701c638c455e85e7126e37cc52f8a5b199a2fac0428cd502ce067c3198c8d14ae11cc31f803d0d2e15746d9894106ae090c0028d0d0a7e111c381834119c233a437c81b90db600940d182eb0dae1b5436483050d82137c3e984af0b621d442bd8285092d00f652b8473000638c40118a5d0f2e178455e85e50bce37cc52d8ccd17d6021466a8167033e18cc14d8c8d14a2294c601835719c21ccc67481ff0a7a16d403985b506560d5c5288a5d126e37cc52f8ccd1b661c0c1a08051008a06bc37c81b90a7a0cac02280cd019e0c8c528845d1c623a0452f8e7117d613a4129845b0706250c04e84af0a8e20740cb8101007a0b5a039c0051a1a1e0437c80cd019e13a428483231b660d041c181b90db6151c01281010649014651183050a7a05e4121814112ce1a540f085b10f02119c22c8475029e1dc41398065019a033c12380950646066c20388db09c9011652882d3013a1ca201ec2271bfa068c2f9403783ce338473881a30be637f416b87351d2610341a4873d03ad00967048df314ba3a0452f8e711b5217cc6fe821f05c638447498e9504220d22011ca610006178455e85e50b5a296c01285170a4a14742458023004a122c0018a51008a2fac0b38ccd033e02143198a5b0cda001468684470a7e1c0c1a28e09125e36cc12183571d4a38c455e85e71d02297c7388cd5191a295c239863f007a0bac0f786db04f6068c6d485f3043e00dc1a482ed1c2204b419d4023810205e41828771022a07ac12380230cd500961218003157a16b403f8d9f14b6000c0228beb02ce33340cf80850c6619b40028d0d088e14fc381835719aa338467486f91b661b6c13d8a5708e63a947188abd0bce3a0452f8e71191a369c0398a5b00060114528866d000a34341ab8ccd17d6021466a8ce119d21be46d385e71c623a9429e8167033e18cc223853f0e0636cc36d827b14ae15e42398243125e2af47408a5f1ce232340a081710c8e05ac16582d10322116423a80250dae1b5416e402598020bac01281a3006e0ac41768dff1d2a01441934073807a30041758025034600dc039407f82f214f418284d106c202c2039c2b105da11246ff4051936a1e0a01ec00114a20cac23380a9007a192c02882d30d3e04ba022ca5b008a122c039404580062af452d807f1d4a000c2f38a5708e603ec5288003157a16b452f8a5b025201cc29e814102e222d4071838309a20da402240fb97d6059c666819f010a296c0028d0d0a7e18cc223807302e2367c34d835719aa338467486f91b4e1c34047824314a619940018abd02d6300c71885e10bca16b47408e710a7a0094268803705da103408080fa8253296c0398a5b0a8e000c2898ccd17d6021466a8a5708e6294c601824306ae3a942f08abd0bca179c2d68c8d02e205ac26882d10e7a089c0f780fb9b3e369c52d8ccd17d6021466a8167033e18cc399829b03fe1c0c6d985db04f63234601822706c233845298243000638c42f285ad068a00143328d0d00c6068c012815d064e37fc39a83490a3637d418283f90d8d038e07180df08b501ce529832b000201cc01e407f810214f4030c30502f216b4268836100fe02c404885d305b209c403081288007296c530800308fe1692001ca6100061202078c63908f20d3201ec4170ad5000e07d866d14b633345f58167033e02143198a5714a2298400180f108e6335464681430912122c0e6835b06a20a6c0ff835703de142407d8db30db609ec0028a5f1d4a24bc24382431c623a047388e09068a151401e8da90be600dc10f82c903ee0cec70885750bad00f6686803c83df11cc1ad842d19c21dba0e6c2eb0445050e52d85a4825b37f43508df4822b07342b540fb94a6296c530800506e503c600283148097294c02581430f7d02c60bc862c8157121c08a86f5016214f40bc859b04a206ec182862c8007298418d8002808b0d8c0f740038006298452d80aa807b296c6668c8d03460bac1bb400394a2000c52e855d0079000e5308a5300060bec530800514b500966d380448007367c6018a5d007a11747408a5f14ae00942398df31d4a03c46868e3117d6059c666819f010a18cc2238db30bb60a6c29b869b0682296c66a8c8d19c20d5c67486f902fa369c00180451bf9000e73885490e6a07f45f58a5104120be42bf8e931d2a26cc28889b50f06106419b800281e329840028a5a813b1f6c52840459b6636ec04e403d94ba2fac0b38ccd033e02143198a5b14c200940028d0d088e14fc7048a5708e637cc66a8c8d19c20d5c67486f90a120d047528e31007a296c530800506e500f617581a31b521c3401e829f0e9a0d2c385402594ba298452d8a51008a0092055c47f0b49011623f854b0c9e0e5c16340259d020df46008beb199a31e45288a530c5604b464681e714c214f40bc8df314ba39c452d808519aa059c0cf86330536295c670873306ae04940ff842d0a120d04495837f1a1a06ec182824301f607ac1f58da90c820cbc01e86a1004a)) (q (ReplayFast.packedGroup 6 0x38242a280751d0202a42338d0d14c6171c176807d1ce21bc4504895b041e00c40d58765015a025c119826080df1dd40b981ed01f20e540ad403786da29443e287c70d6211ac31a86c907ad00c65318a0903861272017ca631152282c30f86b1093900ae528801b01ee026c52b80fb14c211dc000864b006d006e04d8a6314a2294c6d985af0c56300471880f7125e34346cf8beb02ce0db453080fb00563a940408c7903ca09641c28221053614dc223869b0bb60304740802f12b62c9c738808904f6006c531895b1ce2259c52880fb0b5e38c44978d9f022204ac6fa845902e60b2c176863501221a0a00dc01b14c622a430f86b10175006e6fa803102e6006c20982ec805f026c5318a51125e294c07b8a61005603047408d9f1b6634345f5816706da020463c81e5070a18ac60082590442111c2ed829b0a6e1a6c75280fb068a38c4704807f1bea0d042a280a514a2026c07b8a5301f60d14704892f14c60db403f8df51b3e2fac0b3802b010231e40f28385053618ac6008259044214dc68684470d360d042a28a61037614f47528db31c620ca4037855306f6173c0c7847f01620614017406f81123a046d381731b76171c03e86f10ef20f340f681e9060a01bc3c483eb0bc20eda052cc8d020e171c67080891b4e36ec052807c818306ec2a586e901821a8c22c410782ce07941c282590442111c0b9877506ba077a060c1bb036a173c2a586e9020e11e405386308103294449788190c7e02043d9407d841208ac15b838b047d00be170807d005d01fe53188a90c3e1772015ca51013603dc52980fb068a38246868d9f17d6059c600862b14ae06041c2829b0402087464782eb0ee60884223869b022237d41a085451d4a0ca40c185af14c2043c20981bb14c636cc718892f19c2056c6d381731b76171c03f8a570aa6173c0c780c101620b84015407f9d020adc378807f0ef231e404b86690dd60fd2088c92f14c60db445486790c3e04ac2ee40fb925e298c52e868b1152282c30f8393093903de0148a608177298c4548a0b092902c622c86b8811333845f58c0104b20222018ca5d068a38246fa8d9f17d6059c04283850536080439f84470d360d042a2841f19c2323460080bb19d213d46d381730b8e0bb41048e931d2a15fc4d98031072a39d4099874d0de1029637880a50baa01fa052c7790e6e01fa051c64306d601ea04eca510d0a09aa04dc70b14b5024637183d6811333a427a408194a219f4359407f97d629443bc874d05ca04ca03dc51b0d4d01ce1a2873480db0d142a44063879a0f440318301029d018e1e881ed00c5014e1a18a5c809b0d3c00384ba80930ca41218582807b05c412684be806b012401a402594b60dec30283c0800701b40128003007a22a419f86b8807b297403980530036005c0018a61039201ec5288003004a29740298a5b14c20724497863f009a0cd438a803c809b296c0c5804d0b5a072c23c848480f7159c3c4407383662982029c003004a014c012800314b6298423f822480a7173c1218329031e0a9c150402f87521f6409a402580e600945318a610bcd00965308a5b000a367c5f58167199a01440cf8a5100f622a40398a610bce297c0178937046a14dc1ab800314b60cfc095835519c2154c0d8853d0c9e0e0c244848b0d2e251c19a855d1c6205e4752862b1b6639c468683050bca178412185b50652111c07a87030bb6192c1168c010302335467486f91b4e084c6dd841f004a0c140bc8a5b0b5a121411483b9048e014a012cdf302fa009402f8779063e37243cc8c7910fe280c088405380a60cf203dca5d0b5a12140bc807314b6000c5308553075617942f081650ee20ee423c82470f5901ce52d800314c201b42a981c9069a0e5c1ce861d14ba16b4242859880db1204530405f9b6607642f883bc80b738440f48768806f0c1415f402f805e1204530402f800600bc0d88a6080670dbc1ef402f94c214f452d8003006e294c233803302ca296c2a98a530672015402d807300da0f0c02f809b005d00ce00180330262297404a820b060900de529800304860c1401b82be80e7294c02a839b08f2192c051403794b6294c06780cd14a224bc00181ad060a05e453085990aa614f419182e90c6e0e0c327847908b2297433d86df0b5a00dc04a84d10b0a0d8c3b0841480c3294c19880cd014900967048e8114be39c410f8dfd041200941714051833e0a6a022ca51126e1a1c371827c8063158c2fc82fc804b38442bf8e931d2a158c28889b5051a194412781608007000c5304023887e17da001c023000629442f38abd08fe298c49780250062296c01180030bce298c528892f0a962af402288a908b21ba2022ca57004a000c2bc8a510c7e179c531892f157a008c52d8a5d007900c60bc853d060a0fec018891709ce193c3518a5d0b5a1a4c03d84f10122177a01ec5ad08fe152c29e86ef090a0fec1b1891711121b7c1ce8088806f14f455e808100c1009652980030bce298c011847f157a296c52885390a7a0fec27440238006008c53185e714c1008e5308ea514a2000c0118a5d1c622af42f389371be6296c6668beb010a33540b3819f0c660a6c6468a57007a31e40bc853d060a079c05e81eb0c8200dc34b855d1b661a841ab8243000a33843998d0d19d207fc37c850903721b6c1a080250346) (ReplayFast.packedGroup 6 0x3641fe8689131604cc7408098804f009c2e8820f0a4e0a243e282cb0276047c19182c502de1b640b58291017a0a4c31180e101ce0c72013ca6101aa1794000834501e203dc0668df51c12367c0588c8d049234341008c01010201ac31984470d361f5c52b80fb18f21dec0e781bb14c6256c0418e31041a02b4000853d03760c2c5318a0902821f142b583a7090600fc01d85cb004e01dc09a84cb033102b606c80df027617640c6811f064602b4740816b024e025c0488db30be103660668df514c6256c5048e310596127424b87c71442286c1bc83fd122e262c6d98923125a3a042ed82f102b617c4048806701b21e6207ec64506ea1d2a056cce109ea056c056823317da181c09e40cd94c611bc45480cc81f7298c39189bf056615e4531895b14120b2c24e84970f8e1ac41fe884d0c9903de1c88a6081e3296c0148a60815b02b42ea876681df035452d40559c1206f402a80cf0412006c14e8df30ed5038e70483450855035e20980ce81ab0c2c0dd85a5028a0bdc24483a681a30824067c41f00d902c60588a5d14b6097c53188a914c200a405480cd8f8a02ea061c735028e0aaa045ce090fae05cc04540b18162296a060c8a90ead02c65308165016102ee53180a90f8e1652058ca6104960ca40e48001074e140a057ce8100d902b660080d503b6294a047c089055a3a04188808e8153298c45487cc814b0da422d409f818e188c12d874a80cf0f440fd8067012d02763ba8db30bb5026e18281bb0e920faa036c57f055e01b2048c3451c1206f400d820904561da4048407d83e21eec034c1ed01f201f4034408b883e022a04cc05108560222045c55f0036017c104808b02c1024670886430111023e102806d80c601b415d40898f16158c02f81610506018c03a80890bd1022e141857f00c5022613b8e708017068400540858c02002a040c0790c0101fe09f816880fb07b40f482c080a3048c0e34045808a1b34028407b86223a042f4407980d60c340e240759d3a1eba036ce9b050d018e74d87ae80c33a94140405f9d4a0a3202ac79b053d01462a1829e80970d0414f40458a86152201cc4551bfd00de3bc8dfe806b03c453040338a7a2982018c0d701a100be12d81b480571f1c250401d9942328c11b83f6802f005c00e40278a7a13340f540258a7a11fc29a401b9c120d142e340038486092c52d809b14c6009445a8e3114c206ec528892f00360c146868d9f17d6059c66680510402067c001866d14a6300c6d9863d0bc2179413b81790a7a338411a83570f0216d422380cd019e1a6c2ed845906463a94017822d06ce12c42538a5f1d0202142a386950cce335408085b114ba37d4674857700c605f402f871700da37f4193807300f60ada012ca6103762944497801b060a000c04d8a63004e295c01584670c7a17842f280250f020cac05480cd019e05e429e8031000216b401b86c104f20b3405e804b0af21b2436f84748063033406783230152119c52e839f1152281c42b8679012a19fc22d83e10e12129c23081410a8e0a8c325843d06ea108a012c09b14c629840158a5114be152c18281bb0c7a17942f0892f04aa14e403a824708b2009452e402b9a1a367c5f58167003633340288201033e009c0428633088e1a6c66a8c8d14ae38c453081bb060a026c5288a5318020bac31581d11b66369c2ed808f1b76084c670836506ae049410f8717006205e429e80331c12000c04d8a631b3e1bc40578045064e15cc0f681e904ea00ac38c40339c6224bc5318ea501823a0403e403180522982013c09b14c6006c0018a61060a00c42f085e50ab6154c0bc816500661b1c114808b048e11e4013856a8067154c52e839f11520cfc04a82390d2100c61828626805702541cf401b8136298c00d88b514a224bc01587c7094223cc48d402b8136006c0188a5114c622d40154031803629444978a5f005f298429e81bb08fe0fec0bb402b94c6038c24c401b94b629444978d0d0136298c5f580f700360cac23380a90056300c53081bb0a7a0db407d807500023a040188035191a02147528039019a033c3258037064616640a0816f032205fc2f085e500661ac436f8121005e246c22c849d0cfa128403c8a0504fa04140cb8683023a03f2017c32314c60db40178df51b3e059c1c2829b04021cfc223869b068214f471886b10dbe245c24e83831b6628242a385db1ce20b4439e82ed044e01ba01cc01b14c206ec195829680672944497863501c60f5c019804b026a027c21483b1076a129a01bc0cd019e0b1201ac4ed00c2033c04c864a80630b5452b402b8056026c5318a511b6616bc00d8e3101ee38244978d0d1b3e2fac0b3836d01f602041a2807518f23a040f28ea50e7e06a4223869b0bb600bc6fa83410a8a00dc018809b14c62944497801b006e34345f5816701ee00ac1b6808118f207940d48d9f0e7e111c34d802f1bea0d046d985db14c206ec29e8ea501f601d474085af1c6201542a9807f0aa603bc02a853d0376000405484670656298c504895b041e126c0d586b70b220eec330818903f2030c21785b70c96178407a812f006a0c0c01c84c1096501fe738807f03760cac3ba81ed03d206fc3c0811307e901fe176868308261b8c04e821907ae0c640db4031991a079c03785c7006201f420986f10c5207a41304031868a))) (q (q (ReplayFast.packedGroup 6 0x187200bc2430d56001c66681a1046a087452b81bb00020c142ea85e31152249c00b8001124e22a43558007199a068411a85d10bda18a406580271c121f0c00e85e700f20a641f680670211007606480cb0376166200bc017004a09b4511805300c60ecc227801c80a70d4c428814b072900960dd8305004a38241218007060a08dc6518ca1047a179c2f2805300f1009600282f6802f0004493807b1446297c00b802480f7000449382430d56001c66681a1046a382403d85e7062e01e203dc1bb060a001417b402b864600aa029c3b30c15005e10e8a570bc600042ea826d11520c142f085e500a600042f0854b1152090c10e8a5708e606ec00383051946328404980770766215c00e8017003e0f141b8830f078211ec05c405383aa09bc029865506c60254085814901a501e600088a91b3e1aac0038ccd001614dc121821d14ae17542f687830bc60e2431480290c3614ca014cdf31c62056428c810d1ce20d8c0148005082614f468681a5088e0274740869b04ba171c06840178466005c3368a5280ef024c0038305097216b402a8485034d00060008002804f031c013401d860a328c650823d003a0e942f281c107d501d617f8a5c80df117c10a400194c2297452d8007060e024c02a8001074e020c00281a700b611cc52b4033999a00ca034c00d002a136a019c76900d200ca036c357199a34340598447180206e403c867680cf001c126816c80c7178410b405b8486156a02ac24d0cf50146031807b00e900be30b87688037006c017404d8146038a017c5f11c1200ba019cd9f00a100be01780eb006501166f9877514ba01143b48055019e11742e1404387ce159201fc439027100ce7048df314ba171c14e805b0ed9001e5308007000a296a003ca61000e29740198a631152296c01480a90f8a02ea019ca610bce03ba017cdf302e617c46f98a5d0b8e0a740748388805714f40bc87130b3d001e5308a5b000a001a013c66d14a5001e5308007004e19b40598a52804f06cc5304007800e29840028a5a800f001c52980b314c1001e52d8a61007e298c01380f1010602c452b80010c72001c0a082b30e41001e53080010106010c53080d5005600cc04180010c7200fc6868007005e343401f802b14c203540038c790616020c000863914c622a4165813b0ad606340b78e81017a0202017cdb31b3e02c4646806b010a0804186873f088e1a6c07880bb1bea31e43bd8a61004e39c40418e3114ae019c0ad8629009a3a04017872080cf38241a28e31010a0804186873f088e1a6c3eb841f0ef6176c037801b0412023c3218e1119c2298453185f100a21da40f681e901f2118c026839502663a045f6847f07f60292003ca610bca009c0e78a631ce203c46cf8e310162295c0b185790596149c05d8a21143637d403684f7000e1e540338159013101b603b8bed1b660d1470480b1191a01ac0428201061a1cfc223869b0fae107c5318a1b1442174452b847314c2073c2ed87750036082404786431c221da42f8815b044e1a2407986f702be13f41898433030e1684036814d0ec60d1c30882b90b9101de22d807708e900ae53080010106010c53080b114ae00ac2bc830b0106000431c813b0ad605bc05e802f1d0200fc53180df0ce231e4040cd9f1a1a02c4646806b010a08043bd819d1bea00fc0138e7101e238c452b873f088e1a6c6d9804d868a38243eb85db009a01bc0ad801b0bc6082406b404d868a38243eb85db0be2022c11d8090805703c401f8a6312ca009c53081cf1a1a39c46cf8e310162323452b828505961ac413180bb08ea1f0c24e8df5128e250450289ff1b660bc40158a61009a02cc600404d807e298c078828508ea01dc5f6894112ca1ac424e8a050162295c4ff894706260bc46d980270586098c2468a61039e343473883451c12367c7188c8d00d6020404282010a7a03542f28633088e1a6c2ed87d7083e02643ba801b0412023c3218e110ed217c40ad8227182e305434481530c1a05d4057402b98f203540ce85e509c606a439f84470d3601340f3877b17da00ac600404d868a38243eb841f0bb6056c03785f10036082404786431c221da41e68573009a028421a809f011500ae368802a813f086c740409989ee0e842b987990e3a1c943ef84350b760ad40ca850d097901de497802b0cfa206431f80b480873004195809e807f0e44530402781e2020c0588a6101ee298c504895b004e1f0410781ab061606ec01f8a5714c6256c248824105961d1c43d88c102a21f0418481dd01f6209c32486a5046207d41338043066611a40f9403f807e296a013ca61004e02cc529403f94a6031c23380fd04b60462013ca610166296c60080f101ee03340588a5701f629840dd830b14c6256c50480830002009c53080d50bca00041a280f101ee03346fa8e091b3e02c464682491a1a0804040806b0c66111c34d87d714ae03ec63c877b039e3384531895b1412020c71884d90356125c3e287c71442286c1bc8207124624b449782f117da056c093817300360824115803f0276063474080891b66190c2f88e110122080c028403f819a37d4646808100d618cc2238a5701f631e43bd8a631412256c26c8497144206ac3e287c706f2081c4918a1b125a0bc40ad817300360d14704824904021a6c3eb8e31041208ac4978bed19c2) (ReplayFast.packedGroup 6 0x16b4493892f00ba01d408480cb0a8100060018007000200945308a5d0106090c1838a5b0b5a17bc007802900761bb2000ca61000600140008321000e33340598c01061a067c686800914b6154c035804f0c66152c7408c8d0a9e151c6d98a53001a37cc52e8ce1008601b40258d9f0be2002c2f08e3100a607ec3b4801f041200e4115804d1c121dfc215400b8006001452d80010016000c06582df05b6004a005c24307a5000600180050012090c18380f50166294c0038ccd18020c340cf8d0d14b6154c035804f0c66152c7408a5f191a153c2a38db3001a37cc52e844b19c2010c036804b08ea009c6cf800b0006003452e8005000e33340598c01061a067c686800914b6154c035804f1be618cc6d98c8d19c201b4025804304860c1c07a8a530a963a042a7854708ea009c3628c171b3e0002005c001182e30540ab86c302aa03742df86590bfa036a000c0031c12001c66680b318020c340cf806b0c6632346f9806d1c6234342238a5d04860c1c00085f100360824115804d0016000c7188059016630046f98a5d000e0d5c6668d0d054a0a8c04b8769006e384438b86430aee1dfc29e80ed0055002e23080e101ca19645f682270015003e00180c90196090c18380070bdd00360018007060e090c049844c8013000c0028007199a090c1838d0d14b636cc0198e7100b2017c004801900421e9c30687190b6229840598c01061a067c024823500d6111c02780430db60a2c43e8d9f1b9217c40068e811c620112006c019002d0026530800300be297402c8a5b072e001c1218307124e002415485bb0b46118400e8095010e008c09a803d023e0c8c1ba802d001a111426e836308120d62006c031017e18da004c003000a296c004803300be37cc52e8059072e090c1838015008200340078011019600ec01a80f5026a178419083c7005d0106001800500b2001c66680b318020c340cf82951a1a296c6cf8201051e025c6d983070082016c06483230d21010600180050012001c66680b318020c340cf8e7104860c1c686806b0c66111c2ed8775009601040438e3108c2010c12385f10b5214ec3b482730c6e007c23f84a504123a4c0284041864618dc29e403d8006032c01d40238b76008a017c3c514d9005600183970cd6296c02c805f14ba249c04b802f065200f40208047002900f6001839714b6016409a836f0f860f02017c003072e001452d805900be2974493809704860c1c07a80cb01920e8c1b78375026a0ee40208014801317941968008802b000c01783970cd6015c00a80c9064618dc29e402f872e0e8a00ac003000a296c1ba8e31000e33340598c01061a067c35d86331a1a013c646803300be37cc7388db304860c1c07a803d014e14a420d840b1c12387467080430fae01b420f85c704120054321802f1c2100f619783970646047c31c803d03220b7429e405f8006001402c8a5b072e001c121830701260ecc0418055095211841518a610ad6073c065803b01ea0a4c09a832d06de0d8412383c107321414037403380060e5c019800304860c1c003823900be18da009c0030026166202fc003060e001c26484c504e5010600180410cb101467188e8100a101760018a5d060e024c02a85ad126224bc167826506be0e9a015c0030bc216a40f140278056009a022c02b0089014601580ce809b00ac044403f8056017201cc02b007d00ce0158032805300ac01440258056009201bc327007200dc6f980b6807300e4026402b94c200aa00fc0c300e6297200bc47f0b9e007a00ace71055a0b9c02880148017382400b85f11c2202dc005864300e20c9a00bcccd00fe005a025c04b0d9a0972026ce110099010e670817a8027004c0344015802a010c02f4027804e298a02ec0c114c50156003805480b3001c0464053800e16d2027c6330a7e1d1200ac01502c1001e0038002802b0a0c00a826880870054030403f8cda298a019c46514c500ae00a848080531e3453140259152298a00fc54b06f60ea4027400594c2001452d401594c2000c00a85e7005218e41f281d3091d0056014848704a2179c52d8015060e007c0128a5b001e001402c4025823e00942b6800502e20bcc13f82f48053032402140258bce123a00ac5e7002a00441f2848e803f001c001401d848a0e1a00bc5f10065002e666807c8003000c5308a5b048600042f381bb0c49000600e821d14ae11cc0dd8007060a002c10e8a570002005c00e8a630376001c18285d5140e103c24b8a5f091a152c493846510ae113429e8969070603fa005c1790326002c2d883e300ca00aa005c001043a295c23989270baa17b43c18d9f00ee298c00b86ab000e33340d0800b0bc618a424a84970cba343410080c1124e298c1c4887910f6040c11a811704de04dc7048028803b00043cb88a91142136453185c514c6164c04d82bd0b2e007a00bc0010ba2005c53182510bce026c00e88a1115a164c15e8597003d00766518ca1043a295c3d587a508e6000400b800714c602ac00e8251124e215c182862108ad007e6518ca1047a08dc03785ed0c520cb41f9803f0749007653185e704a217442d883ef09de136424f801f08ea046c00e401f94a6031412b401d928216aa00bc21d14ae11cc0dd800700020c142f686290486005c2d88a0700ba007c0c983e30055005e0008017072e)) (q (ReplayFast.packedGroup 1 0x140018083000e090c18385ef14b50016002800314c2001c0498243060e16b40148719007a296a002c0010c12245c0018007048612a4183809300aa) (ReplayFast.packedGroup 0 0x314ba000401f400394c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400080060000040000004000000000000200480100008a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400080060000040000004000000000000200480100008a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400080060000040000004000000000000200480100008a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 59, 76, 87, 90, 101, 154, 182, 205, 206, 219, 234, 250] 0x4000400080060000040000004000000000000200480100008a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
