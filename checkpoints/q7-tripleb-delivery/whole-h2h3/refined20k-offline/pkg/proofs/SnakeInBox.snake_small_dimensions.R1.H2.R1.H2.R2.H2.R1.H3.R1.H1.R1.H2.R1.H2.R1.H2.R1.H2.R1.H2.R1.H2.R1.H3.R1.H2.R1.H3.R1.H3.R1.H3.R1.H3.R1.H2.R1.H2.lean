import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16c6d129c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2d84f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x118a2f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2544681d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3646b897)) (.fork (leaf 0x14624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f460881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1857032aa)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10a163) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1021842f851) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac718cb)) (.fork (leaf 0x14227c4b81f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1422744d895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844e821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16625449883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2cc53837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2781f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x4e01c)) (.fork (leaf 0x1822c456891) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d81b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d232463889)) (.fork (leaf 0x108a0f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xd619c31823) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422644a889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1181c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be344678cb)) (.fork (leaf 0xf61cc31833) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x1822e45a899)) (.fork (leaf 0xbe16c2781f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x5)) (.fork (leaf 0x1e22c457891) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1a433847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c63847)) (.fork (leaf 0x10116f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xba1540e815)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1021842c821) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e639c718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc39867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca31461845)) (.fork (leaf 0xe21bc2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4748b1)) (.fork (leaf 0x16629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1518f2)) (leaf 0x3703e05c8b61682a04c038)) (.fork (leaf 0x10915f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5b036)) (.fork (leaf 0x16e2d459893) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2c45788f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x120890))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744c821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc53837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12689c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x15222414809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61b43582b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744681d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69897)) (.fork (leaf 0x20220430841) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56891) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3446788f)) (.fork (leaf 0xe618c29833) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1722d41c835)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2781f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18628c41803) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15687c)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1a433863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635469893)) (.fork (leaf 0x1021e434839) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844f89d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842e859) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d639c718a3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x103175) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc598a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x10f1bd)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422744d81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d636c678cb)) (.fork (leaf 0xea1cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2dc53897) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x10115f) (leaf 0x20238440861))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0x124898))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19631461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x5602c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33847) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437851) (leaf 0xc8589310))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844e899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1548f8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b45288d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235464859)) (.fork (leaf 0x19e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61b435863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f879) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc568a9) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10e195) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21b43584d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c63897)) (.fork (leaf 0x15226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1a433847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12781e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a232463889)) (.fork (leaf 0x10616f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4c821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xea1541a815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1538f6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1722644b889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xde1ac3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x110a1f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1101b9)) (.fork (leaf 0x10c15f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15229c52889) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x72064)) (.fork (leaf 0x1762d4598a3) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x2b9)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439853) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1422741081d)) (.fork (leaf 0x16e2cc53897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1558fa)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d452895) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3646b897)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61cc31833) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x20230440841)) (.fork (leaf 0x1722dc5a899) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16ced229c)) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d81f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e32c6384f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x123816))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045f8b9)) (.fork (leaf 0x1d61ec35863) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744a81d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x18624c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc54831) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x185703604)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xde1a433863) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a839) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2f45688d) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc4581300))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xda1341680d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842f821) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678c9)) (.fork (leaf 0x102175) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be2844f88f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1422744d88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021f43685d) (leaf 0x128820))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13625c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2dc59837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43582d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x4f01e)) (.fork (leaf 0x1622b448831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x10a16f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227c48821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x154878)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c31843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722644a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x15e2444788b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2844e895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043f87d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de344678cb)) (.fork (leaf 0x1e61ec39863) (leaf 0x122814))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x720dc1a833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1822e45a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x202384688a1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19224444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x85)) (.fork (leaf 0x1622bc48831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x10416f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13a2540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x153876)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722c454889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59833) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a433829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1cc31853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a626c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x10e1b9)) (.fork (leaf 0x10aa13) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d439835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14227c4d897) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea15422815) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b7)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde19c23827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d234464889)) (.fork (leaf 0xee1d439863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15587a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c61cc35863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x131832))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2744681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0x13224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xea15429845) (leaf 0x20238460881)) (.fork (leaf 0x1822c457831) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1568fc)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde1a433827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae33c63847)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x11f80e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b634c6585b)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d639c71863)) (.fork (leaf 0x10d197) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0x108175) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2344580d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc59893) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0x121892))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4748d1)) (.fork (leaf 0x16629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a625c49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xde19c17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x10815f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b43584d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19623445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5a034)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2b3)) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc33827) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622bc5382f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0x1021c428831) (leaf 0x120810))) (.fork (.fork (leaf 0x104147) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722844c889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1322240c809)) (.fork (leaf 0x1722d459835) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61ec3686b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x20220438841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c4578ad) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b43582d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19226444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215422815) (leaf 0x87)) (.fork (leaf 0x1622b454831) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xde19c31827) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12789e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b232463889)) (.fork (leaf 0x10716f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844f891) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc598a7) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17def42a6)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e234467851)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde1ac3382f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b859)) (.fork (leaf 0x11718d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x104151) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xced96242))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842f85d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d42a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c634c61883)) (.fork (leaf 0xe21bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2bb)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea35469895)) (.fork (leaf 0x104a07) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63cc758db)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227448821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(start h 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x184f022aa)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x105163) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da394628a5)) (.fork (leaf 0x13e2744d893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f470881)) (.fork (leaf 0x1822c4578a9) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xba15426845)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52a13ec94f029509ee0718107029d09e63478c370d1909de075814e84eb1d1c5ca42738266053a138cb61107508fe11f8b9a84df21d441b408d811a18245cd423985f608e2135c9910242265a133c7150ed109960af86f50dd9098e4cc8c5b132d095e4758acd122909363498b90849310b4123c5330a01091629a8b47173108f64d0823c84870fbc1eb824186fa0dfc0a4423f825a25c411ec9a5029d08ee34b8b9084730bcc0a4407f80fe01ec3e142378e2a28ac37642318ee2311c3b5412588762e7459382308247048c092814c846b1f0c5fc87cc84672cac58c8508846322ac53d8a46845f24d449c814a845b2e6412a8be904a108a61f78b90825b2e6c4b6812d12e1088e5c8822307f2052415d8320844f0dd41b8814884472e441fc822180fa039a10fc2f5037908761bd83790291086e1a583510299086682a9064836b06d474d4217836a3a6210ac1b51d2d084e0da8e94830306046d84211830236ba107c1811b5908360c08daa841706046d44195832a368a104c1951b41081e0ca8d9e840b06546ce4203832a366a0ccc1991b0908060cc8d8283ef06646c041ef833235fa0f2c1991af907560058d7483a7068c68e41d18346346a0e7c1a31a3107360d18d168397065c67d419d833a33aa0e3c19d19d1000e0018cdc834b000c66d4193999a06940c98cbe838b069465d41c3971616b20e0c8ad173906fe4628a68837b0f9c1eb41b98e1e1dba0dbc6cf0da22eaa0dace8f00023a420d9c07d00e906c65168a2f0295067e5ca874d18461d2a0cdccf319ea18120cccd7902be35ea0cacd970e3636620c8cd8717c636220c0cda502d6369a0becd651ac634dc5ee8d3881eb353407a400b8016357c6a6817f001606840d18d5f02fa343468e8d2f0016068c0cb8d5f02fa35846a28d471a6e34e46958d1b0362342a0bfcd2117b6348a0becd4d1a062f44682400b836606040d18d1f034234440cf8d01033a33c40cd817f032206540cc817d0016418c8308c808017002c647417d82fa32720ccc199194d06560ca8cb483230644662417f82fe33520cdc19b19c506060d181a1032e06740018d331a6a348c68e8d0d1a1e341467e8ceb19ba06d40c98181197a32fc65c8cad010e32aa0dacccd19921aa20d9c1a30342065c6a48d4b1a6e34e40d78d2f1a3a343c0d8ccfb19e62f2c67a41af9a7234dc6908bd71a4506960d28ca902a232aa0d2c1811959068e68981611a2906860cb819f19fd065e0d081a3032e064c0c08ccf19a2332465e8cbf197232b40428caa8347000c66f41a1833a33b20cfc19f0006066c670419f833a33ba001ccd7000633620cecce502a6339a0cdc17f032e334a0bfc19102fe330a0c8c195032232ca0cac199032a32920ccc1990336418482f8c7e8337002c646419982fa326a0cbc17f032633020bfc19102fe32c20c8c1950322328a0cac195032e417c82e8c7c832f002c645419582fa32620c9c17f030232ba0bfc19102fe32820c8c1910326417482d8c7a8327002c644419182fa325a0c0c17f193e06040c8905920ae31da0c8c00b190906060be8c9282ff05fc0c0905b20b231e20c0c00b190d05fe64a817d971a3242005cb89190500260048c21001505ee0048c1f001505e60048c1d001505de0048c1b001505d60048c150015001e0048bfd001500160028bbb000d05ae0028bb9000d05860028bb7000d000e0028bb5000d00060008bb30005057e0008bb10005054e0008baf000505460008bad0005053e5c78b8b174d05365c68b891749052e5c58b8f174505265c48b8d1741051e5bd800a828b2ddc005413d95d6002a09ccae9001504de505800a826b2814005413391ba001a098c8d9000d04be46b8006825b2354003412991a6001a093c8d1000d04864678006823f2334003411d913e000a08dc89b0005046644a8002822f223c0054115910e002a088c8850015043e3978006821b1cb4003410b8e56001a084c729000d041e3938006820b1c9400341038e42001a07fc71f000d03f638e800681f71bac00140f98dd2000a079c6e7000503c6372800281df18ec00340eb8c72001a071c637000d0386319800681bf18c400340dd8c5e001a06cc62d000d03563158006816b18a400340b38bda000a058c5eb000502be2f48002815b179400140ab8bba000a054c5d9000d029e2eb8006814b175400340a38ba6001a050c5d1000d027e2e78006813b173400340998b96001a04ac5c9000d024e2e3800681231674001408f8b36000a045c5970005021e2ca8002810b164c0014083800e16440024081800e163c0024079800e16340024073800e162c0024071800e1624002406f800e161c002406d8006160c000406b800616040004069800615fc0004067800615f40004065800615ec0004063801215dc00540618ad2002202fc561001101762a0800880b713540044051884e0022027c4210011013616f800480970b640024049856a0002023c2b3000100ee1538008806705ec002402f82a60002016c0a9000900ae0538004805301cc000402780de0002012c06b0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb7205bcb950ef20e2a04dc153016e026c03a433d972a2aec381874c81bf057c06f42f3867a2e7a177ca7714f20bcc177405780a6015c56a8768846f057c11b424984922e7a22ac78303d235946b186cd0d8e0f1c09d8b90801312cc00484070aaa15c2229cb910d2230b411d41ad8f9630bc3e441ab972a06ac5f081ac88a318040b08811136e18f2227cb9f0a12304c282444d8a122e7a225c501173d11262858b9e888f1fcc5cc44438fda2e62220c74f17290e8e1d18b9a887f0004450417782ee2bb221eca47173905e60bc8b4e8877001446f417b82f61592217c68f172110ae0b0863c885325cc5cd442792de2e6a15bc001056d10964b88b9a82eb05d4506442382be0552210c16b0e61107e0a9807481cf039c5c840e981d22e42076c0ed172100c60a88030883b05dc26c441b83562e520d3c1a7172910660d68b94882f057c376424f849e2e62128c25117310aae00382aa84a7094c5cc441594922e72209ca4b173910463a58b94881f1d345ca440d8e8e2e52205ca4d173910165828b9e88072c245cf43fd80122df21fbcb01173d0fce5218b9c871f2c2c5cf41f7960e2e7a0e7cb03173d06762818b9e82ff054c2f740bd83ee02f46b68d6f1aca358c0be817f017a35b46b18d650d8d05fe5c8812b1a9a354c69e819d1a42030c69140bd871e073c6a6817f039e35341f9838f017a067469f8d25039a00fc0cd81c7034a0e9c0e28cb7178232e21f9c1cf1a9a0e3c5c88d391a7a02f40ce417f9a6e34f40bf819c817b348405e8d2285c73d441718f5285cb213c17241a983522e521f4c0c7018a05221f1cb911092180c12643d39bca1df46f341b98eea06e21e8c23106be1de40a743a7874e332a0e7c1cf1aad0e5e1cb9028879f0e5c813438f839e35620cdc19b19ed00fe1c78d06804b00fc0128322879b38e44008e3a87973d444d38f5287930c840268322878f1e2c0f6814f078b00140a643c39cea21e473943c19c8e392471c8e3b1c5a2fec71243bf8fd62e621dec3d517aa0f7a072cb9101ce2f4c07243b790ea20ca1d9c65b10650ec61948bbf06490ebe55d8384875b0f6c60283d487572b5418a8aa88753268c4cf8baa855f24dc49d8247848e2e7a0eacb9904b2094a0e8c3e308020f7a0e5c4b7030e122a0d7c4090816068e30f86b083430abc5cf41998e321da20cbc3b1134e2e6a0cac1510b3d06463e58c430f8d060637c87c281eb250449e814a801706441d48181032a064c6ca819903a2072c00581970342068c6ba8d631aee34840d780f51a4634846b28d6319e633d40648661172103d667d8d0f01ea348c6b28d050d3503d668e8d0b1a3634c46a280f51ab5072e0e58d2b03aa05f46a041d183aa05f40e88d451aba002c6bb43a99b6636f20c8cdd11b9e0ea46df81911b810ea60c98d9104120844100cdb31b75064e10083a9039e35740c981d11a8d0ea66b981cf1aae35346b88d6517be358a0e7c1931a8635040d7819d8006349a0c9c003039634b2001c1cf07520eac0ce8003074e064a1d5c19b19f10ea61c78d08874f331c2e28cc8874b3a040038e8287433aec0028ebc873f3b2417c8eca873b3e2c4ff8f8c87370e6c5ce8ffb15863ff21cdcb951ff612747fe4397973a40945949022872b41140bd904683a74134004904e83a3072c69881d3071e068468641cb83a20e540cd81ca872b0e3c685419b99e633d40cd808d17210e4e75688c71d5d092e1258b9887231c043e1438f9a061884682438d829e05840a6438b8b521d3a1c4c70f0ed90e1e4918382870b2ac462f8aaa85bb2e441f883e705ba09321c1c929029d0dd655d8aae86e30fbc1b3436f8c8216942cf436d8e3618843f3824a86d3099c0a5436791ca23ac1eb40a98ed60d7c054814e86cb2e745248c5514950d8e4b58b9a86bf1da407f876a86bb00fc1b5832284ab09545cc435b96522e721acc507173d0d5e32d835590ea1ac21a3cb9f166e288458043439432286c0a543418e922e5219fc6b5061a07ce360814e83e307c40f98148867b2c4c5088b0a866312342488ba886572124423884d17222e5402080e8863b23144cd431b87de0fc418cc69517210c5e0b8824a862b238c474814a862710e421b81488623123c2498ba8861f2e6c4b88c5512e50c3635a80d50d610c2e4b68b9a860b29145ce4273933609cc4c8425d84ba053217fcabb17390bce36d86dd17550bbe53e8a7914ee29ec0a786d50dae2eaa173cfdf14fe3f82172c7b110690b8642782e085c726c44d6814e85c3190c43a828a85bf2894511814a85bb17fc5cd42db9bd63802130ce3904c238ea16cc99b1866265216bc97517350b564cd8c3513310b4e5368c5914e1037e37b86ec816b02d406f86b6859b40340bb900e84e7037413942cb93e6098a163c3d9181e0f52162cf231e710b0e7cc81751f350ace81782b2858310b428042b99822142215ac7f517310a7e14f903885670a7c81b42b194f229dc5d542af8a162fd428042ad8d6e309435c42a9972a1d2408287468513280c2e18288854f1bf40a742a58a2e07d428342a38f3a1bb2150c5170a0d0a3e5a0828e853f40cc0bc9034853b304c1ee42918f661ec40a5428f8e321faa13ec95104f90a2e41b8c5310790a263588c370d6509e613c8b90850b2e4442786430d1d09fe42788750c862da441b40b18162)) (q (ReplayFast.packedGroup 6 0x86656a9004807f15bc01f845d043115be5ca8219008a00fa2b6c3fb1721074e82181d28ad7064c05e44ad895a122a095cd650256358a2a3c54714e115a60a582df0e2e09922b3c0350061021e04380850d61159635b80950d6104ce09381328ac71b0c3628baa8ac3180c185455f985a0b5a2aec14f0b720cfa2aacad50b8602a22a9c6bf0c261ada257c4af0915153e4628a748a9b2b542e18914820f1f0c08387c68a970b3c15b43fb87f627945cd4549807200c22a3c12714d1151636586c91755025e508840480ef025c03b419b8eea053a0bec61f1321000e001817d033507866f281e11bcd150e05283408a8308f416c8263117a18540a7453f8e1e29c4086876e8a43269430a89968333066438c85208a7b37943c58de68a772e64386876f02160ad2223cb990e1a111c085876e8a730c0c17e81488a6b246462b891a8a5f37943c18de681bb266c06e89908a5b38e44078e3a8247048c07445278dde105a292c719159e0664290c0990edd04fe3fc8520811b023430180e6827735946b1813b027e0532291c417029514863ff8baa8a3f3d247af407780ee107a28ece9d03823a7a254c05909510b4616882b68a07140c11e89968a0730d430b85028a370fac1eb4519881a0284207450d9fae3f9a0cbc1970299142e10b8215053e0e6c10082b3041114263fe814e8a0f0f6c60483d68a0b385c71642778bf605fa099c133133109ae30f899704d609dc35b450193f21402281c23d029e22e44cd45018c3e170c35844ff8d7630cc35a44fd8d7e185435b44fb8a2e067227bc61b02fd13ce5c8860310ae10ba277c5b70ed6029435a44299736053c11e8601085113b65cc87190c3e2d041df40e18f8603843e444e997221afc2fe824c85bb2e7424a8b950e022b0c209422984520fbc35f82dc89cf211c41e42bf817e03040a441c183820afc5cd43838706203c40984e68707202c4098815101e0e0c5d544e7925a053a271cadd096e245222cc8a908b1138624a80410641137e05f80c103b913760ca814a892707fc0fe849289b7211c41f41d9972a0f240ec841a89b3184c35f86bc89af06240a444d597220bbc25f85a908a5134e435887b0561134618686b5014e12fa08fc7430e7a0d92054c9151232047c05444cf8e6a1cec18244cd82b605be0b7842280f72e4405f807a8997056c0c1842289932b5455444c781b2038c35b44c5972217fc35f824c89871bfc0a7412f882604bc18244c1942628540a544b9942612e20f8c14903e2055225fca7b14fa053a25ecabb156512ee17a80c1093512e6453845889670a5414d8ba889630aec15b44a9806a03040c28030854b0a945cf44a790e22e62252c1ff03fa052203dcb91050e01ec07344a182da108a0eec435086605220d3c1a717d606a20ecc1d903ba053224fcb95050e056c0d4449b806e063c01844998ca605fa249c30706120522247ca1d143e052a244c8bf087d121e423883a83df3b6c77741c5838a07ba241ce3f1ca50f1e7098e28872f384c717420b841638020f2c1e51bb90e566e28ddc843b37146eb420b83660e546f641b383ca082c6ec415382a6004c10e81b283cb080c0f28dc6871b0dac493893106c20e321c9c78303d20f1a166c8750cae20ca151ca1502be1c5437c82a2842322042d74003800608420cdc0031aa6066c1c98d6a8407000c10182cd1aa9085e10b839688ef3f747f6446d9fb63faa235cfb51f9511a67da8fc888cb3ddc10944639e9e3d92230cf4f1ec5117e7a68f62879f3bf478843c39dfa3c4a106c20d1dcd06d672f81b4874f38dc72543a59c6a392a1d0ce371c99002e0058df8873f002c6fb42119aa6080a001c211000634a2108cd251a7d074e81e81d2841340ec0e94201a076410205ec0bd1bc1069605e8dde801702f40058de2832706946e440bd873e08041088209017a064c6c9439f834a37321cec1a51b95074e81f81d2853f40c414f4397a03e0e5a1cdd01b079d085e7fb8216842b3fcc10a42139f12084a107cf87041d0b0e7c282c3073a3e4a161c2c31f410836755820c840f3aa410342059d4e08120f7cea303dd06d673881b4839b39bc0e641c79cda071a0e2ce6903890e566ea820b83ca370a101cd69033507961c983950416080c6c58d6703c90e566d98db487273544166cd251a7500fe65c803e843332dc01f41d38432074c1ca904a83a7074c829421984320b341ca9048859b074c8284217842e402c1cd9002842f0b3480a4215842a40241cd9000842b0b34809421384260e747cb421385863e92107c20f073a3e52107c2c31f450836106820f07263ae2107c3a11d8d08361cf8ed4840f081c10683931d6d08361d08ec4840f0e7c7694205840a081c1c98eb4840f0e847614205873e3b420f7c1ef040a0e4c759420587423b020f7c39f1d9d06d60da81ef078639fa0f7c3a51d19073610b81cd078639f20e6c3a51d15071e10a81c7078639ea0e3c3a51d11071610981c5078639e20e2c3a51d0d06960d2820f017a363c10341a59b6636e20cdc19b041a08140f78d8c833736cc6db403f839a00fc0cd81c7034a07141d3445d8b56010c5c8445b9efa0fc47bd436f862a052c2df836e863b14d418e415582be06340b6815488b3000447088c11141115e0a985f50bdd0e263ba838880eb054c03d8074876721d41d9438b87de) (ReplayFast.packedGroup 6 0xf9c1b3468b818e014c0184689848a06fa0edc50f0a26076a014c9f50151009e013802904951a1e2e187688d0b286c303468396821874328453b892e0d92223cb990a7630d42234681973221bc2f7814b0e260ad233ecde50f26379a33dc5c310ea0d7a33cceff12623c0233ace431c8a098470683c68aff14642bf840e8a03140443e417b8a2a05ea339c8e70ce3170448a466f94d231ac535466d90fa1c643fb466b9626169a2eac5d5173519863ba8b9b0ef219840cd4637847a18dc30b82628cd3186c35845d58baa08fa31ccb9b134218e222bc4bf117a29ca12fc25f04b22ea2210c61108ad034637d87fb0eea1082067c0d1019e0c9a24ec49d173a2aec5ca460f9722183c61184c48b3739941498e62817b166c05e86671bb502f605e8df28ccf37946f38bf11ba5146e1b9851a8ccb0fcc63583048cc729f45cd84bf0cc317fc11f465f8d9a1b4c0a742219722052415f822085831e543d087a317322e7c29983730aae0b0232ccb95108e167a0efc6530cae052a0edc1df03b62ea232ac5f902fd19464c88c631325192e4fd89ef07bd191e4e682f907ad19166e08395172a37bc6f881e11ba60872212c3f1084918c617586308c83254c10f463f972a1dd437e840e8c7b1c645678a688c7701140ca46399156142a31bc23d029e22f44cd4635862a176a319c3ed175118c61f383de8b131624036460f972217fc35f83188c1721c441943a7963a05e21d0c3a7074238e471d8e311c4a2fec71144d391de2aaa268cb1501c10a2e14588370ab22e7a235c0c31069084e26984d0840b084c23541c7838e08120d2c1a51be5166e05e8df488d7166c2354207840e3b92302c2071dc50a4e302885d05262e42302cb9510b117b6038860a8a970d0c3074277802a152a036c06d0bd901ae03582768b0b01b4302446590ea11922b3c0710b091166509845889331e7c2fd8498899b060c266449b85f6126a0a9c00d02a510c6029856685d310cc17440e79296039a0b7c43102dd18be3ce86f5082d12e649e84b88c5b07045c588ae872b08341ca43bf877e2e62315c8ef11da052a1c7cb37071d18a659d81f68c4f016c5d446258f42073a04bcb9f126e2cdc04b420f9ee6083a311c5c30ed1182e3058b9c8c3324e430d82628c270164018460f82961c4c3cb86068a9707742a5460d88ba0c82305c4bf0dfe10f2304cb950b4a167a303c6f9082d18160348935118617b2234c4690295178e2f187c28bcb17945ce45f58b4206522b4c40907c111a603580670f2e15a2061c0c30ca22e421cec39d08d1159e05c81850acd082e0d9820b05b607846e943b5876a0f2c5cd459d941e2b3425e42c38b3a3dbc16145f197220934611831883371de40cd45ef8f4e1e940a5457f821a053a1dacf51076a3d4a23bc021003e04ec5c8858083a72e747db8fc11fb211dc10b829f03a60acc1cd857f042917b61a188a7087d17ae77f8c0d1e0117a64fa86b08bcf28945544257918a095a0dfcacd037d17963808abb060909de11782768bc7312c3e045e19732388c1e685619c5a390a095cb911a7204aa12ec5611735096e12d825c8bbf2e7437e8304889f2e7c29981f5089d0a3e1478b9886f3251c4a5814a85d30de415d82e90a95177601b8320878339241e08e231c590bce59b82f28bb717042d281948b1f38e42c78e3a8bb30c945ff8322804b0f24012814c8baf166c7e245d58bfe053a2e9c65f0cba052a0b7c18d02dd17465ce870507e5173e4f7899082bb057421e45c98b922e722e6ca73188e29b22e5c7a116322c322e4c43d1882102a2e3c21b065116c6081876c8b5f230c21f45ad962a2c322d5cb9904a62f3c12745a794222cdc58644f790de121a20cc41903db1c145ce40e98aae087a058c091023602c2073c65509ed00b6073802d01d107a66f28de703d207b40a641f38d7e07ca019c1a90066106a2d1c5c30d69167e5ca87011576103226dc87509b504ae0018203025635322b8c2270a3515be18f8c07064d157e28b83a284df196c137451d81762e44328883c8a172e6c2af842684332e7410c8fd908ee15fc28544658c8620f222dc2190a150e7622d84648587116c161420d8ade0e720e2c51d0389081628e8204840f147410341e58a3a08320d2c56f0349064e2b78192807f00fc2b781e4817b15bc05e420b8ade00fc10541b38ade00fc0d942038ade00fc10140038ade00fc00142178432085a10ac219042911ae2b8846a88d315c4234420f88b6083a109c45b1ef2084a2cec5711f61166e2b88fb28b331924326814a82e305c42114597859a21d40a58653106516560b982528b27391c1e082611c1a385a2c8cab515722eaa2c2c0730b6e0cfa05bcb95016e16a43bc85848b1f204c407814e8b1b1e543fe81908b17053c25f88bb14dd16264a189450295025e58980968b0f2e54220858598820d022b0c9db0ac10d462e18adb122900f61a8803d064d0bc617882f70291160e5cf87a916760fda2c0cd650d8e358a2bfc2e71fcd15f65ca85a510ae10322bdc03f0ade06cc1e982da8af30d341a78ba88aef27bc4e944438b62168c0ca43bf8886312c1df45758ab220ca17ec3df0a0e0bf415f456b8ab22d845cf439f914e0c12005c56f073e15d46e985730ad6002a2bac1a5001515ce0f08dbe8ae33e9c5138fa88adf361c5ce87051b11))) (q (q (ReplayFast.packedGroup 6 0x2e74238847f090212bc56f831b096e11c423d847f090211f425788c50f4613ec01d8b9f173a2b7c4fc84e30e821ba431d8051109e152401c81ba80a3014441b835b164221ac43d844d0a9200e418e85c5064a0ea4497891680a32e7401d84b708e211ec23f848108fa12bc462863b096a128c4628a0f15be20dc43c8549007217140e48321064a245c1fd805107da24c433185f489c72e7c4fc88c509ae1e8c1eb819d08960fec1ad82450b661c4218dcb990f4a1e9c18a870902a21e8c27d8a0f173e2d040df871b0996090405640d581660e04238847b08fe120423e84af141e2b7c26b88c50e9209141ea83d714d217fc4fd80f90ca20c5411780d509c6021418d40ad918a135c3d18b9f07aa0f5c0ce844b13f60fec1ad82450e2202b432841bb837606aa31dc47f09022a9c27185c50a9117d612f82528b67186c32845b18dce053201dc03b109211922c4cb61076d15de49b866a8a6b27f41fe44d7926615da169c07301020b4a12cc25904a910fe5ce88ab09ad0eee45388c1087d0cee37786390ba90c66453830a852316cc2fa41e78f621ecc18a82911182162202fc7830f16053a02ec10b0b61013e39e80f90d0d00ee3d0803b173a2c9a01dc6f3173a11f4240847f08f6030c5cf83bb07021d1c50787a3033a112c02e806108e22b7c01d8b9d08fa120423f847b173e0eec1c0874708e21e8c5cf8381033a1454507844b0166030c56f8245037e1bbc07c8315045e0e6c2ed81ab0e4e0c940f3833b071a14d201dc60310921e741178933126a091437785cd0ace02ec37a83fb00be10bc1f183190b4a0214045814f0daa18ec071804f0f8207b401d43198632168440f842e8acf02cc43a81f30ace053c30a84fd0d76260c2de86d714d1159e2b385b7130e1aea379c47d08f61e8c5ce8b9f07760e043a386f308951d2650780b3126a091446281bf14e603e425f822f062a16d2379ca0f0166091446281bf01f208bc18a86f28e8f1e8c1238b990f290eee1dd86028e8b07cc2b385b70e8730cc35d474186fa0dfc120815b03e11c2638485ee8e7f0c5405380950bea230448d4711941e198c12281bf01f20c542c2814b0b6b16d42fac5f502950b4e25f8a7305a622ec388814e8e7b27e42e186b1015a155618a85548e7738e472147398e361cde0ad84228e6b07cc12643bb81862e74238847f094e0eec1fd83210e631e743cf831507361cc435443bb8f2a2e6423f84710186106442487a308fa2b7c31e842f008a0c841dd83e7084a092409680eb029e283c37747338b720bbc5ad8877106d1cc645f806c8e5f2d040df43198e5a0c6404980a10ed51cb604a80a50ed51cae5cf824902e20902331c8c5048a198c539472984820f7a393cb9f06420eec0ce844b0a22018431344fb973e0dcc27d45b988a601142dc45558b8627e418685548b7316e41264725924e053a374c8c50dd10ce601c803106720c92375c7fd0ff604fc492814e8dd327e4371c61f168219421cdc5c10c750ace1cd82b2809f016c027462786420c9402886268d7b016c35e404f8c662ea402783de8d7b18cc5d4804f07b1082e37186bd0415074e37581d284331bac10c457b8dc61af42bd445b8dd6116a162c6e9058900fe35e803e83671af40d940038d7a000a16dc6e305b5002e371800b1c12388214fc6eb053d0ace37582b28e471ba478f47218dc6381a38fc6e31c091c763748f208e13230403646d586520fec25386d5064915de47285768c7b180c4248419013e10ba20cc84907c618f422941a993f216fc48a403b883200ec0d447079682283c4628a728e0b11ec238847f090211f456f84ad0e32283c34a4449973e11245fb819c8e072d0c32846f587ae2f641ef46f38b7e27e427146ef8e1e29f434a45098ff61422357c6031092190c0f9823b07c618f602285b987f60c822aecb410c79042601c868a820727e427185b90aba08f4357826281fb040c3e0810901fa1a52376c9f90a9917461f483d48aef276c5b2864f0aed157632189f909fa1572081c103021e29ba253c3ef09c103ee0fa84a7106503ce07980fb060910f60f6843d18da1742054c5c3061a02a226dc6a909b518965cf8b150c490c7e601831e80530c34014416582ca055c21145eb8bd63baa375d02b168640b2374cf150dd23c5449d8f168dd32e6c1bb8f16878338cc1e046e7900209b45cc46e58ab220d213dc7c304f61f1a371cdfb0f4637f22c9cb991c4a38c42c9453580ce170429a46e187de1b2216bc9c7137e0b5a36fc5d71fad1b6e47088e702951b6602283208bbb0fe42ee44d7973a29ec20544838316135a0e2c48303891b5e07c814a808b11740228b948dab011421746d19c7209a471d46cf8032096c1368e0d1c76385c2b046cd881202ec1ec46c9881202ec1ee46c782960de421f4535862a14d2101c38107a904ae35e820302551af669080c31a451ab670c8e2d0ce91aae2e189f91241173645e85cd010201cc25f8b9c8d531e743cf814a8d472e6c1b18c65084d080e10185808d432ac46308aae8d2f2b3c5078aae8d2b29bc62d8a70831f06340c782408d271bf41b244ed973221f4276444f973e10b4227463387ca18ca348c8491069166e0e38e431cad071e2cd81c6838b166c0e241cd8b3607320dac59b0369048e5c8803302451a3e1a9832285cb2d84172468d86e6) (ReplayFast.packedGroup 6 0x1bc4385841682f70a341ff817a8523077c1324281829609d630d849884cb21d41db8c4d106d08fe2aa85c313f219a2119ca2116c22cdc2e541eb8a56144422641c980de08f430a82ca837f0fbc19041bb9156293a0d8c3d9058e10920d4c315035106ae593839081f338e43738e3a816f1c54132403b8c8600ec5ca80b7109e2d8441a87b305ca2b7c18a80f9036212f45ce419f8b52058e3608452820b06e40a785b707a102de01d8b95109e02dc3d1846481fb22ec493891681f3019431a40d5917a0b6205bc03b172a11c423f80b707f618342cf8b9c816f2e7405b88c501aa180c5cf803b172a11ec238847f08fa2b7c55d8701164e283c3e080fd01f20e041b98105047d03e65078b950e022aec4628b9f089609145398a7b0b3e15fc30680e3071502de06a860300762e5405b80f9173902de01d847f08e211f45cc8249173e11ec29982330702113460880b71739056e3548690816f2e543018abb0c7e02dc2cf823d084a183206acb9f01aa1e8c0fa883d10de2e62079c1f308a5035606a80f3173a283c38c872e81e7035423e847b09ae13ec5cf803b172a11fc2808b9d157618fc05b815b070224d41578939033a0d6c0b1895d033e286c38980f282c71bd41fd823d06c622ac0a783ef0c2e0e2c21780e30b4a1a020adc03b172a11f4238847b173a02dc55d863f047a035427d8b9f08fe058c1fd860d081a1bdc0d5835b0a16229c027815a83571134122850313f103ce07980de833f24e431a822e809f1e9c0274163972a2aec31f80b7047a0c3c30140d588fa11ec5cf8b9901aa0e04157844b007624d45ca8939173e2e7450786890e2a056a06ac0d500762e645ca847d08f613ec238847f0902113c5ce835b157618fc05b8639047a053c2ea850b07f6229c306827503da1bdc39589f902a2052c308826282b70c540d540d5807611f423d84fb15be056c01d847d08f613ec238847f173a2e541fd860d15be2aec31f80b7141e161c20687770ef61bdc0dd88c501aa08f44f189e102c618444fb819e83770c542c281aa82b7056c2ff81bb1739056e01d847d08f613ec56f815b173906ee5ca8abb0c7e02dc507814f117a03520d5c5db0295067e4ca8181965e2eaa0adcb95157602dc0ad4163847a0354308826281ab2e7c0a784bf0c720354539415b941e0c3c07f823c820b04145ca40ff972a29f437e869501fe067a082c5a90a861a62081ca0f097903e659387010bc503de5ca87790b520d0206ac245015b0d6c226409998920b4a030cb9d029e12fc082836480bb027c126403b973a00ec02e8b610aed01763d0803b8076190a02dc603164e060202bc7130d090146462855c809f187432a403b909221d441e8643173e00ec0278373070211fc5ce8adf141e1bbc593863908e2129c357404f80761e8c5cf847b08fa112c5ce8a0f048a173456f86ef08fe11c425386ae807711fc5ce803b173e0144301804f06e60e042538b2708e22b7c424873106420fec212863d061608f445386ff0d521f042e0805c809f1e8c23e82490f2a2e6201dc87515be2e7c056848108f62e74028803b08fa026406a8b9900ae283c26b87a309f611c423f804f01f20d6c22680610a561a2438d873704822e642a480390b8a0c84192876b07ca0fb402d86bd04be0a0414b81eb04aa03dc15540f9973a283c1c0803b0f4611ec238847f09022b7c25380f904821cdc38d87690d2a06fc2dd84bf167a0cec2ff89e113c60ac4422873281f318e42a480390b8a0c843b583fb0cc20cec3c581aa81ab0e043d18c5101aa05442e087690e72090206ac7a50f4e0c542f78343015d015e2558099173e02b4028803b08fa11ec3d1847108fe120456f844f0a66145428880d50a9221d402780570fc21e8c56f804f0a9200e402b86270e360a5c0ea40d5973e09040ad872a81332e7c056838100a200ec23e847b0f4613ec5ce847108fe120456f84ad141e1bbc06a8875173e02b4240847d08f611fc23884ad00a200ec3d184fb01322e7459340d5973231443828b410a4a18dc11e84bf13f617fc18780b387f6276c1ec409995be2e7450786ef07021e8c31c833904821cdc38d81630ede1da404c833b029e0fec0b085c6815b014401d847d173e1e8c5ce847b08fe2b7c22580ad016611ec23e87a308962e7c238847f09022b7c2568a0f037502ce06a80b308fa11ec3d1844b00c22e7c0ce85110a2a11c423f848115be09245cc87a518a20c5411785c10bb60e6c0e4876a81ab283c07c40ad80a200ec23e847b0f4613ec5ce847f15be02b423d847d0f4606741ad847f15be09245cc87a50f4e135c31c831507ae0fec08187a70f4a0c5462885ef0b820a4406a40f9816623144998245037e0f5407c89fb062a19c411741c9835607ac31341bb92660914377893507aa173420485668207229c50c848881ab0d7c2ea40af914e1222028c051173a1e74326822f015e283c3ce831507761662028c051173e035423f8b9d06e60e0425384b708e211ec240847d095e231459386390c06283c3d18adf0f2a1e743cf884908322e6418a80fd0392040c3e0810903da055412040d5973a11c423d847f090211f425787a3173e00ec56f844b01aa06ea0e4c73f01c6053a0ddc7a3033a135c056839907ad0146321847d08f61e8c01d8b9f173a01441c080d50895014623e847b0076)) (q (ReplayFast.packedGroup 6 0x1ad4328412790e20c043738709070206841228939126a2e7455d86291722213c321871308e2049c455895d12b2093426281f30dfa1aca093cb910c86213c30f8b9d0b920c142ef86f702961694229858701e61b0c3628139024e2a34328814516a62eaa2aac3bd048627ec2aa82be8d6b049c2e446b38afe104a314c61f0dce0684122830107de0ef41eb89fb0186194448881a281e72e4442780f28be318ac08145a9973e1e8458c81f68b3b1ad418681b68aef1ae461d86b28a53213c2944537973e1ea431445298b3220d2179c443029d096614a825885372e7c49b82f2801314dc14d8008899b2e7455d8b270e021992237c7a10aed05e60bc8baa850308bc14043f383822e7455d8b270e020fcc635830488cf07e426641698a5205a42378466814b16a422980a50b0d135626a82ef0bfe17c20fdcb650b3901d60fd80748e2f2e7437e8a7d082913664d284d912220b52099c133029e1bf42bf47138f4620f2378c7a3107909ae30f856516822e74290826a8d27155c02384390de109ae25f869304d51676472859c85bb12fc16e41b794ee29e40db4595973214cc2ca4711908e1c2e35488348ac3385c2b083248e1312540e5417b892205ea382c39507a60f42379c6f70609068e43881a28a4f1c2c29345d188121742285c50b0bbe08f225dc05909751bc615f82428dd71e8442386dc8673383470b83388dcf15645b08b9e83ef07dc63981ce84a72c9c37c86070c06212438d823504a51b7641a8c3b1075047608e811b155d143624e850d155d1b5e03886ff0a8d026650780988947190c251408790e2021a256c11b09591abe3578b908dab248c37546cf8076129c5c846c187de1bd235ece170bc11ab62cc86908bd3170c2f443ed9a9a0fb2352c7a30f42112a350c35b1632112234fc8c513f20d4234cc0c3017614022cfc0710b3d1a26422824c805321d44fa80288ad302ec2b4452590ea1492343cb2f074d026e0ff809a820f180c42481068d0b2cdc1228296872f052c26086f906090ce61cb83388d030a4c33a4679914e16ba253c2f5094d151e3ca85090f9911c61ad8b130339082638c8546840308041044099813211c233ac79510de20f2338c8bd0cdd106620c873a8cd71cb40a742af9aca197c6b140878c3e27e404382ae8cd3180430b842a8cc7305c0ce466185d615a202dc79d1092016a057ca19015d19560958d390c8b2124232463f8006087226bcf0d0c4d0a861b983e70de90a5e1b982a083df02ec14b83d682eb0e1c0ba41c5876e135c33c81ef0b1e071231ecb41118a19ba31dc0c304c905d636e81748c6f26944cc44ad811e17ba20cce251732106425686748c6b193c47788ed02b5013e324804e8c6709041d645b58b6e1daa14fc14f047a10aa146c64d00ca16d2059c9db016503ee06187a301f50796512879d051906d60da81e484030a7c10046278e3a3cd20d2c1a50e4102f605e87208c4737c438f45b98b722e4230ec7a31069067e0cf8b90815f24d405741eb83d62e7a2f6c0790bd901b6034806c80d701940354277802209da163ca15058d015e3cb8056887b10f45ce44998f4a285438b80de8673126419c460b8b6e1ad2196c32d06660ef2240cd651ac6120409d45f586e60fac28342f790e220f2078c69501e20d92084c2f70211178e0fe81ff05e1127e5ca8183093d176e34a8a7316860db2128c25104aa1c6c34445d585d60fbc3708c130d9904260c281088b971a9443d869f0752098a2e3c6ff046917065b288e515510a76727832483cf2d840f385768057092c015825281670fc414e80b28b771c9421d45b390de1e5441944b586e612d224cc4990d5916c679e8f44887708f425f843b029d08fe43a823e8b3f01cc3a241bd86e606f2251c7950945162e25f8a72835323140d445818c2a10aa2b3ca7705620ea44f0830e867f07cc3a1833e8aab0b44328454393de19ca0e4c079039114f61308e0c8a570dcc31845258b7a1da2281c3150a0514365078b9c887722f4455843a8a07231437643bf97322d0430f887d0e320efa1d9cb650765138e322871e89af3c2c391432b865620ea261c64304c912f647186a88933126472144b587ce0f72256c2db000a1b3c0f443ed85b60fb46f3439b9aca358c1cd813a89571e540ef860a8947212441e449b8caa052a24cc3cd1c49122650786a087db37041f68b948903001432f426984d216c223fcd37172237045ca8d4d0b02082a23eca7b117629ca23dc4c306c911c604180730102162a20cce251732390c33a84190b1d09b671c8e3b0b1e09b413483c488c738e471d826d04d2086a22dc8e50775115618a83ba858f1e5c163444f9dfe3c0433c8724883314f416d405d80ba10ba0a1cd650286358a1ffc871018620ca1f6c2db041611546f241d597320a540ea41cd9cb607321f2c041037d0f561a18ab087a337bc38f43bb955a31b455443b79e121c8a1cdc16b0cbd0e6653c8a7710ea170c35a830d036f06dc25f439183f207ec0a442d388c63d7c1ce820f05a50d7e16d8e18868321d4311433b85b60f1a02fcde51bce07a40b0805e867338642f041c7838e386472b85e0864b395c0e3431b85b63864716430b85d618cc2bc832685cb0ca45e1832685a711b42eb850d08b50b1e38b860680a7014c05c849a855f077c0a585bf03290a5e2188240851b) (q (ReplayFast.packedGroup 6 0x2e44321884f033e27e403b8a27157603fc07d4077800e27e45c8884f0c86067c03b8b9d1576283c07f4077815a2e640fa8b9d1576283c03b40fb83e208f41318615026501de0f8823d0a82098c1228b370c2a01da056c0071722190c4278009015a314441a40ad8c86213c004883680ef11341ad812680eb12341a783b080c70fbc1208568800f001c21b8439049a24cc25d824106260afc03a86210596267c2ab81c913e6196c1f785690722289c1f984a7173a1ba45cc8077015a125c0ea856510d621ec0318700815b155c1f785690762086c0b5823d10ea1592031c4970a76146442882b0800f001c49c8274800f001c0fd8b9c800f00245ce846f096e2e742ab8abb141e0fcc253800901f60fbc0ac8063173a283c00380090aae03ec2ea8abb09760fcc43884990c3e066c0fc89fd13d609340c6883710a2210c158811f02de2a7c33c80ad029505665cc817b031a128424581ed02b214ec53d817882f7155c0f58b9d15760fbc01e817b0976090412683bd03420adc2008407048a0b240a2825b05060a541354179908e10342bf845d02c2086c2b740ad8b7e0652031cb9d141e001c2ab80c3015a057c0ef83150cf1001e004855701f617545ce8abb07e605ec25d83ef070224dc1eb8471077a06840ce80c313f6100420382450a22283c0a2800700c60a0c12c8b9d141e030c63188710c3e068c1ff86e30aca20dc35b84ad024e214408184c70d962b145658a5302f109665cc825f052a09ac0af816d045e16f412c862110ea1ac2135c557077a2e7423883ef07ae129c15f8555056e185419781270ade1174065870105561e4c20841f9802e0df42aa8245034103ee2ab81f901f602b2126c557057e02b2124c2bf07ad08a64238701081d07c65ce86fd14fa0d920eaca27026506b63008546833721c4135418f83361dca086ca130cf100260048b61173d037e43583a880132d945b0800901be0c041f98b91109e190c0cf8b9d085a289c553847516a62a7454a8b5b0b0a063c5ce86bf0219063e22985b90b4a19fc2fc84d501e2052a099cb9d021b049c59340ff973a03fc37b8b91109e190c0cf824d06ca256c30784be81ab08f406a814e81ff2e444278643033e2e7411785a508a61afc25f80ff0b9225744ac828481ff257c4ad828481bf002421c84370dce0afc056c3010976090a052c9eb056100265ce80df17220c043738709014a2a9c5a98aa3153a2d6c13c8301173a2aec5c8884f0c86067c384813303ea13ec0d6837d031e0dfc08684b70602063c245848d092207d427d81eb173a2aec5c8884f0c86067c3848151015a002407f8585047a27e40ea410d848207c40af816f03da0cf4206810d0b4a08f42c2814b0c3617e4187867714f6159c08b829e835b07d427d81a108e20924122863901fe053c114854082670c045ce8abb1722213c321819f0e122e6443886f109f606b40c780ad048205bc4fc861f10e22e74321884f09b204ca0d6cb910c86213c5cc88710de213ec5ce819f08e2142c31c88a7035a16942f7883c84f309e459382a7914e17920eacb9d04c6186430a814b097e03c2004c1f5173a2e441f98b270a6600240b9863903aa06b422e830a845308a44fd83de815b0c040c7804f0c3e21c45ce8abb0c86213c38489f902a22e7415386fd0dee08f40a58997114e0914056850a854f2e74206836508ba04cc3458552835b2e44321884f055203ca06fc0df108e175418086e70e122e7455d8701154610345ce8b2706ca0c1409788a70afe18540708601105a20c435487c1010a038c35d40df89760fbc18086e70e1202941f980df06fa063c1bf82410722057c5518a9d152a2e740b781ad03e207b40ac82a7173a2d6c5a98aa7108620a417989eb05610bce2c28a7d14ee29ec1d4861904c6052c30a82f2854f0cf4206851908ba15bc10d8a7b02c201820d6c6e9173105be1b281ed02de108c38d869481bf0c043738b9d15760ef44fd80a50342091429083ef07ae030c25d870907e62a9c55181ad03ea11c42c2812708860a9c18086e70baa2a8c0528b9d15760ef44fd81a1035a1ba41f783d701862a9c0fa8471048a148409384430b0a07ac203840102f60fcc41188270aca188430d814b028a037c38d8258854f14640f686f702aa052c30d8554835b17543148b9882171bec207810b035909e63018847035618243544127973a12fc209843f054d029618086e7173a2aec49a893904f20c043738b9d15760e043848127173211241ad80a515461b9c1c08301024e0fbc1de8401173211240d085330a2a0d6c29881f503d6091449c8935173a0fcc19486211312051412c871b153a19ba194c6e706020fbc1eb80c3077a10044fd84bb0baa12dc5ce8abb07e615540af818d02aa052c24581ed154e2d4c5ad83310826110c00384bf0b7a0ac436586b8814b2e444278643014a2a8c12642798e021c2413c8b9d0dce0c0455d8709070217541f783bd07ae27ec0618aa3173a1c04593884708260c14097895d0afe06ac3e0882d098d09e65c8805b0afa052a126cb9d087e093437e8a7d082509365c88643173a03cc0a785a50c1e08bc4ac86f2828b15e41988328824f2a8c30f887106021b9c38483810342091449a8b9d1576049c2ea84090dea2e4410183f1109e190c28e87130bde11c42d28453055209e435380f312ba) (ReplayFast.packedGroup 6 0x1a7c18180550a9109765b284ac82270e44252845e804b00940958d391092190c3d18875107903d66ed83d0804b142c3d184e109c638340178e170672071c27c84f104de13745cd8b9d164e0a8c0238b950906052401a815103823704242847509b22d9407a83b904ba009469c847704163534089803089bb011c2718e0d1c2e0ce427c84f109b9142e0fa87a309d913ce69c840089c32e4432244dd805e289c21284d985e2124e1f7824884df00bc02384e31c1a385c19c84f1144e1e8c1378493076509be26c84ac804b0094149826e89b32d9417882bf037913462688b9c867307fc19c449389f213c401783eb0492124c19cc5e10539071e19c81f51c9e071a19cc3391c9e0c9222ac3370645088e2d9805715aa194c22a402d972a00b40c18185044513563328b9c873f2e74509839e821f2e7437f810f101a201c2c8841288b72b5422d40d18e1a0342258c2bb09c1094e50782c704a511f62de859c887b2aec55842dd897e06dc30542599422096458a82dc881721d434f85e911ce238430d826702950c7e135849d063d07160e28b9e834f10f42e4840b093a069a165c61f10e20b2a04ec09d123d1136424844c8643053c28486170fed0b2e23e89f301c60b2a18fc31f064112a63878524865f2e7c29982b8844f0bac1f38227057612c4318832f05c90d2e2ff84a880670d2c0194321893a09ac19044d18816310c20a44cf88262c745d544cd967a21ec565853488af115c5cf44c5959e1bba257cacd0b810f1636883c50b1d12b65678aa88053170c01440e78bee039a254c6bf134a160206ac08100e6020c5a080d4816f1e7451280b6894319ec335441b8db627bc48a42bd9bce379471c8e3b01f2204c1c9417b876e05ec7804033857a0c9a012cb95007200cc012841a893f27e40d142fb90921aa4372418b83160bec2a4442b8b6e1de411843a38a1208f4334814e819b180421540c9819a03241d1449996ca06aa246c1a905be11aa23ec61f13e621c432d86b688e328845678ab088df0f644fd86e288d72b3418a8aae88bf383435e445d829622fc36342478f461e841234457942e115a223cacd08f90a3e5cc828f0c2e2d0438c84470332053c25f88bd14e9115e58a81ce88a70bd407f4431861210c2226c5fd0b19112e21c8240884b2d94264442386e6155c0fc412f973a1c0455d812e849f188430f824e88232b3c0dc43f7800e0ec45ca433d85d6095a14dc915124206541a9829a838b2cdc19e8c4f07ed05ee1db81c5124e3bfa075c17b0c2a03ac35c40af91c602ba207cb9f0cc60d620c6c3730319099e2e18adb04cd1016022823a8807061c25744018af6082c5ca43ff884a07041904033972a00e401943fb810201e415740ef81de12fa1fac14b0b7a13721f9c2ed0db106960d28de5017a064c6e08dbf17de379a0e1cb910086070a129c79d04a502160428b94828b0bb40a24115822a172a031c2eb00c50e5e5b285f084a30e5c5ce422d845a0942085c10b17290f6e04186d6876b318431a42f781860bda146c06905190ca61948b90835301940d4407585da01d21d8c2ed0e110dee24a850c852f0a5c5cf4233926e08ca0b8c43503fa05c215ccb9f0572112a0e7cb9f080631a40e7409b86f6026a1c7c30309510d56373846a809f24e40274275927209d20cbc1971ea10d3e38284e2867b0e3c5cf416f8aae0bd41504019803a00640b7401f8046007c0b743318f42212436e4087810e052a03dcb91172a127c03d814886531b0c344430b942e18920d3c1a717290c1635481f90f8509163d1824515ee112a0becb4102f90bce0b582e2859715940a741279576049a0fbc1f7173d09e61808278859307041d141979ea60ed40cb42b7810201cc5678456855707cc0a786150d710aa62de865706a90a7e3d08b1508050a6e022832283532b340d44295892a1762142c8490d521b72141c837189a20ca0d5c1ab155909e61f586c884d72aec0208b9484bf2e7c5b189490a6e31bc2c1425b8f422c5420242598f421c0442384d0813701f404d4121824204c448b424d8b623d8211bcac3173907e61ad8b15089107ae56d86aa83d31ec411b41d98f4216b20eacb151292169a0e4c86910ee0ea20d5cc71155506764f788e5118a24520cdc9fb13e60f6a016cb951722010401681d8831b0fac2b4417f8f3e05fa0bdc9f90c2a26720bcc3f50ad905be0f483d3172905664628702824b23144fc8914823f27ec20484fc81ff120c24a848a800f0c0400340f387f61bd205cc7951732154429886a4806302e4018400984821742003c00700121baa042c519024d001e5cf8b9d0e0202140798007173a0214321805b01fe08bc2d284f312b21332079c159144e10dc21c8125000e2e74423860303560fcc079824d0392047a079cabb01e505660038847173a180c0d58b9f0aae1c0455d84cd114e1c242be86a881e7190c5ce8b270e020c140f888a701e616943544133914e133a042cb9f172203fc1f984a7000e2e741f78b270e02211c55d84cd081a1464453845d0ade0d4c09981c901c2185430085d50d521f0432b808501c621d435d413381f610ea08fc4a7173a1c0455d8519026503fe5cf855700120e0449983ef0a0e030c1324007973a001c004829a81f72e7455d8a0f03e102b6162845e800f155c0034077965e158a003cb9d000e))))) (q (q (q (ReplayFast.packedGroup 6 0x2aec3808057164e1f342e1865303be1f643fe818f062a22cc08e806c84e31c6431e8b9c80a30bd424a8aa300a210b4201426f90de09c207cc0bd032608346e080030256353469c82e110ea190c4278b9f106e2d942ea401981f2006433e83c484cf38945cc800b07420e9429e8e1a84bb002c70e83a0846306bc1ec422390e2128a10ece231732002c1d283cc84330a4c36e41e990ea099a0f3c3010d9902460488b910c85076617584b481232d845ce81d90aae02445668a11156623140ec855701862a5c1198b9b0cb617d437640918186024434681e71735076659b8a2116c22b342568471173a07a405881d883d31c540f48a370a9d07665ce81d8841707940a541ed81b212fa0f5c043037d074e5b086ea82f30d8c351817907bd072e0e084a6838f010c020840c834f2e74593839e831316f443a84fe82872c9c0f68189092a050c0d380af152a057c14841a789aa0704367409d813a24520cbc53f09de053a0c2ca0f06e905de53b817682d72cdc12d41699f6e3f040e986e70431050e17a8557091505063d186448277026c189412196862cdc15c408f811e08c2089c2f90541018630a806081b72e7c29986e703ea0a5a065cb990a660c5a02cc3ef05d61b3202ac041092a0fbc17a83c88097374c1e980f4806b07040df402f85e6065a011c8c515b619ca010c8c50b9d007621a846680370f0c1e785eb1ded00560178d4d0006138c0e3847f1b821e8c01a802f1a9a000c27181c708fe37045ca801d1a720fb410e8dd300360e3c00d802f1a9a000c27180590226005429c802f1a9a000c271811301960df4010801b173a012c0e0802f1a9a000c27181c708fe37045ca801d1a72082c6b180db00461a046b286d307da08746e983fb10ea0152065cdc1172a071c010847f003a34e410583ed043a374c00d802302421a046b28d630da60fec43a87a3027615d428380cb173a012c0e08054806b2e6401a852d0da2191424084f282771e8c1d94121805e353400184e306fa044a02ac61f173a1e8c50784bf1682069c41e87bb0cd9012e13b82d1141e1572011c01b005e35340018dc109c6071c5ca847f003a34e41f6821d1ba6194c32b838f022600042a58b9c8037006c011855904462e72011c02f1a9a000c27181c715aa170c6e08b9508fe007469c820b1aca21d43d180230186196c34d869d0096178c28d86e91735012e0258d651ac61b4c15785090e1a0ad2011c02f0a01007643a84a2803700bc6a6800309c6071c6e0813b0aae006c0178d4d0006138c0e3887508fe3704090802f1a9a000c271801d172a006c0e3887508fe00846e081850c3e21d43d18d651ac61b4c02a8023000a1204284870d16821fda02ac477029a0e6c0f5816b1aca358c0a086d30286015443a80590f4612dc1c781cb022609045ce8001077a015c4fd840703be068c18887670ec605f4167816883d7170c56a89f90d32012a0c2c401094634e2090cb99006a14b436880f9090204842008d390c86167a09dcdd3043a0fb469c87a30c8900763d183b2803700bc6a6800309c6071c23f8dc10036007409d84011a72190c43a88490f4620f20becb410ce20c82090cb99078a00d2017c121172200bc2ea87a30765040646281ea805f1e8c1d981211722061469c812b09c6383470b8339038e01645ca87a305e20fbc01788c513f213d41c081ef02fa374c080402f918a00ba0c2c7a303ea13b2090c64310921e8c43a883c820337045ca84e3043a00d415e82da81cf04ac10e40c99092180c59383da80b3003c00b811280ab0c1c1848112809b0424319404b9172048448a82d507020dc2017cb91017621d437682f906e20fbc2ac83dd02020caa010c7a307660084008800d09f213c401787a30c8a13645c8404996820c8201acb991c4a07d47068e4f0ac1009620c8324804300845ca8035009604ac69c88490c8613e42788025009201345b2861c8097138c089843700922e7434b849d07ca2e44025404d825634dc00186c11a9900d601a8b9100971e8c322404783ea19d45cc4035804a2e74219800105f2008427284f909e200bc5138dc1172a1e8c26282a30766191432a8291048634e42718a9316a62d6c05d81c71a9a082c6b28d6307f60abc0db80c911561342010c02f09e213e4023802105f2239401a83ef049100d63d184e0804b1e8c0264021808e1e8c0268025008e13e4278802f0f46012c006804709f213c401784d9006a0082025cb911a6e04ac27181c708fe012c3278b650d210136089865509c5012e1f483ac806b10b451384248043011c02a8d4d0006138c089800d038e11fc6e08025038213e4278802f172a393c192802108fe13e42788a27006a012c026869f060601641de8349096e097201acd4d0006138c23f80e703ea383470b8dc10f4609bc5ca818508fe00d427c84f1144e1e8c34f861f16820c0c309866d077a030c3fd89f303460b2c3b3820884df38947168e430da204ec20086451a71039e3d184ec8043374c10e82db07da37946f38d3901ce190c43a802107261a7c27e830313e60ef2073c05f04de054427c84f1144e0c0c1de8b9d0f4622f415180e70d8d09be45d835113ea1362089c1130539015602a8719144e1cba02acb991c9e0c940fa8e0d008e1294712802f1b822e543d1865509c6385c7168419043a374c1f48185172a) (ReplayFast.packedGroup 6 0x1f340718576807b0bd41f78059173600f40c384a7008212541d881c105760a5424585c3060e283c0ce8adf118a27e41b984230bda146c48b8249017e03041c681fd02a900f618385c3172a1c0402c8b9b08460dcc17a8abb108e0fbc26a81c10112014c25b8075007a071c28c8229037e15bc019825909220d34224850f0966018c3ce879f017205140f18479141e0c240b0814d02ce2b3c0eb8397066a14aa031cb9b07de0dcc02c8423172a2aec38084d5038202240704053973601642118b9515761c0426a884700a604640c680591736108c5ca8abb0e0213541b983ef038202240704053959a0492007c307012e003c0e58431164e016425383ef05ea010424a80630646170c462813b141e2b344fc891701fa245449880530d2617b449989bf0851014e0a188e503dd003e1838053012e2e5400385c3118a063c1208acd02be003c3cf89f9062a2452007c05906fa014c2258241001e057c5ca8abb012e001c56688c50b860fbc3808847164e27e448a80af141e2a9c08581c7044a08ac29480e4831f2e540fd82ca831b1aa4045840c812f2e6c2e18097017609c40ce816e812f2e7c0b5895304f60b2a02cc0590aae0c1a031c2cf07ee10e4031405997321ba45cc8b9b00b2025c0d789f30692170a04bc30107d6079c0c6825e80b32e6c02c8b99063a170c4fc80970692127c061833c812f2e645cd8059063a0dcc2e1819d059501665cc809700b2063a04bc6e9173501665b2855b00b2156c5cc821f16ca23143ca80970b8602ec17a8053048627e40af8683159a0c5448a421f860e2d942ad8b9b07d6079c05d851b0b8627e412b41af860e0fac438830106e6146c1ef80c30b8606ba0c7cb9916ca156c17a834f0186194c32b821f0a36063a1a7c49f0b85063e1bb8b9f1676123c0c741ad810206b2164c1c104a1052616484128277014c09d8149028707f40a143498cb6068a1a1c213099d04de09b83870c2a15da0a3c86b0426051c53941a98dce155c0d4433d87ce0dcc0de819b067901ae324806a850b02bc14288e9077508e63738b650a55038650780e082171464085414981360fe411c84b1029109be5ce8b27087e12fc23d415791560d8a0aac1490626055c0aa41f796ca07da0d9c1b304dd0826567820880d3019c03484aa8677283c1d7433986860a9a181c30304ca0a8c329831482cb10d40b2432b95aa0eea181c3030992288c1484135826a0ac2133c1c105c9007e7168267003e0d7a110cb9107de0aec11040838102020c227416b973e28440b543259dae081a183cb9f0f420c1a18ecb9f167206a215ccb950e022c9c28c87a303ea042a0bfc6110be605fa0f7c3ef057207ba0bbcac5156a05da00fc01f09010c5e1bd845486231e5417b40e1972a211c38080e1061104ce1a1813286170ae41244309973a2e5455d8701025e1aca13ecddb04f90c1e5b0845683db38940f68b98856b098c18e836c8287050c0aa4127973a283c093413b80a604ea13dc7a116c607520c0c2b50825051e0a381808343068413d42c989a20d6c1644287857e17d2139c0c31069076620481d882d33d140b442618192180c424844d03220a1c21d40f38c8603ca101c23503ea165200cc59b0032080a103cedf040d03ce079842e81331c1c04c82ef074507b61af826081df294413940dd81ba162a04ac1ed01dd024e04a809284ef02bc1404207840e09da181cacd0bcd00ae438802a8127024c11d41a9973e28440d442f3942a181a178c8750b450b8615186ac84e30dcc1f3866084c338b4101c27104c2166a0fbc65b04c90226044855e812302440fb419d959a06720d8c20303610b6e5658b3d07f9003e00784a502a90b5617a83ef0aae0922167c007071e2e52036c5c300da168a165c2f50d810b0e05f85708097374c025427789ae09dc2f58ef282571c045ce40e782560f44311866701cd0af660983d884e338342cd8271079a389419d42b985d60be434f42b586b62c541ac40ef96860abc077899283db07b4157cb430a6629ca14fc6e70aae10f214eca7d097e08f430082928217042c07081bb829e12fc0dd427d87a215cc00141c584fa0712137c33b0ae609ba14bc6150c6d0a4e5cd8b27084d032e0fe80ca845308a45ca428d852620d20b4cf5b02d10a1e36a850882d3175c16181688053196c014400380060f4431186670c7d012e02b8ddb0c46012c6e0863e807f015c01f42779e1e189a103c2071df1006e302801a84e3391419241a5834a387205ec0bd1c3909be20083c684cf100470c412b82560e52106c12b0419000e001839484bb0bac22a83dc84b71b6c22e421d83be0fd20dacacd091106a614f8b9e831f096c5cf411d80ce0a32028c051173d043649c842081f32d6c26640db80ce06a2046c935021901b618684a080173b5c005405196c20c2a005c00b1b82064c05e806d00a2393c0da406d84ce393c0da4051801637040c980bd04ba138c0958d3910fa128a005c00b017a06940c9820d1ba636fc001812b1a9a34e407c8643109e21d44fc8109107a1e7c3ce836f062a22fc2a6400b8016014470d83a11c9e06d202bc0030419014672781b504ba08741338051025634e443884a280a31e54423820d069e012c6df886f09ee139c1378ad504e21b9c0618b9f00a22b541f78e0d050e01044378795108e036c5cd8b9d011a)) (q (ReplayFast.packedGroup 6 0xbe4507830700a60af412e407b800e00ac016804304ea2b3447483d4808700b4593800f005e0e3c01583070ad62d9454983ef04ea00d617c8315006a057c394403585f2238c474833704ce0942016c035005a030c132402d80862aec24e826b17360fac01582f9006a00b410c879d0f3e0c52021c035000e283c01fcacf156100d65cd830706e615ac007802f00560fac3238b6505f20ef44fd80c30d9a2a4c5ad8b53141e0cdc17281c107321342017c02f00f6030c132402f80f602ec4fc802b018623a44628acd141e2d4c54985c3122e018c017808904ed00be003800b1dae0c1c00783bf1c9e34e410681e100f602ec6a68acd13f223142b585c3122e00ac17c8a0f1526030c5a9806309a204a41f781c105ca0d841cd803f07a202f401a8593039a006c1b58931005e09b4497892b055e38945b0901901f23edc47188e90d5223947b38eeb1fde2e6c794862d06e60a9416288b11c1a084470b81c31c5a166c76f83251de611841ce8043108e1c043a8883d02220d0a021cdc100863cc47a5824d041e3cf40b440898df20d9203dc007060600ac17c830707de27e400788e911c623145668a0f0ad62a4c2e1868d06ce245c5cd893b164e09d414b825104de070449882e48057001c0158b65159a0eea015c00700562b341dd402b9ece003c04b838f000e0224119901907962c9c03e8307077e393c69c820d141e0b9c7f7856b16a62d6c2e180a51e4e3b5c1f7800b00820bac2ea8f3d0172030c7db80cd1c4a2b34557837b030a0c7c1918dc10382118c07380bd0b26073400d82c500560bac02083ef071e060c120808505f900ae067837d0482129403d816d1c1a385c716859b040e3d241698fcd0a6605940b8821b02ba058401581b709fd033e175804107de02141de40cd81862d0418881a3108227ac1d482b1175604fc1d340b98ad6025c175800f00820fbc04283d8814b0c1c2b5800f012e0fac02082eb010a14aa04bcacd0b860492044c007141e12b434f82eb001e01041838b9b07d608e4042cacd062d01a61f782c7060e02142ac8c1307ba01a44fd828111861b8a042c8710b8611bc11888c303bd020e462831513f21a0a03fcacd077501f65078ab5158a2aba03ac60310922c9c18386a9029620f437c805b10f2080a02ccb61066100ae43c802a80a70e1419b849d0645010e1db817b01060e6c0d9403d858a118201ac0bb0186127c2e1400f800e2e5455d8a0f001e2d9424c84d3139e23b4388400f806a001c507800f172a196455d87010b8600f45938a0f172a2aec11488470e0214641838b5316b617540f8808506ca08f430a813914f215140668577022e029201ec1ab087a022c1b281a714aa18bc1404035800e2e5418380350ab20cea01ac007060e2e6c1b983eb141e003c5ca8abb108e1c0428c86590a0e00d4007830717360dcc1f5850701762e5406180f9141e19640218abb0e022d4c175852b13f60cdc19381c10732105201ac1ab05d610f4139808b077a1aa44fd88c30236046438b80ef0829003e0038b950cb22aec3808847001e289c1d7856b16a62d9456685c3030a022c47186a900b22c9c01a80bb13f2014c0424035800e2e5432c8acd030a022c471800f144e0ebc2b58b5316ca0c1c2e18059006a2e6455d8701164e1aa4423810b03ea14641b889f9127600f40f28417047a06ec15a829900a501664718b950cb2022c35482f907de23145668a27157608a43808847060e2e6c1b9868d054227e406184df122e20f4031813d028e13440a4892b0382033a007cb95000e2aec42387010a321964183833b036a283c566856b16a606142e1808b11c61aa400782f9118a2b345078abb0e02211c18383730d1a0a844fc80c30622245c5cc806303f2104a007cb9b164e00d45cc82b9007a079420b81bb0e3618043e6823501b2003c2d589f902b100f65ca8acd030a19640458276806b2c9c5078b951576211c380851908d206b42fd83db0375003e4fc8052800f001c2ab8306800f01f401e800f000e2e541678301094e0c1c0fb8692801f0c1c03e8b27007a289c21b84390b86003c0e585ed006a170c0ce403585ea23144fc83ef008212541858323159a24ec48b82970111003e01e88c5086e10e44fc807d164e289c5ca884707de025c5ca8701108e00f446285c3001e27e403e8275164e289c499865b0172003c03e8275007a12e432d893305ea0fbc38088470b8610dc21c82bf13f22c9c5138059092e2afc560807f0cb623143ce86a908361b6c2218075032a00d42e4407f80a603841bf81ff00fe107c3108577022a1ac2070c8c5144e0c4c0a88037159a052c19189170a4e022205cc3650a32021403a80530f3a106a04bc30b12760a5c1844089926216ea01ac043006901f6183808917360fac01e800f00b2170c21b843906e60a1c15f819b00fa0e3c18984a502a618841ab407d801e00f421b8439057e2e6c1f583730336170c0448b950e02211c513805909760c4c252807d02a618842bb8abb029229ec53e81f30cbe03b4021840c8113170c1838b9b06e600f421c8437033a0b5203ac8c513f2294407584be80c727e453e8137042500f601e8b2707ee018c0e585c301b62b3413b81250df22a5c26a4063807a0fdc031879d01b609da031c03d07ee23142e18b95108e27e45668915154e1b72029c6010c2a) (ReplayFast.packedGroup 6 0xeaa002cb9d17222124232879f00120f9c5cc804705d6190c1328b5306e61b9c3188875023e03e443a8b910c8627ec16e8a0f02822b3c46280ef06820404078828905e20abc1bd807700fa1c6c532835d000a04c4127856304d20e9a023c0471722190a023c8c50012003c01f82a105f21bb201fcacf0dce025447483bb1739003e5c8864301f900265c88009001e19344248674801f00245ce8b911736013c163831501f50026004800f0dce01940338b9d141e0eaa017cb910b42058a016c06500ce2b34462831500a5003e5cd800917221934032806700fe0bac5ce8097001e24ec631802f07e20f7c4fd8acd118a0c54016400f80122e445ce80970c9a0194033807f05d6003c1f88acd118a0c544fc802c805f2e6c5ce8b27141e03e45c8860310920f8c02e84e9065203cc0f986c504de12fc08786870b2100b62df837b0535003e5ce8a0f01f22e445cd860310920f8c02e84e906520c3c362826f13461642004cb9d054600245cd8b9d00fe00b420482eb045e1b9c5078b9b172212b401f8ab51572003c06180b30161003e3738b9b0c0621240ad828b114e07241494009973a01fc0168b9b054608bc5678a0f08120bac5cc8b910c06212446280af001e02e4354814b014e056c023883d021a18845a9807100ba02f443c886907e202cc15886f5018e0df400484a5005e176a016cb910c862e645cd860310922e7459380930f3a0bcc02d86f9107a1c6c0fa823510f2094c12a8621005900f67db803d01c5024e5cd8b9d164e09d416f8b910c8603e43018849045e052c31c80c9114e278c2f6829303e608f411d80930142028c19f817701bd010e02184d081732e4405782a30b3102565c888490dce1b9417d879d0f3e022651183aa808f2e6c5c88849141e2c9c05782a30c721aa40a5883d021a21e40a780b9008e022203fc8c5159a2e645cd8b910c06212432180db04ea27e403f8b9d05be23145668b91109202bc0a586a900b620f40fa8879012903f60f4823e81f70b1c06cc08d029502565c8860310922c9c37c8253012a1f3203fc093122e028c03f40c99722190c5cd860310922c9c064820b01b103ce5cd8b2702ad03c64fc806c81732e6c5938603109208bc05c814b0c721884086814f0b8e08b2077c1e9062902c65c88b9b0c060a8c2cc80b10191008e4f7802280273f3400940d787ce035a076cb911732020c03b40eb973a0abc0c040e3873a038a06bc2eb0c1901ee5678a0f00f501de50784c502020e1c5678b9101ae07cc223892500ed020e35f808281cf2e74593812681cb2e74507826e81c7147c107801281c30a9c5ce40d9972204b439a40cf871230940dc404d809a2e445ce80fb141e2c9c55d8701025e049c1b281f30c2a183c1a5845114ee0ab44f089e31012033a009cb9d1f6e0b9c00940d7918a170c4fc85a30d7221e443f886d0562176a069cacf0b8602bc1b440cf93fa2eaa026cb9110ae067a009c46d00990036006801280af012c02b827c819b0d7c1e0408781e62e42042c795010d005e0428b9e8023004400b82268197102429540c997362c9c18c40bd933e27a44f08174817308bc053c599093502963218b9081330ffc2134097972a215c304406980d22e7a044cb27020d021e5a0871910de0c82042c1dd065d020e30a82ac80ff029c11d407b95762ac203aca7b055501ae17a81bc80d32d841a34063834a164a026c6df1fde0132003c0071739014e2df829a809b014c7f38201042a0132029d019042d013680c82b280870a745cd401380260b0a01ac1c5173d00be0658b98805b27e40ac402b94ca299c16c401d90921e74232400f93ee2d6c43b82da800f010c003802f0056003c5668284801f00b4183800f003a00bc13a838f07de2c9c2b58a93006900b6007801d05d601041f785c3159a23144fc837b0d1e248200ec02f005602bc00e802d11d21aa4170402d800e2b341dd801d805e001c05788c5159a00740158849141e2d4c2e1804d152623a401680bb01860c4413a89f9091a01d448b806301e100b60348007009a2a4c17c83070ad6170c5a988c5159a0fbc0178a0f06e600b4150864b0186014c48b4069800e0134549856b0b862d6c5a988c5159a0fbc0178b270056283c1b389f91276245c31c8069000e0c1c1f7836706fa00bc05788e90d52007401586031092283c0078109053207bc252815f02da020c235806b0c42092c11684eb0706132c0c840698c86014e13a848d00c60222026c5c3159a049200ec007001e00ac017884917321e5417b801d05d601a200ecb990192013c16387951092283c1838acd118a02bc18a8aaf0b32052c03f8ab9023a1b940438b5b04c202642e1801d122a27ec026402f8056130c017802b1092238c47486a908c900be017800f00560c1c5cd8b650ad60dcc1f5850701ae0bac04282388087001c50784ae805f00bc015804311c623a435482e08087001c50784ad005f2314566830717360dcc1f5802b141e003c5a985c3005a02ec06180d3024a27e417c8a93122e018c0a484d10dfe070409482e512620aaa016c3070ad6170c5b2833c8057003c015802f071e00b4593804307de010407c827500f62ae455a831f0382014c4e788ed11de18ac14186a902be21ac10c83a904420b5a029c04300a6030c13240538056001c03d849d001e00bc021804107de))) (q (q (ReplayFast.packedGroup 6 0x1e02080111736001c00182eb07de003c5ce800704ea21d432b80d2801f27e400a400d85d60f6419a833303160c4c229400b800e374c6df8193172a0f4c07a81a5159e000c000800b1dae393c00686e716ca2d847b385d507020dcc6a68f3d17363c9c43a80cf04ea007c31f83cb047a03340e6801b015a003c00c82070a3e083c1028013000e2e6c5ca8acf019e21d400f823d16b62d4c54a8aa3154e2e5405b8b9d01ce1c04046802d045218541b281df03121ddc09a826280272e545678b9d00261964507818515761c04015808b034e1aa4291400f90ea1e5438c80d5009100365ca80b7159e00045ce86590206022c1b98b9b04ea0034148400380062e7c000895300a22e72001c00700062e6c0f482750a05000e1b980018002001c5cc879510de2b6c5ce8a0f051d0006003800303ee0fbc00782eb0d920004373850707be030c4fd8017001e000c0fb83ef05d61b2400086e707be141c06189fb000e21d421584e7173a039c5938a0f0c2a038415486a8802f2e54020801584ea2d6c5a98875159e2e7459382a3141e0054549843f002e0624154808f0e5a018200bcb9d029608bc08c88c309a20a5c16e4015854621d41bd802d0646062415484a906a61cb430a843a80030004008c00710ea0a0c329865705be03bc256400f801e0be434f400f800e00040f4800f0dce170c43a8acf03ee0fbc00186f507ae0f7c06189fb0b46015c186872d15260392007c87505060a443298088801b2e74593833880132e545ce8b270cb22aec0998228800307dc0018009001e001c567800303ee002417a83ef0aae0f7c1eb82cb13f602fc060831310ea09943508b5316b62a8c54a8aa7015209d40068b95008212541f2832303820cb407f8001173a094423e84d0801f2e7c3d08588801b21d456780b70856139c2088247048a15042e6822f008e065a004c2f507de030c1eb86e70aae2e7c49b85a88007002c76b80071ba6393c5cd8f2907f2008400780111ece0bac3708d4d0096002400b8041173a00cc5078023173e00a437385070c6200340618f3d13f63f340018b9d141e0a8c43a82ff09ce1e7c23540039b8218fc01880071ba635346e0863f141e1314567804b1c9e005400187951c4a00940f6850500be383434282b68007001c6e98d4d0c7e012c43a8e4f0c8a011469c8002806300c46e980cd00c6017c5a082088063073400d8acf10ea081c01e8f511ea626b403640039c4a000a014cb9d05462b3c13283bb0ca60c52011c2a3159e1e845b08b150b12165c1dd811b0121005e5ce8007001e004401082eb0dc221d45ca842b007e2b3c76b800b1c9e374c6a68009009636fc31f83d3019a073400d81d31ece2e6c794807b0dce003479e8fcd00720b8c00c804e801b2e7c17482eb07f2141c0068493018207f400b4011973a003c5b2845a801f00845cd800705da07dc13c800f00422e6c0fb87a1173a0a8c50880110dce155c166803480230fe43d0850701861622007cb9f01d2155c5ce852b017e030406189fb062601740fc800f0082004407f832d0529003e5cd8b9f0892145c43a8b95108e04ac551800f098e02d43e0402180422d945b08b9f0dce2e6c01182f90d3d008e00381bd0d82030c07e402180422e74151832b141e0eac471879f0b2d00865cd8065173e01745cd8065173a0a8c011879f00422e5425381c10051008e5cf83f900460bd41518adb108e121c0958835118a272c32e85d3083611643ac84a70452110411b81ea80472e5402084a700aa125415d8b95000e0a8c029802306f202ec04d84590906174c356828d024500a601184c104b5008600382a30f3e1b6c62682c10f462e7c2ab82f515b60fe4014812b0176026c1f088c513f6150c48a8379013a1aa42e2802108b20c4c2ee803708e600c2032cb9b00ca01743d08b9d14222c540e740658f4207545ce405d81d218ea02dc1c10525015e43a80a8804313ec090802101ba284c26080ab060900a6014865b11ce23844e684da80a7196c20540398f2a21bc01c80458e32011200fc7790b6900667128b991ba62e546df801f0c7e0062001c025000614bc18d40478c2a0aa2022c19902f900fe56780ce803f012c6e98b951b7e0f4c31f831a80073534001801e807329f4068402797362e440f98405047a0262007cacf025e0412004c057034900165ce8b91000a283c5b283b5095900160028307173900165c8822300122e445ce80050dce283c3248acd15520a8c18a4009807e00165ce8009001e032c1b98631080e0bac0e883e70a0e02940138004805b02341404027941e27ec5c88849159a0cdc1a28045141e09940168a0f008e2e645c881730a6619143d1879d0f3e091c207846b088a143c28981db093a107419184b30072009c0ee402d80a6019c032802d093a11aa029cb53159a0b9415d80f91732014c5c888e30d521912029c37b064600e425280ec808b2e543808abb030a196428c890b008a0c9c0e0871700ea1342027c2070079011e5c88b610661003e06d8b911092119425e869e800b00240028b95001e2e745678a0f053e044c1ba400f800a2e545678b9900120dcc5c8800f0c86099443a814104fe10ac0678b530c6227ec08f814f173a22f443a80f9172a2b3c50782dd0e022aec0754005973a2e440048047000a032c37381d910920d543cf879d141e) (ReplayFast.packedGroup 4 0x2a8c42486f502f20e2c0e082ef0076114c16882af0d4a0682006cb9b1722003432287b50695002e5b280090dce002c001400d972221242fe801d17360204037807917221afc0138189045d002e0028b910c8605bc29589fb010500265c88849000e0024005807300e200145538a95173612541768b9d164e02343218275005e0b24357400b800a2a5400480e5173500260028aa715462a5400384950dce000c5c88b5316b6190c5b2816f0a560f9c4fd8b9d0c8a21d415182dd0f3e0b042cf84d1098a07040a788a507e60872003c6e7000a2e445ca8aa7000e0024003800517221b9c0018b6502de01ac29580c313f6020a004cb9b16ca02dc00586490c9a00242cc400b801a2e6c5ca80031722215c2fe80b7001605fc5ce8b91012e0362006cb9517362e44321804c800f001454a8b91172a215c006800515462a545c88b9510ae1b9c095840d0a32001a006cb9b01ee0392005c00505da2e441c0822f0b4a021a003c00500060dcc0958b9d097e104c26881c101ae11d40fc83be80072e7c5c88058800300040018b9f0f42254c03440038016000c00081f70baa0dcc003800103ee0dcc5cd80030baa09d41be837f0702304c17583ef0016010424a84a70646070400680c3057e09940af8a9515462a9c2d78281043a062404f80431739)) (q (ReplayFast.packedGroup 2 0x2e44001864304c9000e5c88643173a2d9400282ed000e1254004800b001a10245cd89a5172217f43738003164e06c406280c70626003c1c0837d01fe016c367400f800a0bb400384950012002c0068b65172217f45cd89a5000610243738b2703620314063831300de020403c808517322d6c5a98b61153a) (q (ReplayFast.packedGroup 1 0xc0618007000a05ac0d486408013000c0618007000a155c03540038b86000c566812517222124001800501b62a9c471870a800f000c0ce85c28007) (ReplayFast.packedGroup 0 0x8003000a2e6c05c8b9c800b2e740048b9f166e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000809000082084008000000000000010084020000400000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000809000082084008000000000000010084020000400000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000809000082084008000000000000010084020000400000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [58, 77, 86, 91, 100, 159, 170, 175, 181, 187, 204, 207, 215, 231, 235] 0x88000809000082084008000000000000010084020000400000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
