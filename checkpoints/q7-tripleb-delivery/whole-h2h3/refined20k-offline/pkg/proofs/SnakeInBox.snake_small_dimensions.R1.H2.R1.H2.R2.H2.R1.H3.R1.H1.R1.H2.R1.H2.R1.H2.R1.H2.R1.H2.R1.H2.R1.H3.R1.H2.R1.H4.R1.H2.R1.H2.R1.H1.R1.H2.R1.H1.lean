import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c631461883)) (.fork (leaf 0xfa1742d855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644b889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x19e334658c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3985b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc70881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x16228448889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b806)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e324638c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3ac728e3)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21c434867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2744681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x18622c41803) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e440879)) (.fork (leaf 0x1762d459893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5d03a)) (.fork (leaf 0x15229c52889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc05792f0)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0xba1542681d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e2744d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d42a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6785f)) (.fork (leaf 0x15a2744680d) (leaf 0x115623444))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12581a))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2022043f841) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbc5712e0)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1021842f821) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822844e821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x11518f) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb355f2bc)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da3446684d)) (.fork (leaf 0x104169) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19226444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31833) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x105145) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc3d802fe)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ba1742d84d) (leaf 0x120890))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22644a889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c6584f)) (.fork (leaf 0xf61ac3182b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x112a23)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429813) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e3346584b)) (.fork (leaf 0xee1a433863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744a81d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f43a86d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba15426845)) (.fork (leaf 0x1e22c457891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c470881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb956b236)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae33c63847)) (.fork (leaf 0x10615f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23bc678af)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x106a0b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10616d) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb155b2b4)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11e88c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ca354648c5)) (.fork (leaf 0xc217c2d84f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xea1541a815)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21b43582d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844f899) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1de3ac678cb)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d636c678cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f636c4d85b)) (.fork (leaf 0x20220438861) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c456891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c434831) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d452825) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11d80a)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023c4778d1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc35867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1c629451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61b435863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623c45883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d452835) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c45688d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11f88e)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422644a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744a88d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0x102a03) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1722d41c835)) (.fork (leaf 0x1822c457891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233464851)) (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e470881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb8569236)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x122894))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc33837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de37c6784f)) (.fork (leaf 0x10216d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822844f821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1f63cc758e3)) (leaf 0x1f62fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21a433829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459833) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc157b2f4)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x121812))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x108175) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844f89d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44680d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1a233c668cb)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b633c658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744a88d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x10c611266))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c456891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c436831) (leaf 0x12c828))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1a62cc49883) (leaf 0x125643484))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x123896))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc568a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14e29451883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d2394718c5)) (.fork (leaf 0x14224447889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4561234)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2cc4a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4d82302)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d6334658c3)) (.fork (leaf 0xee1a433847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c457831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10616f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xba56d236)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a232463889)) (.fork (leaf 0x10c15f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc35867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb255d2b8)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3446688d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19224444809) (leaf 0x110619268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61ec39833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x102145) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744a815) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca33462845)) (.fork (leaf 0xfe17c2d84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1dc39867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4c821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x202384688a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1b235c6a8d3)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c456831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5702e)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbf57723a)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x132834))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc56831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c629c51883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb6565234)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d452835) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x12222408809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc6d8623e)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644b889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439855) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2944a835) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2744d81d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc54831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023fc60881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb7d68236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1be17c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de37c6788f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13783e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc728e3)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x6a054)) (.fork (leaf 0x1622a453889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c63897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x128820))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844f89d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x13683c))) (.fork (.fork (leaf 0x101153) (leaf 0x1be35c678c7)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d63346588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043e841) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b454831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436869) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16626c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbcd722e2)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc35867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1c22844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x12223c46889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11a804)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a23344684d)) (.fork (leaf 0xde1b43584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2cc52835) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61cc29833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x107145) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc4581300)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1cc2a835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc5d8b3)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1a433827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc48831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233448851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19231c62889)) (.fork (leaf 0x10aa13) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43b859) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10a16d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1422744c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15224444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2d81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5382f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846e8a1)) (.fork (leaf 0x15e27c4888f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63ac6d8cb)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744a81d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x20220438841) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5602c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2644a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11d88a)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2744d895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x107607262))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16629c51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x14224446889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e26c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d452895) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x18620c21803)) (.fork (leaf 0x17a2b45288d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc658523e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c634c61883)) (.fork (leaf 0xba16c2681d) (leaf 0x120810))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722644a889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2344580d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e3346588b)) (.fork (leaf 0xde1a433863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17a2844e895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235464859)) (.fork (leaf 0x104a07) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1822c457831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae31c61847)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x104131) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b627c4d893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c4784f)) (.fork (leaf 0x10316d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c22844f821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18628c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61dc39863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11e80c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1742681d) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc39867) (leaf 0x130830))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0x13e2444788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1da3ac668cb)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1d633c658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043c841) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c434851) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x4e01c)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbdd742e6)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16629451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d2394718a5)) (.fork (leaf 0x16224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61b435863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e2844f81f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12620c09803)) (.fork (leaf 0x1622b45288d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11f80e)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742a81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d42a835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2c45788f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da394668c5)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e638c698b3)) (.fork (leaf 0x1422744681d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0x108a0f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbbd702de)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b232463889)) (.fork (leaf 0x1021842f859) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x14227448821) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x11218f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb2d5e2ba)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ba3446684d)) (.fork (leaf 0x102169) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d4598a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12e82c))) (.fork (.fork (leaf 0x103145) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2744a815) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f2fc)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca35462845)) (.fork (leaf 0xbe16c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844f891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2744681d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c440871)) (.fork (leaf 0x1762d4598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x5a034)) (.fork (leaf 0x1111a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239454869)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbfd782ee)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f63d479873)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x720dc1a833)) (.fork (leaf 0x1822c4578a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a224446889) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2444688b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2d44a835) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x101147) (leaf 0x1322240c809)) (.fork (leaf 0x17a2b45282d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644b889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfb419cc38b071a086a187c30f12060cde49882388143028404e8786863b148418bc0b704e50c560a28147044d0c4e3c38b450f210c4646788d304490c3e57188ff0392240a186c38306fe086a185c32105650c261b08367044d0c1e7bb8f8685330a646e5430585323722181c2991b8d0c0614c8dc485fb0a646e1425b84b63382179c25b19bd0bb612d8cdc85d7096c66d42e984b63362132c26519a50b961328cd085c3099466742db84ca333216cc265199509be1378cb485af09bc65942d584de32c2169c26f195d0b461378cac859f002c65242cd852e3132165c29718950b2614b8c48858f0a5c62342c584d630aa145c28b18350afe1458c18851b0a34606429b851a302a130cbfd053609845f742bb85362faa15ccad305f90ad656782e881772b4c05d42b387fe0fb2157cadd0e622dc439742ab8e6a1b3c38342a18d3e1a84579429f82762b6214ccdbf000237020fbc1f715b90a4e56d870716ce1c1213fcc23184a02c62f685ef15be02c4571426f995208fc6554265998e33240cec19d15c9097665b8b2f1971096e66a824319ad09663118ae0824f32546498c671651045663e811518fd002e0058c8f18fa31fc12b800b052a0a5c6478127187a313462f800b052e09ac6478127192231d463b8c6718b6312c14f8c3a84af31445938c52824f31fc63e8c33163a30d2005c2a1024e0a5c627829518820a4c618828b1842096c12c825d04ca09bc12b800b1f0a3e0c5d8400b80162efa12bc257179909be1378bd684cb09945f2425d84ba2fd212cc2591809096e13f8c12824f0a5c14a826b05160a346318c6518a2314c6268c3d187e30cc61a8c2d18363034093826104b62fb45f78be917ba043c5ed412797fa2fdc5fc812705310a8614b829504d631e463d8c67053a317c6268c3f053f30ac6118b1718490a766338c511646314a14dc29b17b208ec5ed429b84b62f7214cc67915b10a5e621824118890a561358293185d09ae14a829704d6098412d8bff18022fe45f68bef17d22f740868bda852f0a34607429585163072149c293051a09fc60842938516307a146cc0700063022145cc15047a305a13fc25904d6300a12cc25d04b22fca12ec26504ba2f8a132c26f04ca2f52137c26f04fe3e0c7c08bae84ff002c5de426f84ae2f2a135c25904c22fc212cc25d04b22f8212ec26504ba2f4a132c26504d63e047bf8bac84d7002c5dd426584ae2f22130c25904b62f7a12cc25d04b22f4212ec25d04c23dfc7be8baa84c3002c5dc425d84ae2f1a12dc259179e096c12e8f7b1ef22e9a12ec00b1769096e12b8bc284b3096412d8f7d1ef62ea212dc00b176d09665e2825795a62f02005cacf176500260048b65001509560048b63001509460048b61001509360048b5f0015091e0048b5b0015001e0048b47001500160028b03000d090e0028b01000d09060028aff000d000e0028afd000d00060008afb000508fe0008af9000508f60008af7000508ee0008af5000508e656a8ad115dd089e5698acf15d908965688ad515d5086e5678ad315d1085e0058acd001108560058ac9001108460058ac50011083e0058ac1001107ce55d800a83cf2ae400541e5956e002a0f0ca9300150766547800a83af2a3400541d59516002a0e9ca390015074641e8006839f20ec00341cd9072001a0e5c837000d072641a8006838f20c400341c5905a001a0d9c82b000d06c64038002835f201400141ad9002000a0d5c7f9001506a63798006834f1bc400341a58dde001a0d1c6ed000d06863758006833f1ba4003418d8dce001a0c4c6e5000d061e3718006830b1b8400341838d7e000a0bfc6bd000505f635d800282e71ae400141718d6e000a0b7c6b5000505b6306800682d7182c00341698c12001a0b3c607000d0596302800682c7180c00341618c02001a0afc5ff000d05762fe800682b7175400141598b9e000a0a6c5cd000504d62e480028267171400341318b86001a094c5c1000d04962df8006824716f400341218b76001a08ec5b7000d046e2da8006822f16cc003410f8aee000a086c5750005042e00385730009042600385710009041e003856f00090416003856d000903fe003856b000903f60038569000903d60018565000103ce0018563000103c60018561000103ae001855f00010396001855d0001035600485590015034e2a6800881a3152400440cf89b20022066c4d30011032e218800881930c4c00240c786220012062c30d0009030e185800481830c1c00240bf860a0012057c301000902a616c8000814f0b54000409785a6000204ac2d10001024e167800081230b24004408f83620012046c1ad000902260d48004810f068c002408582e60002041c16f0001020606a800480ff0344002407d819e001203dc0cb000901e6064800480ef031c0024075818a0012039c0c3000901c604a800080df024c000405d8122000202bc08d00010156042800480a7020c00240378102001201ac07d000900ce03d8004806300d4000402f80660002016c031000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x20644e681c7039e22aa24bc845141a27f2230cf0908c23c2a099cadd0e561224099823882db27245c889ca82c72b640b1816d0d0512461be87950771123e47e8ae289171e1456f448995ba00dc0c3872a86fb1e5c3cd834a86ef0df41bb822688ff064c0b9447d9ace35a4213879f15bd11ee27d8ae688f31f9c34044779346269411244738e062b6a233ca8115be1434573444d95b21a140af844b8d2208e2221c2290456086a025c315044e012c088443b84560262218c85710b60892217c0dd15b101b62d5806d15b90f8e2228443043509c646288cb047107ee5718903172224120afcad90d0a057c34041ad91fe2b8a0b9c28304f5021e1398279010e056614282268283251c4a5823880a72b8c11c85dd066e241201eca0d109a27e201bc72715b900ae22c8b3308a500a635886b315e5009e2f08666804b1d643aa8af2803300a40128053007a2b6c0158019078a2b9c2a08adb15c21f3c30a87b7035a07ec572401995ce00ac01e823b02b200642a08ae70a7e2b6c50a8ae10f9e1fac1c987b70f7605c430d8225109a28bc4fd401995b200dc0128027053e00640a04159806e00940138add04e21002096c84b044901063978b6d0e5900fe3e787b48077250449d82388057009c015803b008200fc01e8adb004a00dc0968159027e2b9c0b9800307c62b82216c5e715c510ae426887c8853347469944279ace0a246b4441d96de1a2a1d7c92916f2248a09fc13f15b1056601e803f00760104001802b004e08ec0ac439f8f7a2b820accadb15ce28541d183af075a2b8420e8159026a0e7a20ec6670c360e7a20cc90715c508060a68171044907ee56e8201166607ea207c6cb0d81102e799824d1e69100656c82b702810f960a08ad8875f1f3c570437f84722054483412d86fe00f4013803b0082006456d803f000600ac50a812d15c104ee56c8b1b027504b61d78adb0f9e04b405d8ae307ca0f3e1f78b5507d50dfe1bf8ae0817302e42fd8ad8878f394c73443c19d92091c76543bd9ea20f3a1bfc027004a00ac01d8041006e00f456d801906fe0ebc1e38b1b15b109c601e80530052009420083bd15c22b6c5578a1515ba0f0442289fb146209c40fe43bd804e00ac01d803f003200f457380370082009400183bd15c20f8e56d8a15075e211443f88b70f9e02f4096823915c605941f186210cd11006573853f004a00ac00c8ae7007a2b6c01f803b006e01040138003142a0ef41d78ae715b62b843e7812d15c60f8c31088430cd221fc0b288b7017608e21fcc43509e90fa65ab84fc87c70e041f5412d95b61f3c1eb88150bce04b21decadb02e60dfc58d8ad8825b02ec11c4019807a2b6c0968995077a0f1400c425184a23d6a1e7c2511eb10ef60968995003200f40298029004a2b6c57087cf0c2a2abc3db83c1035b1fbc5704019825a17ec09781ad0031072627f8b4109e9035606a8686835b0f2c57040d596da1a2205ecadb0f9e02ee56d8703033e1c0200cc1ad025a04bc2fd803d007e014c020802900560094013801b001a02ec05e8019085213340e48ae707462b6c50a8995108a21fc06a8ae115b628543e786150fde0e4c3438703033e0f8a06acadd040207ec069835b14622ccc21380d509950726014802500a6072456e827103fa12dc57241c9805200940298add03f612dc57241ad825a06b409785fb132a0f2c57041ad807a04b40298029004a06b457083cf078106b6096803d15b600ec020802b004e2b9c0b9c3a3078e2b82096c03d007e01040158027000608ec56c80b915ce0ef409681c902e62b8456d8a2f035904b656c812d00a600a40128add040207ec5998ae482e70e8c5708adb142a1f3c1c98703033e28bc0b941c995ce14fc57383a315c2056656d8a150f9e0eb4381819f13220f5c0e48159073d0f9e285822d09f50f9631088430cd221fc1f1c165069505662ec815904720f864118926835b2854557884513f505ce42283d710fe27f41a58173035a176411243df8a1613ea1decae7007a2b6c01f8041007600ac013823b07be0ef4020803f004e00ac01d8ae7007a2b6c29f83a3142a08ec5708adb0f9e199c1d6861b073d0ef650a8845145e27f44fd83bd155e2b821decadb142a0e8c1eb81ad077a2b821efcad9025a014c014802515ba08040fd8b3315c907260b481c887bb28bc4fd43db8e6e1cec57943d790fa2e5443d42519eaa09447ab43d596b20fca1e6c3cd15b10f3e56d87cf0c2a1fbc57385410f6d0f2e56c85a707950f363408b7b0d050f2e56c87e70c2a1a021e3c7cf0c2a199a1e2cae10f9e1f9c30a8aaf0f6d0f0656e81fb04022ccc57243bf8a8227ea1decadb0f9e0e4c33381730c3608921d1c96b07450dfe57087cf06fd08061008adc877705ac0d08238877322e445d8af2875f26044b583ee875b1c0456d43a7904a22a21d1c97913022b8c1c083ec8393072411c43a191562e54454430f861e2b8a1cfc6cb044a2104408887c873b28541cbca2f072b21144fd439395b61f3c1b6439189f22b9a1bfc37f053e0fbc30a89810ccd0e1e407887c86ff25ac310866686db2b6c2c78a150e010dae11c834b104622c21b3cadd033612dc0fb43598336113a0fdc1fb15b90d363c9834b917a22dc11c43498b1a22f44404347886a0d0e29084f4866f24b419b434192ca2574579433d880e) (ReplayFast.packedGroup 6 0x13846e884d71bc113862708dee89bf137c6fe42999b420a62169cd9f05a50b1e6ce82c685fb366415f40078b5e0bf40038d9709da369a003c0071b6916be6c085ad9ad616ae6aa85a99a82166669885959a36138e68382e985a233ca16ccc9905350b4626e84e305d20b6465d8c9705a1138e6718ce489bb320426ccc5518d509fe5f4827e860f2f9c13f42cd860e0b3426c8f6c859b0b347ba4307860e137426c8f6a89bb0b347b9440b88163cc426e8f288817102c79c44d389a63cbc26e8f2689a7102c79b4305860a108c763430587823b52181c30308463b12181c3c11da50c0618084231d810c061e08ece85db0bb418084d71bd10c062708df685db137c70242eb85d60bb426b8de685db13846fa42eb89be380a170c2e105d6135c6f242eb89c237ca170c4df1c010b6e16d82e109ae378a170c4e11be10b6e26f8dfe85330a6416d84ed1b5d0b6e0038dbc85a70c1416984ed1b590b4e0038dba858f0c0c16384ed1b550b1e0038db8857f0c0415f84ed1b510afe0038db685770aec17680df197e0b8215dcce319d10a6e14d82eb05b60b4c65e429b99c6339a13fc2c709a609fc15f829b0576138a0c0c6d903022b7a24dc431044a168c24d45918a422b9221dc23d016e10ea0bac23f037e06540ba450d8806143204cc23d013a02621caca150729071e56d8739038d036611e80d9016e02622c3cadb141e1b5c383440f8476126a0c7c23f081d05ce0c7817289fb261c4c8898f085e0fca013c61b004d0efe29f83be85570aac56d4347868e2b9a27cc66916ea19ba0efcadf0f1e2ddc3c641dd95b6077459681de827f2b9c27e8b5909f104ee09d813e81af090406b457d8e562b722bdc73115b915e627e8ae689eb13d457344ff89fe2b9a227c44f15c915de3c58ade8aeb1e2456f45738e5a2b722b8c72f15b915be3848ada87630ec4571400180022022126c24d1479152e002883e84ab09542a5456d8f722b822b5c7b515c115a6120860e8acf2414571456592022b8a16ec00105b9158e4818ae2848f091c4cf4561847e05d212fc25f15bd0ece1d98ae2876b0ed45714433848e10ca1dbc3b715c5157e11e8098807308ec01c41fd83fa2b72228c45115c9116622c8ae488af115c572445588aa2b920fcc1f915b9078e0f18ada8abb077456d408b8006022a2adc23f0d81099e1338ade84c7098c56f45598e0a2b6a2abc70715b515563808ada8aa7095455a45518f762b822a7c78715bd04e609c8ad8826f04dc56c44f789ee2b9a2a6c68715b1152611e85d68a731a2c56c45378d022b62299c68915b114463418ad888c71ef4570445d8d0a2b6216ac7b715c10b263d98ae0801300242a7428d88ba118c5784257943e119c4e2405180a2165456d40df85aa037c64e81271926325464f869718fe320c636828d18a2096462940df8a220b2463f8c7d04ae0b2463e851101be0a346378c55058e134c13f82bf0536138c15d8be716122fa212bcc6718da095c14640df98a2037c629403b9d0200ec74145318f6a2b820edc1db15b50ca6194832f043514be07480e7043514b63e485eb0cd51036206896307dd14ae3ad83368a472b6415b8065026d146e68b873d1a3104f609e8ad88a2b08ec42385a50af5138e2718bfa85930b2464344db89b63d2a289c4db1e9114461648c8884ff09fc61344d389a630da287cae3103625ec47f450d95c6103440d890686d338bc1b48e3089f73a044998e8289e70c3420183f289e31d2c110823909df001411344ed9b4a0b0c6d144eb9aee354c6ad44e99c5e22fc71844e787d62c841fa44e58fce1eca25cc4b915c913360cd845680db01b42d48ad888a7283c25d43c38696133411c41ff83fe2b721b8c92f12562bca1a1c8d5059f0d0c57342cb850209ea162c4bf03721252161cae1058a0b0c3f58adc858b1fbc56c41c983922b9a14ec121026221ea14bc3c312662b8a14ac45315c909be11d857a8303060436b8ada84d72114506888484cb2b7c3c78b870f150976366878684b7236c46b8224822b38bc1b88e3080170974272825b04ca0a2c662826f05960b14005826b052a0a5c6528c93194e314414e811518a632546128634822b30ac61f811518a6314464a8c93186630d4089867315b104566268c3b1896318463a811519150b161628c5b059e049c63842cb859e049c1658c75191a002c65344e599c633b212ecd0119fe1394677825d19e113961458cc105ca0bcc16bcce319d50a2e16b84e50592323414582cb18ed139665182c9190e31f463f8ca1192a2cac64942c9851631cc638829d051b098462b428b84c20b1462e426185921394273828b051a138c13044e784fe30a2272c4d31871138e2718ad917ee16a45fc44e397ee01b45fc40079b62001c6d944e19bd600146f644df9bf221246fd442389be2b6475d84231d79137e75d89951d7913767928a211e45136e7a384671e8913667b382551ed10b367b780091ee10b2e1628c61059a134c14a8c3c858b0b2c26c827f058913662698c3a89af37744148dde89ab1b543c344d3986602e461a44d19926325435786ab0471133e40c8906838f162438441b3838e06cc4e144cd902a2212265c97712e22bca260ca25141227f225dc9ff173227e2257c78d15bd12ae36a878c885b10241ff842d0cd5129e50789fc8937184c2c0857a8933))) (q (ReplayFast.packedGroup 6 0x314c30c479b83021b5413347979e263be477e479595b616043c9c7d70aa91e4678487631e150d9613f86bb05d210a426d851b1a090d8e1b1836515e11e3e4c3895a815b02ac05681ac8f1b2b7c052828504cd1e2e0cd81fe8f130da47118e071c1d1d5e68b87050eae2b6a3c3c25109da0ef43ba47859082211c112478387ea1acc193864a8f031504573477f88d62b923b6c813138916ce4c88987079d002e35d85b30efe340c3be876d00151dfe15d800a8efb1c14677477b9dae110476c46bb996e060465c430795ca3cb435d871a84ff09fc2c983068ef33ab475589808eeb3d94166476d8516037a344c68915c51dae25a84948ed3146c6784767896a113a3b1c9df13ba08e2315c62b0b4209ba3acc40307ed1d46369881113890bee2d282fa8e9f019c3a642fb85ba1c3c17d8a2f11511d3602180388e8f08e43068817039e2212398cb730cd11cbe571881f0bd606b2396cb7508311cae56c82390b3a1132394cadd145e169c0e2405b8032016c01c472795be03fc08386d30c1a06a4257471d896e125238dca2f15b90eb656d8a1f0daa0eb2388ca2f0b4e22a20d0c54f034215da387c2f905b912e6023803886df0d2c11c881711090aae25c88ac82d70dbc11340b395b61cd436782ab16d615ba04dc0b3013505860b0816b0a21059639a823882bb05940ae85108537345c10c8d1884c3146c68282be824f0984093829a8e1b383c71147099a2e1d4c68c47079e12277c78547059a2e083468c46a9917a1aa2381cae5052a2d2c22b470195ba169c4c781c5126217dc49246ff9dda3bf20a0ce8102823a0a37eca1513f11bee20c816903591be640d8a0d0d391bde4078000898f131c56e46f5865a0c9c10d46f3816a035a378c9bb0a9d1bbe4568b93115d1bb62ce88ac8dd7345c3a18d188dd3017c0fc46e79b9a20746e740d381a607da372cd670f3235a2135c81b04d51b8e0d184ae8dc311dc24b46df89622bc236ece791d1d026e04d855e8db3107c56c460580d2181236bc121022e1442363c34b0472208c45946c588060fb2091c5550246155a1a4ca1f06911b0e5c184728d833c0478846bf883e139a35ec297044d1aee79584c71e591ae6270842304a213b416b83bd05e51ade41288111346000235ac19d089d1ace1f88b4f07d91ac66a38d5a8d531aa45c9859f145e22ba355c87f171a2202354c59f145e22b2353c5e30a911a961a58239102e09aa351c18503bd1a8641182388d3f12c422b465d8b1621fc32e813116e619b234ec9c5034627322bfc57f04dd1a6e29c8b7908b91a661678ae48d17283440d812590fa0494442437f95c60c3c19b85e906fd1a2619b8239102a159a343cad90d1e17dc2a646858a1613da341cae3103629fc0d646818b1e287c43e467b8d220eea339cae304720cdc2f485668cbb04c4092866882cf153c0b384ae8cb32b8c53f850e885b101c347842c8cab1f1c1cf464b81c2038c10d427984ee2cc413c464781c2038c2ff464184de089231fc237046a17ba31ec6d313be270a0eac1d515e518ee2c1826e8c7306ec10d41c5915222b40e281328c6f161413744438436110c313444195ce1104572463582f618ce0cb85608c4f05ec0da85608c2328bc4fb460f94fe206c4e345b195c6206c2d8460d939a272c40b86d30471072e4e581cb1389182e10d844302e915b6161856c8c13283c50146078642038c2f942e385c60b72302c04301c606dc01c43e787ce2b9a301c237046a086a300c2c3059117fe21f843d043508161028209044d17f650a84ba805700ac57245fb95b60a8c0bd81da8be701140e080388be318942a44415882a25ec57145ef86620ccc10d45ed904a00022d8cae312c606b22d7cee91df50c0676e8eb1060116b67438e9a8b57397473b45a99cba39c22ccce351c9516560038e1e89bf382c70f42fd85fa137a2a3cd6d1b0515166b68d8889bb13746ab45299a86355a278cd431ab9136e26d8d3285a30b4468744d799ea343a16dc2d11a110afe67a8d08800f135c15f82db000e375226bc4d71c190afe27882bf0b5e366a278c4e30b5a3612271c4e30b5635ba271c4dd0b52356226ec4dd0b32351226ec4db0b2a34d226dc2e909c6347a174c2d105d2342a168c2d905a233da26cc743043a13c2178c52905e111c62a38470894b1514252446f8a8a11ba130c2610b610a6e1308c830536137464d42d984c20b6426c8c848817102c26d44e189c2136a2edcf071e2d17667828f168baf3c1c78a45d59e0a3c522e9cee51ded17467728ef48b9f3a9c18245cd9cfe3a522e5ce7d1d29172673f8e928b8f39f474945c59ca639aa2e1ce2b1c8117067168e408b7f38b472145bd85da385a14ccd8f053116ee6c882988b73358c6bc45b79aca35ea2dacd3b1a9d002e0058d2a8b67002c69445b199060b62130c5b104c231622d8cc5518dd0b367af82cc85e73d7416642e59ebe3d8a16bcf5d1ec5037e06f8d128577037c688400b81be002c68a428b857633e206fc5b105ae0bcc17280df0516330a2d8c2bb19f9144e15d8cfa859b3d8416642519ea6094226dcf4109b513b679f851288173c8420544e19e3e102a269cf1d09a5108e78d84d2860b3ae418243039d6e0c0a1e0ceb50782108c76143c187823b42176cddb05d90bae6ec82ea85c3375c17044df9ba60b6a26bc00709be) (q (ReplayFast.packedGroup 6 0xa2456f475b9a2e1d6c68c49438dca109c56f493d95ba169c3f38488918738bc4618e30927735c46b984271a7a14a249ccee71dd920163bf880490f7048c43d855682d7142412a41159c5e38c408a816a8adf15bc5b585568d13041408486889247248c5714935800a08e2402c81f100924a60528110924b17e429b492390560c3a3cbc0a50f2d236e571892d11b51d9e3b38ae492432b940cd8826923f0a1c1408af09237131c1ac49198506064c3ff42719c5e09c4718491795ca13141ac46e79b2a0a9c6c940df8dce037c48a8d0c81bf037c69249159a2e34646828b3d1a05131e2638ae49223187431d490d8a7e242e1c086c4920f185456c4439845210e43dd4905904a168c112490387fa2bc2057c0af017e0eda480c0c9018a0eda3b2c2f505b90fe63b28ae70a420e0429f83f891ff20a417c88a886b32b9429083588a9306f435b422f938e2e3c4e5420b845e1d9456f42078c4a18a411240d78416081c578407d8bc2152203dc91f173a2482039c07b00fa01cc06b4033806601540fc48fd9cf23c047478303106123d667884d715b63484691870511e3340c15f48ef883e1bd41e745b7863216da476cadb0e6a1b442ab48eb931226441f748e98156097a46dc8190d7120e621888388f9b101457845b787fe0fd20f9c5b71aa6357a0eac1f303a9186616a854115cd07664e281d91391174e2338a7f107a2b7a2e8cad918fa186409345138a26174a182c3050ba50b8618285d0858f0b1c17042bb85763492373c0df1a4d174e3e685d285db1f3477942eb85d61b9c1768e188fc30bac70a47dd85d6384a263ca35098d0a9e3f082a715be1f723f0cadb0fc1232e3b287c70ad5227e00a88ca90d703d443546a781e61a9a379c0210de51d3e4bc88da8d772b843f386ba889b03fc22646b781b61d3a0cbc1bf032d1a4e42686b68cab18543f2869308b918d632a8ae08be31d842f185f08be706d431a4325864a17ca266cae50a4213323dbc8530f6d1f66032889e86ef23041bb88c30fb123962c285148c6710e431947b58f6a2b8a471c54108ce11ea15ac81d05690b9e40e8acf05cd1d5e3ab8d1889af0bf426b48e195b202d409e48df90be217411248dd9036283443e48db8bd6236640d8a7f12110c0e751830291af169c01b48d189420952465c5ff0e1d232656d85810fdd2316366855a8f6f16843db455394fa154a1fbc41f07ed22ae40d8680914b144c2e8489f81b606dc3a644db85d2136c21487051a050f261e484fb15c522764b38ae280e701cc03b82628fa33a2c1e0c7d11d3e0f0244cc0210036056405a827881032754785407d80fa0204131407b80f601fc13148898cd62d9c33641658e720592295cd171a321c24295487b834e08e23cbc021003e006c0ac86f287933a041e48e82829f3254649814f0f422b623bac44b0d19176e7738eed1e06176c27082510eea0ef42768797084521e653c855290ef38bc45f8e3090eb229470d486b88ee204c00045ad9c5e2d4c71843018b5a0c02096c8510259219e2d388ac90cb259c4ad486195c20b245be855090ab1b5450789c48d4f0c44353484b9ab635c23c9cadb0b1e1e4a420c7f704091bce18a86f282b30a0c0ac483f8702142c2804457889e030422b483d95ce1484116813e907723844728224829305240a5828d0629035606a8ad89073169441bc58104dd20d66b387991ad120ce7518f01060620c63e68ef08207040c080825e905f2d241da482d83321c0a415c5e70471209e57284b7089d208657284b708ad207e2348ae4901f18c43178224827304dc58f81388c6706fc319480d8302270a405c19d0ac10186030813a90131f3c3e48adb02f62b7a403c7c90bd6199a402c7630006089a401c05f044d20060c485728fff09ec58d82768ffb2b7c0bd82a304bd1fee0b387628ff30adc0fb47f7853e01d409b430b8a7e0c2a0e6c4e91c7104964428125039a08e210ecd171a320874110822688971a3c22547f584be022413147f38b4e11723f8c14902962bc23f7cadb0daa283c2aa47eb861a1b123efc6290b4618da12bc81104ad1f6e28583b08fb3090c11c477b8a821542311c4630c451de64ba897f15e51cb651488bb0ddd1ae6571872d0ac90c1e1838f030bb61e5c35c46bb8c2a118a145c6bb1a0a2b7456d8cf10e0a0a2c6868d208b9f0c1c35c45138ef2173a180c77b0ef20c021e0c77907810bf635d851284ff1b9c17e40078d761b9c13f80071c490b8637382e085d71b9c17545bd8dce16f215dc6bb05751f4e35d828a85a309fc35d82d081bf1aec06f459584fe1aec373859489bb1aec13f84dc85b709fc35d82da89c709fc35d84e31b05136e35d827f09b50ba635d827f05d10b6635d827f05b1049e35d827f024d16d600585b489c30c1c270440b860e102a269c30709a5108e18384228ba71dec2e945d18ef61742181c77906050c163bc8ea906091f463bd8ee08f9b1dec77147bd8c361874112453d92fe154a292c5250966108415e853d00111eee0cc856089cb139457047b9833609ea3dbc6130c751eae6ba84eb084e34f46a3444d95b204142cd844c838f2b6c0e385890e721eaa3ccc79d0f3208e21b1c36308662bc23dac565171a158a0cbc4b7032e07da3d9cadb0ade1eae5c284728f4f27c42b547a3863e0c8c10d47a1992a1a5c649461998a2) (ReplayFast.packedGroup 6 0x2a644f187e3007201b4377897910361aa44bf83b913b2248a349c48108ea121424384830e3a2b92187cadd08ea1204242848709061c7457242fb923a1da456f85eb025229fc3e4854f0d9a120438080590d262b9c2428483146208dc11a8a09101627d41f583ed132226041d48ae509021214187831104760bec10d491d8906120423a8485090e2b7438e8ae490171f2451a47698e0208b4573470189060d1c5724693890a120c1ad89e507d51a0e16d87688cf70cdc2f381fa8bdb18543108a1c825304a457244998b4a09ba094c12915be2b9c24c8381071e03b224cc20b09060d1a094cae515ce04a41c784830902082c34284870ba60eec11d8979141a206c34989d5035a05360a6822487772b9c19c817b127105f64c0896707dd04a6572848304160d1a08dc813134617b2077c8130bd903b62f58682807312e401c859312f2206c43e405980b22b6457080e901ba03bc0be82590902121c2638ae707020e3c19c83bb01da016456c80ef15ce03a419c8481090e120c118817b12722b92076cadf0bd629fc3e4866b11b6153c4e081810252046c2b9823510150166077817d08ea121c5738381071e016456f8a7f11b603b43e48ae081db2b7c53f85eb04b209942a7867b03021b54076866a80b303bc573838f071605f412c8ae107762b743f384e513ea278c4f88ae5096a0164522870080b32b743f38ae704b2120426384b50a42016409f85a7131e24f450084670932112c48e868c948b08c429743bb890211d4242848709061c7457241d18522089a077ca4502fa03bc5238adc81df2b7c53f85eb04b21204242848315c225543e48aad13c627c435d82650a9e2b6406e8a19130228c41dd83a91032123c0e889cc81db03bc0764a4788ea1204242848709061c745724a45890612045728ae70a420722521ca0d108a280a3b4c4290ed2136a4f2c8cd13c91cae4bc834b04d5076e082872a81db03b40ed4a4191b6248a3a1c7430e9608e2400c1a5100110e60bd843882fb12041058ae7090605f423385790a422b924dfcad90fce27820bec48309022b9c0be838f15ca082c167417d937e17ac56f814d0bce29040be8ae4889b112c226859b16f214e20becae7041612042438483098e12d457082cf071605f456c80e90a5e05ec49c417d95ba169c3f3898f006e07140be84309483120c2408475090a121c38e8ae4947f10c438049bf841612042418ae112f2206c0d6868515be0fe4572499d823604a42be493995ce0d1c3dd83388d0b2b9c1c0868491671aac2c583c2915f090411c470195ba169c4c7815f0e51016625a84b70e01006600c80588b2b16541c246e7915e2dbc459463b8b4618ea293cb9d091d13b64608238877b13b41de43078a4e0bb449c830689b726fc4ce84da8bb7149c2ed45cf8a4e0c1a1b2c9bf133a0d922ccc5270b9d0e161c28598800f26fc4ce86e7000d17161c285c4878f0e141e342d1933a0b422cac99d137e165226ec99d137e137216dc99d05b5138e4ce89bf09c50ba64ce82e8824f26740934429937e10a22dac9bf0b69002e4df800b1a763542128c52704a10ef629383bc947b0e147274a3b937e34e251cc9bf1a6d28de1c28e508d0725e434149e590b2279251acaad0c4215aa20ec41d0a9928ce1a586ee8923263c2d188a8869b12441a683b880b3016401c4a3195ce13fc5a184f6861f2b9c2408483096e148456e84ff0d52119c1874a238c2a112c3384a1d95b2107c1f5430f83420c3a50cc3ed164a0fd2504c20b0a61281e02386da9403263c38849ed8a5e0faa4f2c967155a18843c747bf955a18843df49e195b218544c786870e551e1e293840b0f0d277e4a282410ec527560b88183138927464b78634938f06044e38ba11019220e2d3815f0389165e2cb857e8a8b15141634777833a00da047c08f044d1b8e40d896c8b5b16b470d452795ca3d342938f4e870b39141c28e4511aa391a1c2cae3070a391a275cd6109d51b6656f88b7117a0d2c337c5e5138219ae3358b690cdd199e12c86150db20f3a296c1a90dc50a7614e8131172e220a1ddc7770a5a199c09083ba939315042b549c18a9e0eec2bb456395c623344b38562937f34b41058d2e8f57354c6af87aa934f03ac2d289a680ab015411349bd880e26a24dbc52f15b126ce4188f0086830d0420c49b1942a27f231cc1bd0c7126be2a3827e935b359c1478d688f1b2b7c151878c9357107c06e83ee9353107c06e83f2934f10c437749a1871e0faa4cfc96b13020fd213ec15904f90b6616c899d98a20964629499b9a92356c49d420b84162b824ccc5a7131e22d24cbc7dd1c4d265657189790bd6123a4c9c7e915e526363f8813a93172134429822492ff28344e6496f8ebe1d8411242d985b2049c3d08c7e92db2b8c4b1841892d31e742f2848a92c306fc0e0833892bf06f40dd833892bb2b9c21a883c8f9b0fec3e6461f8c3e18ea4aacae10f9214c24a9c2c71ae2361a1bbce2f06ee38c2046c08d044d0b1e37382c684ff1b9c13f42d38dce0b4a2ddc6e70b750a6637382988b2b1b9c2ca494d8c2e25ac4ad47338fce15f2155c4b505551b6e07480650071141e36d855b033e1cca12ac50704a9252e02e807104e5116e0cd845a929325e42c78666928f269446248f9934a114a47bc16911f223dc0924945903e1dfc11347998f32)))) (q (q (ReplayFast.packedGroup 6 0x24e65ae84f685f72b7c3af87c905f5046e56c89390862046c10340ef934603ba563c12718fe2b163e486ba9587049c15f4ac19c4e2afe71e8a08957b39b42d44abb87022ae61ff8a1895130ce416747759a2e3464375821d18fe136400285a7131e17dc30a87e70ee90f7e1c083de91a32a2473044178a12105c468437d81ba0df41f64ab78a1602ac131491d8a0a1fc228bc51712392ac6263884514c128f62e981ac91872b7c3af825c89bf296c51e88c309be20d44d7448389062ac22d7cee70b5d2ad673d8e8e822f1bbc08b86aa843f345c10f8d1895671484116883d049e1ffa558c541098e21145304aaf8806143a555c40904362a2e11b8a3a94bb2b6412c8850923f142c41e456796ee159a1bcc931124d0dce48f837906e528ee15b831c90bb188442f885d090128de52e8d168e1f3c244028f0a8c77345c3a18d1885db0bb42ed461387161c3a2b4c239066e15a20bec96702f916ee42386130c750bae2dd82ea85330a6417545bd8b7616f2172c2990b79094612882e485af094416b45c5946e171251cca371ccd282651b8e6485770aec51d40df81be28ea169cd8d05a5273e6918a38934f282457045ed84b217b244fc20b0ad521ae5458ae090a3273c57040ef919e03ba28cc51915cd0eee07583ba8ccf188433347df81ca269a344c10b0d111cce3998adc81e303c443546a781ca1a9a379c011113d128600f86f282d712840b540ed81da2b8a30fc8510c3d0a76090829c8cab211c3ef4197832e2b7226ec65515b10ae641482b8841301240a3820900be022a13fc4dd04fd27ee56e8ad9131e169c4cc893d02be0d2a248c49113a91e0e4b1878e86a7262c4fd406195b2051c03042dd81c2038c590864b0dea0ce416e83530f052aa604e80d8954f1b345494aa590920fba54fc1811525231e233850e8d470e0420186b2831306243514247918e091a54ece8f1cda39e221dc0b7026d1026191840884bb097456f40a3814610ea54bc235046e1e8a4bec97d10f106d60db81b5043526f618c8407137a281e5ac89aa881306dc50343d584e601dc13d417d88120f540be45459ae21512543c381150d266e6a9899a86e70dcc0ac4a959cda39d249ccadd15b21f9c49c444d95b2041422642b387020aca549ca0d1036271250ec98914392a462fb8568916b22f42cf88b48d8317543604a8f866e1d3a2a3c9310acd138e21484f089bb13742718547151b109c69e45b7870216da145c28b147123d647a8a38947b38ec51e457595be1b4c4e181a90ae92a2e30a89ce9513383c5364a8787fe0fca29cc59b0a712a1664a815319252a0e3f2846282af1f243de89c882ab324c0aa815680fb01f41124a7184860452147ca7104fd07466b38d69051e074249dc2b7026d1b966a98cf115b635c449d86e509a2136a148cd671ad220d4148828f09dd2a066b38d6905220a3c1844a7d955a29de42c8a6094e70bb47804a71949e151a276ce2f1c62230c2764a6f99e22b6c56e8d050e0a29620e6c1cd147929b67118a5a8d6f096416445d18ba20b6435b8c6685630ac41654a6b8fa20c1a534cd8b05a525162ff81c8880b3c244a28f0a82d714d4202816a94cf17fc41e4a6585da176a531cd21147129864fd8ba113ed297e23b89fe94bb136468c4a5b9c7228f21b9c373123d296615f842894af08c4119821a916725e44594a55967e09d2529c4291a9129463f388d6949f10a42944a4d9c22388a3bbc77704ed292e71c8a3d1cc1292640d897e858f39d43e842a59b0e0b1a0abc15715e105ae152816a948f175441886c18d821662459c34b116529162c5887e947f110424b43259e12277c78540db80ca036c1924a35840e08942d1826e9073206c506883886fb1f6419c434d86fa0d3250ec963109e256a47bc33907d519662038a0d14fe196428685e3131623da504c207139d275611285f18bf217c24e7c7e709ca2e2416a49939036283453f89c492732b6456e8a3f0b4e263c49245198a322476282857890731b4c4e7438589be0e12405c9310f6904e609c8ad88ed3213c501472d879e1ed226acadf14fe1352380cd67052235a2349c0b5044d13e62c4869109f11a0e112823b09350db656d8a0f11d900e601c8adb06da1f3c57043bb81ca20e21b6c3bb15be00e456d86d506d9121e0cc833889032b844b7895487772b9c11683ba88eb112c27c43fb9036123a1ddc48309020eec1a18ae487772b9401c83bb15b62b7424184810d0a25742338a0f11da071c46d897912450eee23a8481090a121c241871d15c90ea65708aad0ad50e661cc83a914610c3e681868315b904a620d83fb07dd016648f87fe80732b84240803915ce016409488450c3a186c23b8ae50ba60e3c1c088db15ba12d44bc8a0d10361aa44bf89c50346248a17dc5eb04bb29fc12e4129890211d4242848709061c745724059807204a4240848315c228c42338ae70c3a186c5be847700b2072456f85eb0a9e1b343de8431062203ba02cc52115c900e65708ae705f60e041c7803901da2b7a01ccae500b22b9c17d830f0d2608b41c78381090212142438483098e12d41dd85d311b61c043ea87c512f2283440d88450d5200e435c892300da24ac49784890e5a264a380c483098e121c02c8ae705f604a41878381071e12042e988db045a0eec25a84850a62118c3d389f51542) (q (ReplayFast.packedGroup 6 0x108420d80d68db7086c2f786da904f25e4013480f9c0e2baa3c3c40b0f0e0ef458082d688671104549429b886a209a10ecd171a32087456d851b15ba0a6c2194783932222a2333c32b0ccd18e64b2887881e3262c07882248b5f16bc78745878b1a1eca25fc639093e125202ac32b00a90e46290839088eb210c3c14473825a253218ec58f08e505ce4c08a18818b14fc06240db867227b202ac0db00aa2b7c3e385eb09aa082c573853f071e0d1c57240db95ca015456f87c70bd613541fc80ec80ab01545734093878e171a02ac53f1606024c56c82b700d608b43e784bf15ca10d40cd8521058a0d6422b831d02e60be404a805506ce080c319873d0b0d024e5818093045a2b9421a83430a42174c50782c5107e236c2c780ba81272c0c0498ad901b612fc5728435045a0d6415b8521033628ec17c87b90c16092409f4361858200221afc2f706c20d7a049c093086a2b92049c53f16060b14582809315ca184c52b880f08ea18cc0c0839288eb14fc3258474960725e450f881b0b1e0f5a4f9c1b913ab081410148ab8a92086a407c8cd15a51fde32583ec8f2b178c26a45578f8e1b542ab46bf919a29d449786e28cf71c1c33d87908ab31ce42ac468192f222aa23ac32b160a0cf205dc6150f9e02ec23a45f385ee089a2b3cadf0d9e155c0d281de8a2f1e54112451190f6272a23ac7cf08e901ce0ac8073044d13de2998b7f0a2111c64bc858f07ad10ee3e78470853f2b940cd882080ab2b6415b806b097e107c297843b053e1fdc02a82028953025410d806906cd11c63de856a8867084c113409381262b9a18bc2b7062d0c2629783f281270cac0494097844e0c24031835e8127024c56f881d012e110453f8854812f14fc04b439b856e0d9a16ec1df0aae048c16e433b86fe0cdc2b343358622275204bc81d141e024c56f86d514fe2b943e38097058a2c24091833705f617ac3ca84d506220fe42b24097903a283c0498adf0daa29fc4e2897913e61a0204ac1c1160d024e195853f13ca0e6c19a8ae50126258404a809715b210d43b5833b07de14bc1188633107a0adc12487b88737025c20f8ad8867f10d428b4335943e20744bc858f07ad0bbe15b8b1085cf08c42f942b584c21df453140018c6218bc407825b11be0002049c53f0125052e0a584328127024c21a8ae481270cac04b8ad90126283c40e89790b1e0f5a049c9e500d612fc50c841f06760cd41f5835f092a03a40738093160d02060408f08846708cc04c40c586561afa04bc2e707360e3c04a80970c2a1f3c27c8961018a10d457240c5845a14fc25f832b092a146440e8ae5099a174c06280cd0d720ad4498833705de1d8c121847108d90bc655688df12b50b9e173843515c90b9e572853f0a42072204bc097086a2b9204bc097143e08b429f832b097e13dc5728917099a25741a3819b012614241c6896105ce125417880cd0952128c302844280e70294039409796260cac582833f0a7e025c2228b02867f14fc19584bf162a258419f8494962b14fc116834715c92c4e4668ad289ef0eac1cd84f696231484587c19b04e51ee629087b8961b1f1c4b7856a9617351c42582a4858b127c162426189ae298c13089ce88772b640e081bf043614bc21d49ed883e27b2584c10702161b4443d89c2960f06fc10d4b0580d2181a581c64b06792c062a08ae695ff29fc36688c50bd61f240ce831304f5238656c814511c12bf62b58b7f0aa12bee3e486210ad52be66b882d293ef11044fb4af782de2712560c7dd15812bd6506884513f919a62c586910cd1201e30e880695ab384456a4995973a2652577ce3d0b890ba663f82e890fb206c43e4aed9036221a575ce1b09d20e12574c407143109c62208496822b0454120827095af25e42c183d6947f28fc27a492395ae248a55cc5e70ad10c361868ab88e930cdc3a483708c270c9c3094ad7902a1ae24aac7bd12a92b567118a4a859b1034092425184a20b323dfc7c90f7d2b4e556862d14392b1e5638ae09563082c27a41a183422b7a018c02d006204ea538c4671461247606d833c920b1b4c4e1402b805600e246cc22d107d05560aa8c9490e729fc2ee480b8b4a24422eec5e91015058e0b1815d0f69049637d81250831167e49885dd0f69113607f844c87ef03741fb45758fc2389a156ca7104e1036611b80d8834317ac3e481a084ab0ab412a454786961b1c2cf86ee8a2b142448e44918bce151a241c5e71262242221cc1bb08710e6611a834685e708dc1a342dd834a0cda16bc2d705e5046e2f081ac8057120c57284c71562283440d8ae1155a148442289fd0882268c4d285d30a2a00ac2418ae515c22ac45568845098e28344fe84411346269428a811b07020e6435982cf04b201c411a86f505ba28644038ad90be211da08dc4411346269428a80ec80572b4c1c0891f07320b3c1058235046e00ac1c08a190f46206c50689790bd61d3c3458575066d00ae56c85f10922081c112811b146a20a4482859700561bbc31e887310da1a9419b85e911b12b4e07685158ba6148440d8adb15be08b448f81c907160e344bc87bd035a1784112823b0b06086c28a85f315b92b464ce8238959f24bc1dc4acd834e270a16ec64705b91d0639f874115e514e656c8add133a14e2403c9790b06201a565c06d0ae52b263428b5d07bd) (ReplayFast.packedGroup 6 0x2b6c2208085167e00345a28add051606dc3bb8a6f024e0b6463e8c6700ca1f642f78af515ca131c3fccadd03361fe25a2cae5086a1104422899a9683354c1168d3d1afa2c2a59fc603087a2b92478c22d15bd21962f784e690832334432452398fe148c09388f083d307a44204b3d9a1a298a4cdca0d145e27f2425cd7d14d109b61368d531ace212a3bbc99b1afa0a9239ec09f0abd09e613c877684eb0b0c13a422384461cf456d43a7931e0e9c19a4b0d95c21f9c1cf4a77945e29da536cd5f1ae927664e989d915e50c7650a831c91af386c2748a6c8a9f039456f87c912de177c369854e915f28bc46b466b8eb622ba0edc0fd03b504860908a3483b703fc0ed444b889619aa334c7790cd11da650789fe88bb28343b4408d88ba14cc05c8b0c80ef177c2a74035833600d43dc8b1100ee0232335c7c90cd52cc60e7888092fb2cf456e47d595321f544be464d90222202322cb3115b507ee326864503f52cf626281f696771e642454a8995ce14841f4462795122b9a0cac1950c4d1d4e106875315b52a7e40b823895231b444f642678bce2a42131c26304ce119c54f44c98992002259ccadb141e16042aa4b358daa1c2a34dc69b15b12cce4d684ef10690e1e4bc838691af235c56e466b8bca19aa598c58f0aa92a46347893115211fc62c188dc8ecb287c4e1431b886a0c6a1d6cadb0f8e0eb2232cadf0f8e1d9222fc30307820c1417641498292117c23287f095a324f45684b2f844a1e1440544d99a32345c6b38d690e021e7426c403f807e2b82596c22d15bd2cae0af845d026208e226fce2314b6137c7184b278e022c9a3c3cf010bae1e1a150c59d054213da0e9c8a903a622c21cdcadd038201941cd4b2995c21f244b789c8964f20d400189ad044d01d603a807f04e922be38488af04392a3e10582ce8c1311dc30449b98076000c35e408d811a0644113431b893e0c6a378c9b90de10c6e18d876a94f728bc5214a1b86222a3a00cc333003114f656f8265069a29ec50d853c948711dc52144bf864212fa591c3330fb12bde0bf8af696430e3c1c080ec963f1eb43d885368ddb22f43764a55870214fc296482d8daa283c0e54277817209da162c055058a2b6a37bc7850ded16667308e7b0b9a22942ea882d0b31230603a827884e7295413944df94b6137c4608e2e95ff0f0455ecabd1d192bf629f832b07ed215e42b80ee92732b9c49c847a936f25e42c78a1f15d9221e40a888689730044007806d0b4e26dc25c43f787020fda57dc2b700d6080a564c5df0cd51e2e56e84b70f1522064408884958b06e438e418385b2060a1b2c36509b62b6a55cc6150bce25e434786718b1e1f3c3384ab7821203f40838ab88c1f2b7c53f86d3091606a430742bb8576345c06f87d319e233bc59d8d18894728842514ab38ebe2bfa49dc40712750d061a08ae28cb3196457140bb81762b6a039c07315bd248e5718979124512a62548adc86770cec57146db95662b9a04ac0950db5159e2b38ada8cf719ec571443b88762b824aac95515c121765cd885c943b233450e483994fe20e21cdc39b15b90a6e14d8ae495532adc56f4475919a11d219fc33f15cd105e57d8ae084e310d41384413958a2b82162c31b05890956209825485530aa420b42f385e62b9a1efc3df15cd247e5648ae687330e64573449189222b8a2cfc59f15c517762ee8ae290e721cc57148c78a16231a474c91f15cd1b8e3718ae28f7710fc11a87ba87d32b9c1f484f485930b245704389871223a235fc6bf15c513de27b8ad88c0b0cb4302454995fa2b82115c22b15510cbe19785488c2710f430945f191a617c235ec6bd1d010dee1bd821284c3098447a4b1d8a7e0c8455d4b1b803a006c10e4b19886613320b0c15f02c21ea43d88576961b0b0c13940a9814e02a42274aeb941a12ea53cc9af15d529d65868ae08feb2c3457043b18da20a4a1baca7514f22bca187c3b115c5060e1878374811b07fc01a808c829b060c0a643b195be142c1168ae315be02ac1d883b50fea030c039445995ca116459a8454962f2b6c50a858f01791b2656d8a150d911af674183c90d792c5656c844b047217dc299447995b2168431484788f2706642b046c98d921e4a519ca2f14652c4e1a58845148a1a92440cb6911012c26113820504320a4a488c85312212b4e4668ad2960f08b41584b0595c21f244b78afc85ef0bdc5724309883e0c2201ac1ff006a07da164c2d517120b2252ccb3703f124de377810d0d55084e10988f4838f2b6c3e781c691d3027c06c48ab95ca17fc17bc2f7122d20be73d85cd114a17542708251077a108c416cf111e0220c41818795952a3a423b2c79515bd14b62338a3086f7298c28d88f486eb340c56e8adb19de146c52c4373926e24fc57942df95ca148441642b585be1d92043c0b10f9e14b203cc2b50762030c113801b00f2021a141c283050a0dcc1ba837b044d1fa656f82a311d114b6055854e86530ca445543eb8fc61fa41b8434186e20d021d9c1670a5a08e21c8c39115cd0ad6571882f0765084e17e8add1a0a343415a406f8e7a084c56e405d80ba01bc1f54b03886228d23c3cf1108461e1a4f6c58f143e1c2a1fbc40307ed259656e81ff08ae08124a6ca0f13f1241656f852d1209120e4bc8482927725ec201812490f32b6405b893a907f))) (q (ReplayFast.packedGroup 6 0x3bb42ed8b010b9d097e190853f0929096e431886f1159091e398866c842f082c116841315bd085656d8a1f0b0a1552108cadd15ca12dc09e420f842a084410782170ef2091a111c10b0f31087e56f87d70955070e26384b714c1056e56d8a0f052504ae57284c7145e2b7415b82ef033604ac0a3ca5903ed040e5738521160208b41ef4101886a27e2042c4351511012641887868087010c67887cf15c1010e04280430f922b82021c26105b2319c57383d90516190c328812718fa2b843f380430b4e28bc42280fb14021bbc05c85f715ca208c0248132810b2b7c3e48ae0809308b4177404384c20b646338ae70cc6190c570812718fa010c1c78b5900920bd44c48aad109e256a024cae700860e045718b59071e09840938c7d083e1f4c16c8c670cc6197c1ec8adb05162b8406e865b15a60124042810107de212446e408587160b646338085071e0e043448ae305b2319c3028d031a1a298c31d881b0921021615f83388093231c5528146808709840938c7d083e0a9c3e982d918ce2b9c1ec8adb05162b8406e80850a7614d4116822b0092010c302832d0ba2340c6868a631a2e346410f81c30446040c16c8c67020202ac1f98ad315c5040e12f815b0a0a240a024c2a704c20b6463386630c86197c57383d915b62b84042822d0cb60124404810310920c640a387e911ba2b8a081c2a704c20b6463386630c86197c57383d905162b8432d8085160213940248809047e08b40938c7d083e037408182e704d2119c2858ae304b616c2134c26105b2319c57383d915b6198c32f828b054e190c5708085160208b4272865b009208fc404812718fa037420f81030fd22b4c571415b84be145408841478a160fda081c9bd07e6040c3db88c702b609a4112404995ce09840938c7d083e0b6463380dd04361bd40a38b0115b609840938c7d05b2319c06e83d1143a01220a3c4f307e62b945718ae70bfe20f43798467118e2074293404995c60c3c055814700920442042c261024e31f420f82d918ce2b9c1ec828b15c21f9c2008261024e31f420f82d918ce2b9c321800d001e0cb404284e715c62ab450e44018802295c19387bf09cd1006130812718fa0b64633822b15ce2b942ff82ce87ef283443e8ae287b31f3c57040fb8b4e03ea17ac407063226aa0a2c14512510b9e42f862a857f295c3fe427595ba340c28d8b3c84db1eac5344269941a20442154203834e06342b941f58d2a261429941f194a22b720f7c9810d6507b630182ce83c712b42598af08307060c29441b78b1e1f3c34088271315050e56d85810f6504f656e8ae5099a0d640608034827310fc173413788061fda07bc50b10ae2b8a053c5bf0b8216b471340858dea0fda041c7f315b101de041807718fa049c47a877714de2b641058412810708b456f407795ca021456d807701ee08b456f80a71afa0a941168adf01ee020c03b808519e22b6c1058ac711ea1ddc5a08d671ad2250c4d684d90e0209a43ce8429057e340c0db8603026e08b456f820b082504de1168adf04162b1c67882bf1a0608b469e8adf04162b8456388f51a8e31fc51781ef1aa6356c13687c9026e1c8409e8c67027221141ac899111fd04de51781ef0416188c09b89910111029e56e828b036e2cdc0cd82b70eee2d0430181f914de26b4380805f024e089c63f82f51236029a09eccf106ca1b9454284ee823f0b6415f40f780ee03dc63f812711ea1ddc53781f119e2340c15f842911e22b6c26c8b4081ef131c053822d15bd029e570861501061f2407b4083841608b456f808311ea2b1c145408380ee2b6c09e822d023e2b7c041820b15c22cfa041c0dd045a2b7c1058077158e35f41528d3d1a8e09b43bb811f010a33c456d81e3083e08dc2908083036e01ac26282b7014e180c0a185350a760be40a4845a83c7340c15f842909b22d0209ecadd00d613140cd82b714b1047e56f8cf115b6082c63382d911ea1ddc537841318fe136c64a8c93029e2a143578b33168101de03b822d15bd03ee4c7868c80ef01dc0938c7f04162b8430a87c9023e118c16187e715ba01ac07d411f80ee2b843e4812718fe185452280f681f7066c4be40f795c2082c23188450fce19fc33e828b0dda22b45a088b7106901de6788adb11ea1ddc53780771a060afc21488f109b22d02068c5350a762bc2053c6f50c0a23da044c8450a8d01de47a877714de33c4105822d15be104c63f8275041623d4570822d15be1ddc5378b3f08261f246be82a51a7a351c13682b7033608d42908adb0e0a10a4522808501ba04f408f84b703ea07b41f280fb01f203dc06881e3030201dc05382f506fa0c54044877a80ef180c11d87d907a60f64370852d00ed034607b80f90842066c0f6855d1642148414a81490a6a0344518411f856e35f4152822d1a7a351c136820b15be104c59680dd13220d644148401056e066c2908145023e080c22b82048803100403683a0827b082c1168adf167e104c11a8cf1027a148c07d860306722d1405383f2968b082c1168adf082604dc0fa835884eb319c1b28c951926053c54286af16662d02044c08904e92cfe5568416965b01ac20f8138948b291429084c7010a2b6c596822d15be082c5634b2d95ba0a2c0cd82b716821c044b24a4591ea1ddc5178a6e8f7f082c3df8b2c86df0d2c522836e810b) (q (ReplayFast.packedGroup 6 0x354c5368d6908fa2a043b7858f089a1c2c14882210e2a1cec031808b00521a6a2b0c12714c5157653f84771525153e573812d137a31f42828d0d0a9e158453189cf0e0a15722b0cae7025a26f46be8c7d0a0a13622aeccef1585153e6be8ae7025a26f463e850509b2150e2828d0d139e09d4294ccf11585149e573812d137a31f428280df1a7a02f457281030a0f13c4571449b8b0a11da096c12d0a0e107424d845a8a0f04b46be850709361362283cd7d025a09b469e800b03e60a642778a6889e3206c53f899501d909b62da826c8937141463e8c7f0fa633c46778d050936340a26cc3ed083a07cc3d5854285a3141416844d79c7e2822264ce3f147112e671f85c4814f1f8405344ab8fc238a2249c7dd014d11ce3ee8e2885a735cc16942a59ae60a9215dc2bb1a95116e15d8d4c80170aec00540df81be352a20ec0df1a990fb606f800a86cb0d9427843a386ca14a21cec3651a910b6616c84d685fb0b6417e4127824e135a0f6c4030cb10586083839c806b00d456e415d82ba05820f5c1ed15cd07a60f581e8837f0c8c25c418b83162b8a0bcc1bf02f107d60fa8ad881eb03d42a7439f967e2b82114c85d15c1028e07380a28447107456c420f8d5a083a0cac2290329006607480188427211c40541af81fe088a096c3a3025a02f4239821311ea19541cf87610ebe25bc3c286550b4e2b9c5568a2f07da06bc50043ed93620c8448683a715c50e7e239821311ea19543e387e715ce0e7c22d8625145e1b8451788450b4e1f9c2038b0113e20c84249890d07da1c44376886704b62b8c1c7882310d20e9c283867287472b6463f812705fa084c47a827515ce02f4264858f0f8e28541d1861b0c6a1c4c59a43a3908a02f45738aad101628bc09684ab047e0e8c37044ab817a2b9c5568845101628bc597882509561b82264c7610ebe1ec459788e5104a2ab451784ab0dc111ce3e4861508e61f9c23187610ebe1e145978825140111ce5738b01024e31f42038add155a2b942398381071e03b2255c9f1163a15bc37b8ae288e70fb41f88a97025e0bba096c0dd18fa049c56c8259017a2c04573812d042623d43f387c70caa2c344e8820b15ca191c5448472825b037463e812705fa037c6be812c88e7215c571437b82be2b42178c9891076256a0d8c8430f1d02f657380bd04b2188430a8ad918fe049c0d8823f06f60e8c47c82f086f70bf406f8d7d1a0634341bd41b1817a1884573861515b231fc093861d0c361ef43c2847315ce15bc0d886fd0c221362239c473163a03b2239c2f113461bf21d1c3210a7e24721cec1650d9e1c2a178c2fd01be35f447a812c817b35f457380bd05e231fc09382fd01be04b2178cd7d025a0aec4358d04825b13242ae40bd8f9204b417887c910d6084c0938c7d017a158401f82d50ebe19f420380dd071e0e7430f883a873b19543c2896f03621bf4190853f07d902f64358213024e31f401f87610f920b543af80dd0416163c3e4867d0cfe19dc23989bd0caa1e144b78a15017a0c8429f8b1d0746149c57140bd8bfa0e540d7812b11620e4c05e88b710de1dc451142f190d60a2a096cc7f024e0bf410988f504ea14c416a87610ebe1c843918ad905e2264406e839d025a187c304439d873a14fc21242f18b1e16044de8a15131612ac4b5864103620bc22c0c3a1104a2cba2b7c38f064214fc41d8ae88ac3039407a8a748a4f17ac33844d99a0a0aec14584c91afa0a642938a6886f713641bd855c84db07cc136455d8532149c534454394d20a62136c26d053114ce51784968a4f35343d545239aa6109c2dc449b95c218543e787e7131e102423187610ebe126c21888250e21103e42d840e8a2b22bc56e4505824e0bf2280c47708a5103e2d1840e89e710d456244ef9aa6109c53644db8e022c6c3ad8b3289b3354c00581f30b722a346a544c9801635340f944bd857634fc0058d4b03e512ae46f8a028707386c71181cc81470e0c05144958ade2b6a246cad9083e1232249c99112a21096203832107dd0b06160842509910cf6190833c891b2b6403588788907181410d4465829e2a1427784d0801312f4004444592361c6a10ccadd04320fea183cadd098a066c18382b700d629621fdcadd056e1ba20c5ca7f07f505e60bc818b088a158222dc62d161910ae028804f0aa902160428ae6885339642d58abc88032b642d087e70d350c962c5829d0cc9069e7848f0b13ba207c68b8d19163619ac1928adb0e961c1456e41a3833e069c0b641258d3a0492077c0ef091a0ccc1988ae714ae068c2338591027d045e45e8116834703bc249848d06660cc44f889e30a86206c5738a5703460ce44e281810f262b920d1cae70b220722077c0ef15be1f2457040ef95be0c8440d89e313ea068c57080ef12de2b5a1fbc3110905068e0d18adf14fe15dc2008ae107b32a8454c834c83472b7c53f89f10bd20f645708aa115320fdc1a6834b095e068c41c43f793ea278c1fb43d995be1dc44f883d8880327d419089e3103622021fbc321103622144bc43d995be29fc54943d190b2239c1c0889d12b50c3e285830e865b25bc232430f8a7e10d4280430795ba01ac26287f885cf2b9417c8916857f25bc5704293813a157c11580b909ed09a677c8e790b9a3a444528303060e20c41e086c11d161c1c01d42619dce) (ReplayFast.packedGroup 6 0x1b541c944df9cb2036470780f909be16122c8c7c904ca0f6429e40f9895603e22c3cd3d149d161672c859881a7034c56d4581907606c2069c6d501a515de36a89ec8abf038c02d455b94ce2b9a2a1c96b141a2c4a27ec98707a1035e06b8ae481071f9c04144dd856e2c3a26dcd69084e1dbc56f428f9aa6109c14744a78b023bb223fcabf0f12135a23dc427161511ce6ad80d981b2109c4a940499cf2172474788a50606012222acadf1a7e1642215cadb143e23b40b2858704710dee05587da86bf262c46e407f80fe2302177c7c915910bb6707847285b32b9c52b891e81672b6c3e380b2855326041f742a1801e180c0ba41b192d606c2149c9af09b609fa13ecae508a22d7422a427580aa181456d425f8746293c0a78a3684af119c49c4253898a01ac20f835e84571a4c13e41f595b2169c1bd808283a70c8457441a99e12276c7854189893e097a0aec6150f8a2a0a0a3c0cb04ea33c2090cd030a8503e655f84d70b5a388a030cad9083e018206bc4c7145e2b7415b819b00be0242069cadb143e1912064c89b11262212063c0c9018d032e16c8a63139e245408f409f932213f45ac83ee81332a5c42487a3047a2b942908ae10132066c04f80cb131e26944d18477040e28d42d18a3b011a193a050cee71cf217344528ef90141032e19080790f022baa050ce750f2a20bc1818f091e161c1c176877f0b01027e5728ad9016e0bba04cc849064201e43c08add145e2982048c14715b901e65708ae50a420c7c325832306721e8c1908a97080e028456d804f013e026404e822b05460aa405c8ad90222173c4c7869705861f9c1498add00da066c3dc8287012211fc55689e515c6142c03c885914ee070c019409187e2032c0488b3701a6035a06ccd3d01f102c656c87e70b4e057204fc09f152e0c8c19c87a3016e0c84572852109ea1104177853315b9027e04f832106320c8c19c8ae50a422a5c57080b10312395c203831f0c962ab41f8899109ea110447180a119e22b6c77c87a3013608f442480d90e0a35f47368d3d18fa2b6427d8ee7155a3a5c79e8adf0052386c0908ad910ae2b7c2d182250d9a2a4a090c1210fa6037c09387ab14d2351c78c85f71aa60ddc6ad85c3078e171c452870f0d8220c41818e8f1cf22afc2ba81a90549048658f84f702422b7c07e810902ba17a40e9412182421b4c549412190ae2a4c1b586cd0241074e3d289c0835314cc5278d051585062604f83230672101c18f864b15c202c455683f113222b942908a9709ea11044718adf0f4608f418c88490e7a0e243e480b915b2215c0d4859d0b4608944b786cd1186156c0b388f311f606240e941a981b22a645508b1f0351074e1f0823881f30a946a98a4e813f0c8c19c8407063e192c1908ae101622ab41f8899115ca148454b88e30f460c644248ae30712027c06c819b01f202bc2638a3e81f334f40508cf10fa6037c3d18ae3071231f409387ab15b6212418c832115c202c4572852106460ce454b88e3080e0c7c3258aad07e2264406c8d7d14d2351c7368ad915be1f2472c84f508823b9c74b8f3d00523be404d8f191c36087410285331a0a2b0c27180f900da16742d1861503a6066c16181f9098e28fa0e9c4630d0e25bc1bb87911aa6170c52783c7054a15d455f8e790b9a2294360883106063a3c5068751007503e642483190f462b840588ae50a420c8c19c8a9711c6101c18f864b155a0fc44c88ae30712036439e80b915be1f2454c8aa1163e06a2048c0f90196173c16187b903f2024426186de835313dc56c8adf0c2a0f3426e81f50d221924161857713821ee43cf882303a62bca06ccad915ba1f9c2d3815d0e5102be48080af08a102c65728521152e0c8c19c832109ea110450684ba81432a5c5708ae50a421e8c1918339047a11ec27a84410b0a0c8c19c8407063e192c1908ae106322b942908a9709ea11042298aad07e2264454c8849094e28bc56e8a0f144a28ac23d84670f461f1c36a882d0856028404c809d0456094c12780b915b2044430a86970b8a1532050c4670daa272c3e38ae50336131c11e80b115ca066c290809b01fe03f44028451105202843d687b114762b642ce8b2b1161028625780a103c203642af8ad901720a82058c3b30ebe28ec56c80b10b46095c11240b187661ec43d6815d0a6e08e405c81a90162157a2c2cadf04560f7c57180f70b0a1b2c2338a928b0b2b6458185850449173e56c81110c2a1a5c11145c585861ee2253c4f50882129a2e0c46708f516fe56f885712de089436681de8b432c0429f87688b23138c21389528b030f044dc8e8a8adf2b6463e87a105b51586531877d024d1576527877d074510de21b82f90ecd155e57284b508b10de62fb83788a9f2b8c53f85648a4f180c177448b925e1d043a443858aae2b6a187c41d0f55031e14680c702950a667738e59157e0e142e48429114a39ec3ca83c106062992058c0b109150a46290822d061d088608f8a4e825b206c4b18884817b354c2138d5b15f100a605e8aad0051049e0938a63139e24545614029825a35f457389bd18fa141426c854f122a2b9c09689bd18fa1584573812d137a2b642a78d050fce340c2938d7d18fa14141f681f3053229a405e8b0119de33c402787c715422a6450a802904b218a431286a315c61b542ae40298c6a))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c43942cd95ce2b945718381034a29541fc80b515b2085430282e703d5085657281b900ea12dc1ac8829099a1484506819b059a263c4228a2513d627a45158a2f042a12343e087cb117a22e457984db13b609044e6822f12ca204436682070c010b7630280b6859b263c1d0421593d615220d2c0b515b2069456d881b0be229fc3e386d5042a287c23b89c4834b2b8c5738ae507f22b6c50f86d50f8e29541c08291095e059c24a8123034a2a7c57284b70daa29541c08291099a1fec3b24255903227744e14209931e22c205ac0b515cd034e56b83f7116502d605a843515c902d605a82dd01a6095440d8a7f15ca12dc0cd8521141a0d642668457105218f403a8a0d033612dc40d82b701ba21141668209060e107c0358a2f116a10344f982410d4908261d088b113d208244bf42cd9322261c2d989a1059902d6198825516462b9425b819b0a42115c05a42dd84aa149c572425595ce2b6c50f80d310361b5453f82550882271212acadb0daa1f1c50f80d3103629fc57284b71632048c2aa805104aa0e0446a838d071621cc04a8763138e0a8212acadb143e1f1c36a812315ca12dc1ac882914fe2c6440d8a8f0a0608b40b3856705ba09543b184f08a072b941a342558246059c2b3823881a72b9457380d315c60fe43e4838104aa10d459181b9056e03745448a31073218fc28187eb0eb220fc556878b0a6218c43178a7a8a4f043457340d395b61f1c06943c1926217a4439818b11aa07ba098c1310dae1aaa134ce591cc20f0473a80fd04d10f0673c85cd114a396477c8e610b0a1e5473a870f06060f24535426180da02420d8ce7b0b9a2b8c3ca83030a263cf47738ae51062040c1308d3d0782293c53c842882eb25ac1b7413d83362a2a05bcae50bfe0b9c10d40b5856e14840cd81b9096e149c30180b5016e18440ba8802815f2ab40d8863b1075015e30d86a6806b14840cd8603162204f401a85ff00ae02ba331c0630b5a0b0c164465f80d216b22adc857160a216c53040a395ce028c285855a8cb7141c1c088450a5a15ac246c6ef116220a422242c18a76147c16041e995ca131456c841f05ee0b9c0cd848d060e07a40da8afa8cb32ab431087c91222135c16a4523801607cc2918d3d057519467038e1b09d22b0224ece0f11ad082645f88bd0412277a12ac49d04a905de36c888082eb086c1f1817702e9187e384875b0c3d112e30a8107089500f64d1803c8c8b02040d48af28093029c31c83c70091190e5178a608c771d7c1cf46399c3615d431146359c22388c0e6459589d216520d7cd69035e359a07fc0fd01fe13b2315cae3066e0c3a311c4e9157d187e49a821c8bc710743d5884a829f293c0a782da8b9f0c0c79e8a468b7f2ab43e58a0b0c71026e325809a8a9710f421f8078821b12dc21a810c86cf0d9c6ad41898f8e287c36a818889e30d2c2a544db8ec618321d9c44107d10c3e2f188d30f69072e2f1854e831308bc0e583b2821b06e40c4407595ca01b4290819b021a096430a861d0c362b6415b80750b3211dc1788af5096e27cc21a845685e301b4263872501210436572811d0f920b4c2e7875f0ec2262c178897909e2110421a8a7f141a2bd421988910ee61dbc576810d0b7d0bc627485cf0ec21d7c4c58f3d0f9204741698ae5033614846a98ef900da2b8c72c838107f20fa448f89391dce3c64220843d087e34f42338a0d0b322bd43828d7d098e28bc4518891114e34140488e1b056e2b6463e81db0b4614144b78d0d0ea220445318855138a22041878d4709b233c426d83ff14d2356c2e18ac312a60f1c5278575135e2afc70883830c3e2ab44b582f08c3f3a5c03c858508961e42278ca8909e118461ea89d480f301e43fb451195b6283c36a882d0a21173e3e4811d08c51646204833889c7138c06c45619a1a1582225c109089511ce6a9847286cf0e743be8a5285a7082c231419794a60b4a08ec06d05861c8408e820b09ae2b940cb83670382145e57384350a7e189a26bc06d05861c8408e875f0ec21eb4572819b0862145c0e18090861b2b64297848d04350476573811d0a7e04743e48845141a2c044e489f90c3a186c23b42ef85f6068450d411d823a13c457142e395c625e440e89950e5d04762cc8721058601b408e81b906ce2b9208ecae70b321c84161806d15ca047413884c70336024208ecee709ae35f45568e970f5e2a645508ef915ca28344228f1915ce0e042cc84e90b9e1c8468285051a1a158416187c900da0c3c26c85ad11d20b3c0cd82350a5a29a470d80910b86131c24b856b023a0ffc2c88a9715b219d42d186e708ee20a417782e30fed0476703899715de3cf45738881061a205c03b8b410aee047441a459183362aac20480168ad71f241a68591095e1794369834a89af283442287c913f226944d187bd0ad50c3670388811c1e206c4da8e231cb23c2c52d84d70b09005e00b80150f460c32264ca5b099118264ba88b910fd17f64b5884f05e1161e12c856a87cb283423b89f8853326bc14c407595b202d403a83e48a3b0c4c11687b885a7354c6ad80bd0b0e0b4a1b0c51d08420d8228bcadb141e1b5422988f91346145a23fc57508fd176e188892688e7294c23945d194a6138a26fcd5b09bd173e63f867d18f9137e52784de8b8b215c19a45ad83361314048459995b6) (q (ReplayFast.packedGroup 6 0x398226fc003162912464bc858f142a2114248834b110e08e226bc337124512be40d8a1f08e1129e5728ae315be2b9c56e8a2f0a1609c441e449d8c2a1f9c07d425f98ce097c52740fb8bee1a3c07d425f8dd60e8c12f810909a1126e69f8adf034e293c21389ae892f283c4ff44959c361652246cadd11062b62245cef90bb1051e17e814688ff116c3d5420984122b621c1c3830195117e78c8422822b0454525440b94fe206c205443793461db2214c4d306e5103677386fe88172b6c42a849b0fdd0dce150837287db3b9c18f43e18c6a0ede73680d30dba0c0c1828e61076d0f06220894c877b24b41f0408f95ca066c29084cd08ae023a1dbcee7063f39b477c8e75061a0c0c4d985d9063e0e7677c8ae51e223c4c7848f0b0e0e3bf423584a680c32b6406e806087071df459e437b8532094218fc2cd063d0dce14c82d68093049c3be804886cb18842c043618b8e1b7445285ce863f0b5c2118298863b386c27485c2861f20c42eb430d9cf63a42178ce790b950b9e2da85b883e70fb40f9400b801607ca168c5b503e50b3679e84e085433cf420542999e7a0ef213ac3c115c507d60fa8adc84df198c56e42698c2e17f2129c62109f90586495848a8217042c0b040578ec2015a01ac03515c108c61878ae2845f14ec1b042158fae15da041c08315b1083e1bd8ae283ff16b456e41fd8632094a0f4c61d106d078631d8ae0836310dc572415d82ba2b820bcc23102f102d605a836481a711fc31c40b581960e72054c31d15b5028654c87cb1422154a03aca2f133100967408e83007624fc012404985a2298a01ac7c70a9100b650389a880532b9401480490be2185405480490c2a02d45738599005217c4016854115ca066c29087c910ae263c2ad8075113e168c01a826e8093211405a8ae715b22b940148599005a150402482b7033614842f587c901421d84469861b00ae118c3a780b9121e135c4898273074222c4515853c814329841f282f1122100b601480a10be200b457286150153215c42d8074814300b45738ad901ba06c203ac5eb0f9229fc573896f044a118c36682fb05861472016c0b515ce01d44888a0d005202a401480b513ca2b9c2838381080601d4488881b141a2b940cd8a7f0b3202840168441134a11dc36d80f501a500b64cd8af5098e00b2054cad90be2171423b86cd13f202a457a40a18052279457383810806286457280a083632124283884f121501260d2860515ca2b64024830c815f0b0c1ea404981ba0122054c9e71325028618f81e0810f0f1c2e44049887e07a201ac12b0c9e0232014c0b50052188432c80ae80532b9c571838108062b942cc802901ba0384071825915b2012426280a910a206940da803505860b22024c02901ba2b640438ae315ca263c024844111d22b9c1c0878115322a8403a8a8f0cb501264d180488053021c2208ae715c60e042018029122e0d5c1a783f2805300a40d88087134601262dd8b048053021c22080b515c62b944748d3d0b6a16646be8d531c3606c479e89a513463a5c72c8ef90e0a3c6463f850501be07cc0fe81b1005239b47738087088202d45718ae511d234f463f850501be2b6415b85991afa066c6a98e1b1e7a26944d18e971cb23be43828f19108a13a432185c31a0a0f1c6868a630f56351c53487bd009221141ca858f0fea0bc4137404999e22b0c2718a4f0142388c70889af1ace35a40d789ad0e0201220fece07108a13a417286430b8634141e38d0d14c61eac6a38a690ca21ef40fe8cf11586138c5278e0f11ae398473d87950b9a117c214880f135e359c6b487010f3a1c3c773882e83fb1fd4164885b09ae20da024c79d13721c3c02441b1810e11045738ae307022b943c08a99154202a44f389ef11d201d42968a8f0dde15aa0d2cae5087a0b9a043c087015202d450684ba81532b9c57187810349028672c8639014239842748a5a810f02d457380870a82283442289f8810f021c67887d307da386c74b80b515ce2b8c1c084031cb22b942cc87051e3213a44228af5098e28bc682828b083a07cc03a8521033635f40168ad918fa263c5618a5309d629a417585c3078e354c23986390152191c46c8457091a34f445b8a4f164e26bc70883831e7a3b9c73682688153354c05a8ae70b3235f4572819b0a422b8c1c087051e321b140548e1b0aea396431c8ae50a4213a474b8ae307023be479e83e703c23b9c69e8e07149e383c26f88d71e123c2c3838e6108d21dfc4ee8b27137206c20f0c38108060c8c2a581ea805b2b940cd8521056e0e2450c8091015200b430185ff059d06c60d882988313131c0ff4087816a114c5508a99141e1b543e38ae715c60e042018ae50b32211429984970982131c03a8103010e2b940cd8ae3070214b412b8647087a08dc3628603036a00b40fe820d0aed021e11789c5103a204410a8087031212bc1db858d03c21c2c3aa802506e6260c10742158f6218dc4b741a587022ab43518ae501c6191c17381ea81e3381c24e40b5816a14fc57340b5816a2b9421a8ae6816b0b3405a8ad915ca12dc50681a504ea2b9c1ac84cd05ce20a45738603068601d440d85f114fe2a2428b8873047e0a844c580f1101a18a42bf8762834b02d456c898f034a2b9425b8a0d059a206c53f8ae7099a211403a848d042a18f41a5820b07f2) (ReplayFast.packedGroup 6 0x21144fe84c7008e2b9456e819b027a0adc2a8806501210a7628380388077183411c88171661009e14e853f0252009c70d84e9053a35f47038c6705fa2b746828383083a07cc17285c3078639641e38ae315c214fc01d8b170e0a06bc01c82db06ca3a5c78c8ee70e0e2b9477c8d5308fe29a43288125114a175416682510532108c78889b3060606dc73080f112a611cc6ad811f1a8e33c469e8453088223a21e1c03b00722b84123c50714fe1b4c5728247086623a201dc03915c20a7456e82db00750d960f0836485b71f2430e8911023a186201dc0271c3613a414e8d7d1c0e319c17e8add1a0a0e0c20e81f305ca170c01c8ae10a7e211450682cb0076201c53f881b07ee1caa01dce59078e16643828ef915ca141c7738f1906ca3a5c01d853f108a283422089f8807723a469e8d470f5629a43288125114a0f0c07e8109089600ec268883518fe354c16d855d1cda138c4d786dd01e2203c1818e610a790f0e29f8a0d108a0b2c1a58881102225bc0ab42cb934a27e214ec0390a0e0a740428ae4853b211401c8507141a2b9429083b313f1091e50688450f9225e442b880710361a2c17d83f712de24141e140278a9200e457088070f9225e41238adb0b1e009c56d858f0d9228541658224848f2b9401c8ae10a42152440d88070f9225e42f58325053a14fc16a830715b218542f88246853b141c3e485eb123e0ecc30782fb1435091e40d8a7f12f217ac50682470a3a271434e86cd066e262c48488dd0b060c42123c58b053a091a2a4c54915c60e0429f834715c915262a48ae08aa317fc54445498072154401c85490b31154656e82d5807a28343e484810c3a24444298a610e3e0b52240c7c912de12042a889550c362694462871914bd152601c8ae50a922b6409483068a9318543e4854905aa1d7c3b0811d131624441f2453d8b560e763e88a730bb20b34128829908463b9c1ce40398072150429e853f141a21144fc8ae312f2206c220851d15ca17844698a3c8a97214c4fc453d95be142c50680390a8214fc25d8ae515be110441e41cf8b562bfa0dbca950619049673682f0807314f4571897910362b942a9853d1cae152c2748e1b1c0e319c17e8d3f04be037c57184af19e2032c3d585bd0b860f1c27d8adf1a8e2b8457280bd0ca217246a98d5b13ca3a5c506881b12f20f5c2c98039033606dc09c88450a42109c09283171cda35f436e8953060603c41828e61039e0e2c04a8f1907d9049629e8e570a9613a470d8e0718ce0bf469f825f01be2b8c2578cf101961eac2de85c3078e13ec56f8d4715c22b9405e86510b92354c6ad89e51d2e21144bc881b084e283456c8c7d0f420e8c2a280f11cc22ad41818305039e3b9c1c7812508ce257478c831e8a9714f4571897910362b942a58553888214742e983430235039e07380e90bfd152e422853d15c62b9456f8979103628340e7838f024a119c4ae80c913f914f65728adf123d073e571881b141a24e4233869d039e292227ec19f15990dbe571893109f905ce0b9836e8a4f1cd454841cf95c625e440d8a0d0d16221419b81cf1056123a28ec97913462694112850393161fc20dbcadf15b6140c57083930d9606dc571850b15ca14fc2a0883d0882114a281cadb15be2b9457083930d96247c0db8ae289fb179c24744f186561daa259c4d715c5129e09c859089232ab4129438794262a6425d419198ce31f40e2855c80df064403740b59a7e33bc05a8adf084e254a165c84d070d01be03781f884bf037c0f941dd89d22afa0c1cc6703050716633856e822f00e457040fb869626da01ccae715ba00e4580853f025100e601c84a718ce0bf469f80df028e1eac0f98e070b7a386c27485c3103625e456e821315ce351c56f80bd045a265c5778ae5123e3b9c72b86511cda03ec21a83430ba610640d68a0d0bc20f5c2c5833708ee1a7207dc4fb12f23c640238a2f13ca283442288d31df23a5c08b80fa8253211432140fb8cf60d82023ca2f04261b8201ccadf15ca129c57380fb0a7e08b40428add00722b6c3e781c7086a0d0c290857908ce0db426b4039894e2b945738adf045a03ec29f843506860214290857908ce236c21c849f15ce14fc290822d086a15e4284846706860cfc1a3808515ba28bc4f2832107160e344af8517097e06fc0238039095a12cc40e86b9126204a40b2874303b904a6399857d0ae62b64161819d0a5e0b2c0948af081f72b7407d8b01108a190a07dcadf15ca129c56e8ae70a4208b41ef8e6d09223be45738adf045a2b9429083df1cae34fc63381471a8e354c6ad842705fa037c3d580bd01f633c427886391afa254a07dc4a709f6319c17e8d3f01be051c3d581f315be351c05e82eb063a2b9c11689e515ca14841ef8e57078e171c77c8ee71d2e2b745178f191aa6356c2138d03023e03ec6818c67023e2b9c56f822d094e2794572852107be395c74b8f191a7e051c6a38d531ab6109c17e80df0f5602f427d8e1b034e293c2a283b70c6a35f44d740fb86c218e42a2825f18fe21142d386150fce263c07d81c489232b6c3e7836d092113c663382fd1a7e037c0a387ab03e62b7c6a380bd05d60c74573822d094e2794572852107be395c1e38ee71d2e2b7478c84fb06c21c1c248ca2f1036211451f86a911aa12420c1cad918fa1e840c144e18c6a))) (q (ReplayFast.packedGroup 6 0x39c4d040db95ce2b94012812b029e2ab420f8319060e2b8c56f822d028e059c08d8343134210f421f80e901b5059e571897882372b9457185330882174c023881b0235053e571814f14fe17ac3e4841f004a0c64572830715ce04ac290816702e62b8c53f85eb0c4216fc2b1822905920fac5138a6082e7215c321885b057e12044308587141628144d083eb0e59059e3e4802506322b9c57284350636257c2f68ab10a61053e56f8ae515ce08b40128307025604a40a3c31b12be0d1a095cae70a7e15045728129060d049677c8ab506060e747368e7482172b8c56d81c70f9e149c26b403b8fae00ea07dc84501f504267848f0b0e0e277458a40b59a7e2b7463382fd1a0a0e0c6a38c7d038a02d207ac8570d0503c650784ba8123354c0e88227029e26ba03bcadb0fae232201ccf091e161c1c01c89dd09bd0126024814680e33c2478581a708d22774593849480771ce42c48b34804f17ac36a882d09f22cea012cae1004a04ac57382d5004a319c17e8ae70a7e3be456e8d05070601c2012cae718ce00940958ae10f923be40488027007633c40658070804f2b9c5728435004e04ac5708025045a082c3e48507141a0e0429680f500ee1c9a048cef9004e2b9c63382fd004a2b840958add1a0a0e0c0488071804e082c095807115c20e7c74b8f1909d2386c6be8e0718ce0bf41168d3d04be0b942e18025035e178c4cb8aef1dce091c3838e590ca2049445285d5062e3c444d98303036e39845a080f081232b9421a822d0f92082c2838a0d070214b407a872700ef11dc30e87a68077163c50a810a804b04ac283802515ce2b945178271070200ec5708027045a211409587c904160b540238533141a14b430d85df0de205da01dcae10702009c10b8ad90256084c0ba8a2f168608b442287c9041618fc29f8a1909fe26042338a0d162609a40b385e50c361b341328a430f7a0f64326402595c204ac2cc812b0a0e2b740b98f1900e213a470d802715ce35f47038c6705fa08b469e825f05ca170c682838301be1eac425899715de211477c8ae10256082c7738a0d05de39643288125004a2c0416d82cb02ea00ec74b8cf100ee22940788e61036e0c0c4d9829d0916073c18b880f1e223c2478589dd103e2c9c4d78d530441009603884e91c36009c5738d7d1c0e319c17e822d1a7a097c17285c315ba34141c180df0f56212c4cb8aef15c20bbc72c8651024a2834773838102e63c6409587c9079208dc422820b01222ab45508a991d2e22940848ae515ba066c77c8215041a009421e8271036a0622012c58f0c120094296821f035619147368360821301dc0788e61063d02460388add18ce0bf46828383004e2b9c1168d3d01be1eac4258ae105de39643288a0d02e63c6409584e91c3635f4703825f05ca170c4cb8aef108a082c165803b00ee03c473080910882152c0ba8e970211024603884e91c36009c5738d7d1c0e319c17e822d1a7a097c17285c315ba34141c180df0f56212c4cb8aef15c20bbc72c8651024a3b9c03b80f11cc206dc170838102e63c6429680911d2e0c7a048c12b15c21f24013820b0c4202442a14173804e2b8409587c915ce2b741e48ae503362d0c03888450c7e166456e829b10522b9425b84350a7e06e42798a210a0e0e040fb896500da09041a5817304110f2616182b7120e0b4a1b2c845117628943774175955a0d920b9c17502e50f0e53f81a085ab2c0429f82d484432b746828220874b0f243e84175908605d2192cadd15ca197c05b42ef8256201c3e485eb12f2009c105881b064a0bba038c071103604ac53f8ae715c2201c3e485eb12f2009c1058325045a06844618a1a85df29fc17743738b1e1f5c50a810a80e301c4095837315c20e9458082d4874b04ac570859915ba009c1058ae102561f241b98b01074a2b7457281ff00d22b9c0d28602874b0adc483856c86e704ac571802704160dcc5738237046a0e7c4778b2501d214bc1c086f507ea2b942ff8613074a28c21b9cae106e604ac3e4802704161aec56c437395c204ac2cc8373060e2b921b9c02702562b845738ad90f92082c30a846305862b9411a823715ba07fc03480b680e304ac5708ae715c6009c1c0853f0656199c1b9841f133e01c4105839e80e30f3c03880e907c609a21b9c12b15c21f24013820b15c62b9c29f866708c60b0c56c87e7046e08d45728add034a12a2134c12b15c21f24013820b0f4e14fc1c08531045a27d44f1865d1462119c39380910e8d078657081e1155a09a214eca730bb20a7418bc2cd08460dcc580837a816b115438280b4853b103478942218e0a0882095c02715be08b45734109836e0494181830507d900ee01e843a804f009c57340399e12101422483d4804f00e428380270a8200ec0958108807700e428380270a8200ec084412b95ca110421a853282132a24572403b88822b7401c8507070200ec57087c9004e15045068ae5123e095c5ae87510e4e25bc11d85bb0336154418b8ad8812303f4084866e807700e428383810076009c2a0834715c900ee14e8381004e150401d84410d3100ee01c802715c20a742cc83810a820f0c57a853315ca131c56e852104ae066c0488845141a00e457085990896263c01d86910b3a04ac046409195b20adc0488065027a15421e1ca0d0b32150430a861b15b2) (q (ReplayFast.packedGroup 6 0xb5a0a7c8a50606053a0aac303039e0552095c5d5149604aa0adc84f13f104ae07881b70255055e4d980fa82ab29cc2ec80f104a2054e14c840d023104ae181812b04a1054641980fa829f26cc187811301f60dea0a3c00715b2104a0a1cad5024904ae4d980fb0531049673a830d060626cc24580f105ae0a6407d81190e1e0e9437f411f85aa2b8208dc1210a0a158208ccf1308bd045e78984d282273c4415040fb9e22117a07cce11095503c678c82cc81d312e417840e7878e0bc206dcaef0b91034625c85c8819f294c2754079880e01e2065c3c315bd02f60c88182815310d41e040a3898608ba04bc2eb063901f6136831c80df1e8c55d401784ae1442003cae715ca148400b8a2f15c201f40378007004a0e0404b8aad163a2aec54b8a3e812f001c5738ae5004a025c570839f07f229da04bcb1d15762124321403f95c22ab4129839f14ee10d4547401795c201bc0038ae715ca009456e8017155a2aec191813d152e154200bc07d007e2b9456e8ae7027a0094003807d00de10242a8820b0c060e7c00b403f95c2001c5738ae5004a2b6c03b803f0ec20fe4280403f807e105c30d8b1d0a0101f60038ae70702001c572806f15be2b9c285822d127101be573807d00de0b54570408b8a7e2b842a088f908a6268c0ab87bd0ec225bc1648431023a07a203ecadd15ce15040378ae10a7e283442282db007a0b2c15f815680df2b9c2a08adf00de08b4003850b15ca0094517838115c20e441488441087a10fc4fb8a7d092e212456d83ff01460c24204811680df01bc56d8adf15ce15040038ae50a7e283c25d844111d101be56e8ae515be001c0128409014501ae46689a0809b3be47778efd1e2616bc214403b962e03ea003c00715c100ce38780fd0cf5001e2838adf15ca2b9c01982b7045a1ee414382891cda354c63382fd1a7e037c2138a6d04be14840cd8273160e226409e80071c362b8c27d8e571df200944f288571d2e00ec507806b0a8214ec29f853511f2114c6be843b1e321ef453482eb063a3b9c1e385c7114a01bc220802515ce14d429d828316b22b940cd84090272110c3d182b502b20814026805f01ae022c1df81530226046442d817d029a2222037ccef0196351c6ad895301a61b7418189b3073a176473a83171cc23c4431a84610e1e126c0aa807c80d70094573800700662b9409e850715be14841168899056e1ee457189e51d2e0a2473689191aa6319c17e8d3f01be109c536825f1c3613ec72b8ef900d633bc0658d471ab602f4175831d078e171c03784351dce3c646be895301a60edc31a836109361c1c387846500f901be0198ae50a0e2b7c7368ae309f6395c0038d5318ce0bf469f80df084e29b412f802515ce148409e89e5045a22640cd8b07056e1ee401d806b19de032c6a380bd05d60c741e385c7141e1f3c74b8857051209cc05c8e1b0ba60d0c46d82cf027e0e2c124806f1aa6319c17e80df084e29b467780cb1a8e02f45728ae70a4208b448c813d0476025c3058f18812f319c67780cb1a8e356c3e78b39081e1b4463f8465074635f42a289af07c101be0378097134a05c4091815b139615540d1887b066e07ec55b40978f9e2b8c3de82250bc22522037c7cf15c601bc46d8a0f15c6269436580971396179c43d4097941e2b8c4d286cb031e048c0ad8555030e0cdc0fd856880fb099c174406f8f7a01f2035c409094e251201dc28715ca066c56d810d081205ac09c84a70bfe086c3d182b502b20814026805f0076150429d82830116054406884b102520fea01dcadb027208b43134033800e045c283400781b62b9c5728ae3004a001c26282b700d607f404b806f012e00cc06d800715ca2b9c0cd841f004a0c6457185eb15b61f3c2908a0f00ee29fc36a80e900760db43ff83370626158c4b780e701e1025e0198ae301b62b6c0038ae5098a00940fe8ae7056e066c20f83190f9e148456f822d123222641158273012e279400180b91052039c0548ae315b61f3c1b68337124e223c44b89b681530864054403395c6036c0038ae5098a01ac01281fd15ce0adc019806f15c617ac5738adb0f9e03a45738ae5162202e402b8adb141e01dc1c284770e2e1682019cae70a6a150457180db15b6001c02a8ae5098a01ac01281fd05820adc0cd841f06321f3c2908adf045a246444c822b160e09cc50787ff012e215c47c8453000602e41438829087611042e984cd00662b6c47c88570f7a1f3c1b6864307760cdc44b85da806707e410c8033019e2c240a187cd06c608044dd831112661592037c19b03f217ac56d87cf0a42283c36a80e9070a0f540378b08800f141c00340e9841608b426a400795ca2b9c56f822d01b62b74003841f004a0c6457180e901ce03e40b3811a81f32b8c57284350ba6042a074cae313c9001e573853f0a822b7406d8adb0f9e2b8c50788ed038e0cdc00385eb00ee120446780f0800f036c56d87cf15ce14fc5078add11da150457180e91d2e395c6338cef0196146c17e841d0f56340c08f819703e60bac6a98a531ab635f406c80a7078e0f1463f8f1909f62b942908adf1a7e08b42138919051e1194708800701f23b9c0e685c9114a398409240f19026153a074cae70a8214fc5718967119a036c56d87cf15ca283c47681c71482174c22080f081b7141c06d40e78686) (ReplayFast.packedGroup 6 0x236456f8ae107f2051a017cae7002e14fc0038ad915c22b8c5728ae7002e10d42908025005e2b740868adb081e015c46a831103920bea02bcae5002e2b9c21a8ae3000e2b645708025005e2b740868adb141e174c46d858f017500be5728ae7002e10d40038ad915c22b8c2e98615004a1f9c51782170686236c4c7849d089a00bc08681f4809328bc49e4039866e1d140b04017800e2b645708017131e0f2c2fc8046805f2b6c5078170802f02d42838c67000e2b643d08c7d00920bf46be84d9083a1eac5348add1aa634140e2817315ce005c1168d3d017a0a9405380b515c21f2430a82d3023a1fb4105815d02b63a5c5728ef9004e386c2ba8057005e001c56c8ae7045a082c3e485eb10ae09744038334805f396401780d30a82022c6788ee701d222942748a4b007206dc0388154805f056c57080b5002e009c70d8c6705fa001c56c87a118fa012420e87ab1afa29a456e8d531a0a07140b98ae7045a34f405e82a51cb2034c5728ee70aea263c26c80a70f921854169811d1d2e3be407488a500ba1c140178f091e161c1c084846b08d226e400180ff012239b40a9405d95ce056c773800715b22b8405a8017131e319c3d08c7d00920bf46be84d9083a1eac5348add1aa634140e28173045a34f405e82a5014e1f2430a82d3023a3a5c77c8adb19de283c36a82930246042402e4057800e2b644c78e1b0f92185452689af035e11f4225884506ca19a41b5402f80ba17544d780f11ace35a40d782d70f3a13b40a84027804a2b9c54b8add0f920f2411b8235000e2b6430a8ae5033605d405b854100d200bc1594017816a141c0038ad915c2185401382c3016a1f2430c8ae515ce056c1c08ee7000e2b645708615004e0b0c4c7868703b61e4405a8add18ce1e8463e804905fa35f426c841d0f5629a46a98d05038a05cc00b870501b2029c74b819b0a423be401283df0766170469e80bd10ee015c07c806315ca293470d84c50b6e28341ab816a80c7132402e8e5909f6034445285d501e20b5c14c80fb13660c0c73686dc80af09fc4d78cf1105a20d201cc4c9149603a40db814e804f02d4283800715b22b9c05a802715c2185401c8857100e2ca201ccadd000e2b6457380b5004e2b8430a85411cb200e408e82c88073056c74b8ae515ce009c7738c67000e31f456c87a115ba354c68281c502e635f400b870501b20bf4024841d0f5629a405a808b19e209fc07c862309b2029c0128ae10c2a066c290827b07aa150401c8e1b149a03a4452898f1df20234348868f02120ddc095403995ca2b740cd8521098a0c640ff826f00d20d7404785ff12962a1a013c0b50a0e319c17e800715b21e8463e8049083a1eac6be8a6915ba354c68281c502e6005c38280d9004e33c413f898f15ce2b9458880b909b2029c05a8ae10c2a056c74b85211df200941c083ff07d20f7c773843f007205dc70d8a4d00ba396402b885705f6201c112405d81f2188c07488a50baa03c416b829901f626cc18181b709d2292a013cae715ca2b7458880b90336148413d80b515c2001c56c817d0306319c0038c7d15b21e8456e8d531a0a07140b98d7d002e1c1406c82fd009210743d58a69004a2b9c0ad8ae10c2a02d43e48a0f0daa017470d857515ca14840cd827b162202e40be8d3d017a263c1ea84d9014e3a5c77c838107d20ecc2e08ee7007220b40138e590c46018c7408e83052e25047368b2706ee039c4d788a50285018e04388a50baa03c416b829901f626cc1818e6d0db9017656e8ae503fe01a4262819b0a4209ec1ea8063011e10fc19c85ff08820c64588805d0b8205dc1aa89cb085a201413e401795c202d43e4800715b218545738ae515b601dc0c382c308c618643af876108ee263c07a868715c60e0400b418795b602d45708ae515ba066c5738521000e2b6413d8b110172022c0be818315b61b543e48381076617044b4801683072b8c02b82fb01e905f6127891f027e2b8c2208057156603d205acc67000e2b643d08c7d00920bf46be84d9083a1eac5348ae10c2a056c74b8d0515ce354c77c8adf1a7e02d421380bd014e26bc07c817d15c6395c27d8ee703060b0c0c38541131e188c0ed8687010e1e4445285d501e2094414c80fb13660c0c73686dc830f2b9c0038ad902b63a5c56f87a11afa02d46338c7d00920bf426c841d0f5629a40538d531a0a34fc05e8427135e03e40be8ae31cae3b9c0c182c309f62b8430a8ef9131e188c0ed8687010e1e4445285d501e20b5c14c80fb13660c0c73686dc83072b9456e84fb045a066c2908ef904f60f5414484e904ce2afc3878087114a175407881831cda1b720c1c303136603ec14c82d70a8209420becae715be05f42a08ae511d2110450684ba82fb2b7c5728ae7045a247a01ccadd03363c2401c844704c105de5728add03361484192894b0d6500be017897c82b7001c56c815b0b7607820bac7c915ba08d411b88cb07920c9456d415b800e2b6456f8ae115ce05d42a08ae5045a185c4c483d113ca2b8c2858391088228340ad417595ca2b7c0038ad915ce185c290898915c22ab442c83d110820f9c571417380920d9a0b8cadb02ca0ec411c41179e1a045a0b5c4db04f903a673680e882a3292c14c81b702a1059e049815381f22afc36e8303060a29345258e750fa229cc2ec80f102a6)))) (q (q (ReplayFast.packedGroup 6 0x15e4284819b0562001c0a384070086050c44c87ff01460374122824b0506012c22b80c709620a5402c8af1017e052a021c16b00522b7c5728ae11afa08b41a185210af2386c2338ee71512395c0cd80071df2354c69f842705ce13ec7368c7d0a0a037c2778a69012e024c56c898f18fa395c27d8e6d13ca18540aa88db1d2e2294019810913660c0c36e80d312a61ac4093811b008633c46828a0f093a26fc0b280830da2193c385403395b21c1c0d4808113c21f943f680af15e625cc019416b80522b7c1168ae1058a00320b3c00701c208ca078c1ed000d01260248adc814325dc05040e781ce03c20a9c96305510166210805880f3061c003401582a62b9a009c013002a0e3403c406b80d62b9a006c00d000d0586199816682af2bf4003415594161f5204cc099000d051e1168518827f191c0034139871e2b9a099c2f513c9045602b88d1030503a615685d5157e03c436e80e90606055c14c40fb9df22b9472b8ae31dce26cc2ec80f101d20a6407d81191e123c2c38386ff08d604540c141098baa03c407d80e7853203a205ac02902722b7a058c38f15cd02567738091830603fa045cd0515ba00a425e40859a0a2b740148d3f057500ae49883370ec6090c236400d95ce14fc0458091010a0c840158add12c20e2c0148adf02e600345728435096e1c741a2809515ca2b8431981810725025610d8095021e181c036821103360b0c09283cc81172b9c29f834715c90216573802b15ba0434572402b95ce14fc570813f0266119c0488ae501162b6c0b0810d001a0214571814703a60e3c1c58845145e1aa425f802b103a02c4573853f15c2022c56d8161027e04cc233809115ca02140a381d3071e2b8c006838b097e00ac06e895f009e127c0df833d0bf62b7c17140b18556096c4388419066e13f40aa408b95ca2b9c29f813f012204cc2338ae101620584086800d010a2b8c0a380dd03a60e3c1c5895f108a28bc50a86a9097e02d457081610a7e16940df833d047e10e456f8857011502d65718ae508ce22a4155825b104621a420c86fb02ca055419b40b195ca2b9c29f813f012204cc2338ae1021205ac0598845145e151c05a8b1d123e0e0405880e6816b28bc5718343016905ae09f8ae715ca14fc56f868515c60d0c09f813315ce2b7c29f868515c2119c085415595ca119c15582030ae621a40c289c2828f2b8c573810d15c214fc56c87e70b4e0d0c0b180d08213119c573853f15c205f40ae8adf0d0a2b8c466896308ea05540b58a9b1546051c08440b5816602d209fcae7086a2b92099c13f15ce14845724091931e10bc048411195ce1484116827109ea0e2c4748ae311aa206c09f84670476169424c88e5126e189c0cc8adb116e21b422186fb026501fe052807f0221016620d8058830f004416e409b8136086a0c1ce6d09f60b1a061c0c3076904de4c8898709cd0046014819515bd003e0078011066604da0bec03f000d05de197833882eb081c4928224801b001c006801301c20cf20b9cae70a7e05cc0148adf15ca10d429081c882e72b9c570815d07022b8c556847482e32b6428c898c82572b9c116812b0af105ae571892d099d05a60b08ae080a301440888657155d05860b08ae680032ab40004167837a038c3a641618922001c01f8adf045a14fc1a38ae4825b044434b410f81c6016a000c00108e901ce57189330d71007e00d801f004201ca000cae112ae2834096894f11ba043c40d89590c5a18bc56c847714f62b740148adf02c2222c5728001073608fc573853f0a420ce421a81c882c3255c4a788dd021e2564317847708b90576570862082031104080415b895e0a2a0aac4670a1616c40b486e28187030c1074153871e23343594025831a00920a6c9a302990496572852108ae04920a8c0b90a4209ca0a7cae30f9e1b4439a870b1036198432b81ac828f1f0c215414592e20dd20a1c5211231031e146841b018d002629f84210a3e0022014c029000d016e19981c100b5050606e8144805300a4570412b84921ffa07fc9b301fd04960ac82768247208c017411d8a7e242c31f8084822f2b6c2c683ac807f2b840148add007e2ab40944113942a01da01fcae100522b74572853f007d03fe08986ff01fd042640d88cd1086261c35f896d07720d0449581611452285c12689d90a8d041e56c8add0b36267434d40ff822e0a64074c2d716020942037cae708220e2450c806f152e10fc54440d995b22b7451789ef134a268c10380d881cf0c2c58e8a5c81b32b7456c87e7091903464228add145e122451940bd95ba28bc1ad83570d6a07c205dc3790ec502d62ee8088812326444c38424804f395c53482eb063a024c31c86dd06060c1452789af1dce009a047cae30bd224c4247408d95ca1c0c2ab81930be5022e1968224804f395c534863915c6005c092810701fa0504013407795b6163439c86c300e32b6c2c6855880d32b741b9406389f62ad2005c45b0015017608d845a80af174406c404181f2188a01ac2c303fd00be56c898f03e9009e70d809709d2059a012c04115b9005e70d84e0800f005c573853f000e2b6400b8ae715ca10d402b8ae10c2a148456e8921105200bc01283ff07020c8446c810d15be2b6c3eb8ab108c600d41d48085023a27ac4fa83f5004e1e0a02bc02f15ca2b9c00b84350a42) (q (ReplayFast.packedGroup 6 0x1c421582a70f35006e00d8adb0482011c01d401b808e001c00d8ad915ce023c56f80a5054601a44bc82850f2e08b400f89331552098c233881b091e269420c865711a60d7a047cae700362b64003850702fa03740148add002e1a8c08f401b80362b9a012ce571cda254c0ee80ca8037001c00d8025008e206c506824114fe01bc03a402595be0a8c00f401b811e142c283804715ca206c285822d050a001c15180a500362a645508b0108ce0904131878d0882279c4d289a302f6271c1a18627040e08ec23b80730d7217e4250892f12560094019809e804b2b743f3853901b21d04012408f95be011c2338241141a206c0378075808e17c44c5802915ba215c02480c70696081c2cb86a100e901fe023800707562a24351861301c6180a037c75f15ee251a00dc467008e2b9400d8007019e02941518285045a01bc05180b1119e234c506881b04c61e3422089a508ee05ec4e3820713160d4c11d8597098e277c22c84cd10522b7450082f9013501be2338007014a0a8c142822d0a16027c0238ae5103608b4142800705460294290804f080e01a4047806f04b22b94506822d050a14841cb8add033602ac13b822280df01fc07689790c2a2b7413181ad00de053427240cf81462b7a065c70d0dba0c0c07d40a3805200f456e409f808e206c076897904c606b42f0851c811f194c32481ac81130ce40b3821a80df029403f812d08022b7200fcadf045a007a034c007009e0a8c203814080cb13ec54e405f99de1f4c56d811b167a31fc55c861e807b2b8442886290c4a011c01e8a7f08ee2a9c4d34031816a066c56c801715be08b429085790a120b3c06e80a3067201943ec83d3006205c40a4869e80bb26444c7800995b20adc00b8adf045a037402e82bd0011017657288e1086a257429084b7033620842848457029204ec02f8065044e05e428b40579052248200bc01700ae14fc57340578052005c580812915b9005e0148add002e28bc5708ae715ca09c442286a900de2b8c05081290a6629fc40d8857134a2a8402b8ae100522b740948aa1141a2b8c40d8a7f014228bc36989c30406274c0c685a501ea027c37040578c56031c2d287df14660d342f485dd011e02c443686410a422a3c3d481c904c901360148d030a45005e422802915ba2b8400b8ad90fce169c0378ae3131e1ca42fb8a2f0a2a11e41d3816f02fe264a00bcae715c2005c56d87c700522b74059806f15c621143548337009a02c4205881b039501360378ae3002e2b6c026802915ba21143548ae10f8e02cc538862b0815013621a8ae4802f01bc72b8ae31afa2b840148d0315ba032c5738e6d09f602240d786eb009231fc090800b15ca3be421a804d033a06347858d5308fe1b6c53480971a7a024c35889530c721b7418185130baa3b9c07f8183002e26bc527811c809b2b9c572843501de00a456e8089145e001c0378ae3009a2b9c077838b12be2b840148add011228bc0378ae3001a082c1168603037e20042b987c9033e077a026c04d1a7a20f421c84670672206c506816109fa2b2a026cae100522b74703806f1cae39b457184fb1a06012463f8121001635f4375805d00d2033c534809701263be40d780cb09d2386c02b86390dba0c0c289870d1496060c53985d9009a0c042d4880f135e354c527411d95860dcc67840f595c200a456e87e30e7e0aba048c8a50606292c2ea809080d300a468180690a5103be0448ae700de2b8c5708ae5086a14845478a710392068204fc371046102260378ae300522b7457388450d520cdc517800702fa037407a80b114fe1434439862b146602242d2809f01de29ea07acae515ce01bc571802915ba21143548337145e001c0be83470c7e04dc50c86c7082a17a40c540d995c608e419b88150d71034e0ba8ad880df01bc57340cb82d23a5a037c02915ba034c0378b01025101be0698ae100522b74299812901b2034c023802915ba28bc5708ae504e205f41c08a8f11d214cc4d2881b14fe001c03780cb0e56084c1fb40d995b2263c06c40d380522b74517802915ba05f40038ae5023a037456c85a715c21f9c069853f07020bcc1cc88651322048c1d040d382fa001c12c811d15c9031e0148add145e1b82061cd5308f502fe4d38ad8808f211457180bf160228340238add00522b7c4fc844111d22b9205fcae715c60e040238add00522b7c2858ae5045a24e2023c0c7008e030c105800701ba2b642094047818e082c57380c302fa00a405f8ae315c228341c080070806242c35983f1109226441ee8a2f0a662b9413880d91686072403787c9008e177c13286f107b22202063cae7017e2b8c5728a2f04e22a22061c0bf15ce2b8c1c08adf0a16030c573822d15bd030e49c8ae4817f2c0409440af91fa0422055c2c30f71020655684750101020e2208ae50a42066c0e1845681032b9c0be8adf15c602ac28583810806030a020ca0d13f100ce570800715ca00a456f822d0a4215e402182f70336245c1ab834f034a05ac2338ee71512395c1a182cf1df2354c69f842705ce13ec736838d080e01e46be8adb19de1f4c06f84ef14d20bac0998ad918fa263c09386b112a6029c049803315a62b62019ce9707de2294325823f02aa236c07a80330cd617e408483cb136634141818ac30dba0a3c020404380522b7c1168ae50a42) (ReplayFast.packedGroup 6 0xdfc571802915ba05f45728521086a002429f8ae1000e257c0de80c503d600440508ad9036220743f3859b033a10642bd8037145a00e2015c11315b50086233802915ba2b9421a80090a7e2b84059895f037a07ac00882f9103a155c506863c8033119c2ee8ae300522b740be8ae5086a0cac004853f15c2001c4bd802d15b21f9c00c895f03762a3c0f787f70d6e096417c89e313d627c408384db0aad00660148add15c20cac003817d15c625ec0168ad90fce2e344bb897108ce17745728521086a2b6c0598a1500ee0cdc11c86d5070a270c12a81b30e6e1cec4eb8703075e0f6c0ce81d503ce079401b89270cf20b22008c53f0c2607aa005c7d3167a35f40614009800214fc5708007001e2b8c57284350a42002c014829f124212dc0cd8adf045a051c4ae81c90686119c284838d0716004457284350a7e1484005802915be07241c5838d12ba119c0078ae3045a0d0c490882903360a7c003884906420ccc19583d30c16110c02e8009141a206c4068adb069202ea008c71d1442033400c801100f20434221864b00ba0ae402d816116460bfc0ac812500da11bc05584f715c6206c42286b9026200aa00cc02915be08b40008ae115b6015400682b90946129417f400b95ca002c56e853f00922b94005895d08ce10d429f800f15c608b41a18add15c2006421c810a80332b94005800f15c6206c0038ad912ba119c21a853f045a0d0c00085170032008412182270f2e01ca010cad90016003c020800b000208b457285170032056421a853f0a4207241c685ef141a003c571881b000e03741c5895d08ce0d0c56e841f0652054c0104041845a2b944ae8467086a14fc571834315ba211435484b280172b745728435001e2b8c29f800715be005c0be832b09e228842e9881b001608fc11a87bb05be0d0c0c0863d01e2264c21b802d13e202fa005c53f15ca10d456f801709e228845708add001e2b8c2e9804115be2b9421a853f002e05f4005802280832b6c03b80b30f8e18ac2054023805e2b72010c419015a1bec00f8336803b10d429f8a21142a13c44af8ada8017001c0bb80c48003014456e80410a7e001c0008ae5086a002c4de802e8017000400b800d045a2b7a000c03f1cae2b8c010801d080a014468180411d2e008c35e84e91afa2b84703805700160b9423f8a690926018402c8a0d007e2b8c40d805115ba010429f800706562b9421a85d3108a00bc00080c5005a0cbc56f813912760ce431e82de80c3386c00b8651132e2b7c69f80db01861c34525806306060c1477c85d5012901660288add0a7e018402c8ae480c3005c56f8ae5086a000401740598656014456e8ae1007e2b8c40d80410a7e001c21a802f01ba0004062841f15be04e40a9811701660cea02bc4af19e21f4c56d8d0315ba2cf4090877480a32b9421a84b706b203042664041800e05740408ae0800314fc0208add00a2066421a8ae1045a145c68185230042007420284e90a42236457184fb1cae25742848ee71cda35f4003804918fe048423f8a691df2015c70d8017001a025c3288d3f1c0e000404986dd01861c3474b809080af008400e852501ba107c033808d029204ea028c05712ba148411687ff048a092c48c800701ba00fc5718347027210d42e98457062a05640248061001a283440d897900a20f5a024c98f007e2b8c21a85d3045a0d0c2908ae1005e1f9c02080490a2a06743ff805715c6113c22b882902b20de4001823911b5015e290822d0ffe0a0400380dd12ba142419f803f15c62b8425a84ad090a078c006805907fa00041f740418a4208b448c834707160e3421a8007096e066c15b812b08ae08ac087860a805f148401f8ae115b200bc314862500822b7c41e81c908ce04e403f8ad9131e169c3f38ae310ae11dc0698ae3145e2b644c785a71036058c50688450df22bdc1a5803700ae266203fcad915c200bc3128629145e1b82020ca2f15b22b84017862d0c4a18a412c8521018e2b843f380290b4e00dc0ce893d131e005c01f8ae306561d9c414835713420de41a58845133100be0208a2f15b2169c57087e70a4200fc5718845008a2b7c0e4838d10ae14cc506898f005e269401980d3022218dc03c8ada808b21145178ad90fce00a4017404195c22b643f38041005228bc422802e8083010456f8ad915c21f9c2d3898f0a6e17e405c8521045a057c34d803f15c620f42338007145e09e4125824500fe08ec23b80451036283442286f90696220203fc83d01ee2b6457087e70b4e263c29b85f9045a189c11f84390862034c31b8ada808b101c022812c8083001c0718ad90b4e2b843f3803f15c628bc0208adf045a189c11f8857131e034c1094041908a2b84014802f805e208c4fd403f95c2001c1c0800f00e200fc56f8029002e2b745178ae504e2010412c80dd15b22144580807f14610106007803f15be00a456e8ae1002e01c41c0800708061acc5808128807f003c4228ae511d2040c2208040801f003c003803f15be0e041488ae4801f14fc1c080070806003c04381571432005c1988adf05b22b92043c3810a7e001c0078ad9010e0e041488ae4810f2b7c00b86a30656038427383e315c200a400b8ae50a4202f2038c071155a18c43178477141a12ea038caad08ea011a034c43d0bfe06d42af403b89f6021a00fc10515b6))) (q (ReplayFast.packedGroup 6 0x2c1764017807e395c7368001008e13ec6be8e070026022c172808515ba00a469f815b0f5629a4249809315be2b8457280711d2e030c290822d05da3b9c45280168033000402384ae800b0004023801910ae00fc004801315ba206c5068ae10006006c68b8d190e0a08743ab875315b600143ad861f0a561d7400e8aa1003e03cc4d286cb0dc203240ec84ca803f206c188822500a605142cf401d908a011c1ca88f907ca21d445083110bea249a00cc01315ba00a469f8adf1afa381c04582e5010a3414000804709f639b45708ae5000601c474b801b1aa613bc5348ee70926265c01f8e570126229400c86b100be046c1838c7c8013000407280088033000402384fb15c2381c00180711d2e35f4213802480272b942908ae10002011c40d8a0d15ca000c0388007108a28bc094827116022a64550802f0ba6037420f8019027a066c03c801315b601ac016801d003e24ea00cc00300022b845728a2f04e204a4580802f083e001c06e80470ba62a8454c80190476169401087e3004e2b9400183270026121c0f5402780d60072010c003083e001c06e8001145e2b840388047091215f401b819d002601ac01c850d00590066001800115c22b94517827102522c04017841f000e037402385d30a6626945508a99108a00fc50680710dc20c4411e859f00422b94446801880430084572888f0031008601081350a1e00b400981990de900861de85d3103622d403d89270472075c4958741004206140c689c2804315c42b987e307d622544ec824c803f1f0c476401d8006107c00380dd15c200040388047005a054c2868acf04d5006613581530026066437a4017839202c472b8001008e13ec2bc8ee708ce167c006401386a20d3c227400f85a2013469f400d80022b8477c800300e23a5c00d870f01d10026023897901d6140a001c00d1a0a2b74004801715be08b4570800100e2006c023800700062c045ac8ae50a4220f40cd800f02b60a2c08d840708a631fc63e80dd09ba050c3ff812f048a092c1f9804b1092020a007cef915c2000400d801715be003457280091dce20f42338047007e35f40428d3f01860064387881b12f20dba001c001008e13ec01f8e571cda00340458d7d010a005c56f84ef14d2025c0498ae100e23a5c00786dd0606000c77c830502123b9c4d940038012005c56f822d007e2b84000801b008e1c1c2028ae500060d0c2e984b2801f35f40068085002e2b7c2778a6915ba002401f8e570002011c0218650801b000402384fb1cda002400b8adf084e00fc72b8d3f15c201c474b801b1afa3be4773800f1602354c173800d0fce169c24e870f0026005c69f804701be0aec3e98d0319e2010c257401389de29a404b8093114a04244d983030dba194402180d0801b2b84000801b15ca005c56f822d001e2c040048d3f008e0d0c773883d08ce3be401f8d7d18fe141406f800d18fe003c5808ae50012001c0908013024d0036061800d00323c2c38789b512621ae2009c03119dd003e0008128801300042208ae1002e2b9421f800901322bd45178add001e2b6c3828cf11dce01c474b80471c3613a46be8e0701160b942e1803f1cae34fc042815b0f5629a4328803b114a341477c801b1cda13ec36e8303136604242ec840501ce035c08c8c7d0dfe2b0c08a400f95ca0004023843f00120264257400988820004023800915ea28bc0ad801715be3b9c570800100e23a5c0238e1b001213a46be8e0708822bd4517808b05ca170c01f8e571a7e02143d58a690ca200ec4528ef91cda13ec36e83031366176407381190dfe060c52580c30e19002622080010a660022006c0010a6500260008047002e2b7c572800715c201c40048b0109f604fc2038e6d07de3b9c2908ef9045a109c01f8d3f1d2e35f456e8d05010a022c00680851a0a2b740008047002e2b7c572800715c201c40048b0109f610fc2038e6d00263b9c77c803f1cae34fc74b801b1afa0df40348c7d080a046c03e87ab012629a4452810913660c0c36e80c30c710036677801d002e2b7c69f8d7d001a003c63f811b0185007600e811b15861eac00c81a71aa6009a00ecc7f001e31f200cc001008e13ec736803f1cae005c69f8ae100e23a5c6be807d0f56024c53488a50c7202ba007c12f09b9003600b8d3f15be35f463e811b018500262208001141a12ea000c001002e2b7c116800d007e2b8c004853f15ca0d1c4af8a0d10362b6c23840018a7e001c57284350a42000405881c915be00a40be8add018a00ba000cae5086a14fc290800f15be00240e4896115ba00bc0078adf0002007400c800302b2002457285210a7e10d40e4896115ba257c56d832b141e257423388d915c608b400380dd083e03f440d8153015a007a00ecae5086a14fc290800f15be00240e4895f15b6283c4b08add12ba119c46c8ae1000e053a00cc00f15ca148429f843515be23645718337003214fc572852115be10d400481c912c200bc56e4019800e14fc5728521001e2b7c4ae84670a1a10d446c832b0dc600b2008c8eb06f1003e5728435001214fc570802915ba003c518838112be007457180b300ee004457284350a7e003c518838115c600244af8adb0656001c0be897b005a2b6457085f10f8e102a008ca7f06fd003e007802108ce00a456e801906fe00ac23380190042) (q (ReplayFast.packedGroup 4 0xe540548444801b002c5808003000a0c64003840715c200040388b5907e62644572800915be26f456c8adb009e0a8c0068605016a069405b8089013a02e430a812d09ee153406a806d00690036000812915b9002e00080470006001c002831915c201c42038015137a2b6447586b300122b7c5068ae5108a005c0058adb0caa00342298af5070e130455088a71142004400982c30fca0dc40cd8151124d005e0008ae115ca01c40018007000a26f456e8023088214ca009c00d15c200040388003000e001420386b315ca002c56d831907de0d5c1ad804710ae26f456c88eb0036034c365852103361144402816c801b00040028047088200ca005c38b071a000c00380b509050026570800100e2000c0038005137a2b64023802915ba00f4506881b14fe2c040378009000a2b84014800100e2000c00389bd15ba096402240098d4609d403a400580022b940238a0d0012211442b800b05960c4411281010009002e00088450012011c40d8a0d0006002c07986e111262202005c00115ca004c56e801915b6001c00186051602011c42b8009044a08f42ff8016800b08f4002803f1cae39b4000804709f635f4703801301160b940428add005234fc0ad87ab14d2124c0498adf1a0a2b84572800300e23a5c2e980791dce167c67788a5001a) (ReplayFast.packedGroup 3 0xae7007e2b940008047000a00240018b0115ba002c09f8032800700045708003000a00245808071000e26f40058ae5027e00ba004c00102522b740068d7d00122b7c570800100e2000c0038005137a31f42828d3f01be13bc534800f05d6341408d80c3014e2b74773800b01c2038c72b8ad906d23a5c00d804715ca3be405b88ab016a08747368cef09f6024c56188a5051e03e455f8065060626cc084870f1571003656d8ae50006001c00580e1027e01e2005c001000e000c002831915c201c4203800b16022d641f98ae5001a0004001884506ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408600080a000004004002000000000000010084000000480000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408600080a000004004002000000000000010084000000480000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408600080a000004004002000000000000010084000000480000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [55, 58, 86, 91, 100, 157, 170, 182, 205, 207, 215, 229, 230, 235, 242] 0x408600080a000004004002000000000000010084000000480000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
