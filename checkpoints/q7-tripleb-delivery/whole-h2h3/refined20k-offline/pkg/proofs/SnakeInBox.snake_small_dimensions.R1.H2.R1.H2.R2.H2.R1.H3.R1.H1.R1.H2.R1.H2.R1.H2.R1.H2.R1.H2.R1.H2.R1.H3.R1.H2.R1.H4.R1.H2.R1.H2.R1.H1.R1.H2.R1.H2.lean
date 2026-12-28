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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x295431b87e912162bcc0af860e8603247c47481630ed61eec388870f05dd0bf65418a8515e50bee0ab816685e7249c5cf892085e328bc4228aa7039a280a177c8ab172a22a2169c7cf05a50bae40d8a6d13890ba65708aa70f750b9e5c282da85230a4457142db8d96058c420881110f90b66475861b0eda175a168cadb0f9e0b4216bc2d303d20fbc30a89810ccd0b56420880f10f90b4e4b586210ccd0b4656d858f142a1c02167c31d062e0582165cadd033612dc0eb4153923e054c49242c98336113a0fdc1fb15b90b1e45e88b702cd0b162c688bd11010abe49682ae8583101c1f682b587160e340b042918522240c157c93102cd0ab629082ab816e09ca154c145028e059214dc8cf11a6058a149c27d166a09e2148cae311fe055c481428f83d60a361c1837f02c107ae19081ea84ff0d841b3816484e33ddc7c341e783ce372a136c1e71b9109ae0f38dc684d3079c6e2425b83ce370a0d1c1a319c109660d18cde84af068c66e42558346336a129c1a319b106a60d48cd284a306a4668424f8352333a126c1a91999092e0d48cca835b06b465a4247835a32ca120c1ad196108ee0d68cae844f06b4656422580163292111c1cb1899087e0e58c4a8437072c62441f78396311a0fac1ab185506c60d88c1a83e706c460c41c3838630320e8c1c31815069e5fe81d1034e2fba0f8c1d117d507be56982fc83db2b3c1744185959e061205dcad3017501c6569807083d70ffc1f641e982762b620f3cdbf000237020ebc1f715b907364d589ad02c5071656d870716ce1c120d7cc23184a02c62f685ef15be02c457141ad995205b465541a9998e33240cec19d15c9069665b8b2f1971068e66a817119ad06863118ae0822b32546498c671651040663e811518fd002e0058c8f18fa31fc0cf800b038e072c6478101187a313462f800b039606ac6478101192231d463b8c6718b6312c0eb8c3a833f31445938c52820331fc63e8c33163a30d2005c1e70202072c62781c71882071461881b11842068c0d081a5035206b40cf800b1f0a3e0c5d8400b80162efa0cfc19f179906b60d68bd6835306a45f241a5834a2fd20d0c1a11809068e0d78c128203072c0e381ab0362070c6318c6518a2314c6268c3d187e30cc61a8c2d183630340e681a703462fb45f78be917ba04045ed41cd97fa2fdc5fc81270399079e0e581c7035631e463d8c6703aa317c6268c3f03af30ac6118b17184907566338c511646314a0e8c1d117b205a45ed41d183462f720e6c67915b1072e621816f1889071e0d581c5185d06ae0e381cb0356069c0d18bff18022fe45f68bef17d22f7407f8bda8397070c60741c7836230720e2c1c5038606bc60841c58362307a0e1cc07000630220d8cc1502d6305a0d7c1a10356300a0d0c1a503422fca0d2c1a9034a2f8a0d4c1ad03522f520d6c1ad035e3e0c7c08bae835f002c5de41ad833e2f2a0d5c1a1034e2fc20d0c1a503422f820d2c1a9034a2f4a0d4c1a903563e047bf8bac8357002c5dd41a9833e2f220d3c1a103462f7a0d0c1a503422f420d2c1a5034e3dfc7be8baa834f002c5dc41a5833e2f1a0d1c1a1179e068c0d28f7b1ef22e9a0d2c00b1769068e0cf8bc2834306840d18f7d1ef62ea20d1c00b176d06865e2819f95a62f02005cacf176500260048b650015062e0048b63001506260048b610015060e0048b5f001505ce0048b5b0015001e0048b47001500160028b03000d05c60028b01000d05be0028aff000d000e0028afd000d00060008afb000505b60008af9000505ae0008af7000505a60008af50005059e56a8ad115dd05965698acf15d9058e5688ad515d505865678ad315d1057e548800a82bb20ec003415b9072001a0abc835000d0556419800682a720bc003414d8ffe000a0a1c6f3000d04d6376800682671bac003412b8dd2001a092c6b90005048e30680068243182c003411f8c12001a08ec605000d046e3018006823317fc00341178bfa001a087c5c5000d04362e18006821716fc00341098b7a001a083c5bb000d04162dc8006820716cc00341018aee000a07fc575000503f60038571000903e6003856d000903d6003856b000903ce0038569000903c60018567000103be0018565000103b60018563000103ae001856100010396001855f00010356004855b0015034e00485570015034600485530015033e004855100150336189800481970c4400240c9861e0012063c30d00090316185800481870c2400240c1860e001205ec305000902be1818004815b0c0400240a785a60002050c2d10001027e1678000812f06c40024095835e0012049c1ad000902460d58004811f069c002408d834a0012044c0d50009021e0688004810b033c0024083819a0012040c0cb000901fe064800480fb031c002407b818a001203cc0c3000901de04b800080e70254000406f8126000202bc0910001015604480048097021400240378106001201ac081000900ce03f8004806301f4002402f80f20012016c02f000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1b543c3439f832208140ff439995ba082402f81fa872f30cc05c8c34872b324c64a86af0d56059a1c9ce291c7a38fc7178e311c462d4c70d43918b121c221c4c9ff173227e21c3c78d15bd0df630985810af50dde47e8ae286e3064c097435d934626940b1435b8e062b6a08ccad90d0a04641acc69102cd0d3e114822b02c1099658c826486932b6c0dc830195b605fc10281e085b70a0c0bf826685ab2b7c287828704c50b4e1158098857f215c42d81628577037456c406d8b5601b456e4141888a110c0b0411995b21a1408c8680827723fc571412f850609ea096c28502c90496506884d13f1010656f82611626099201ec7590eaa2bca01acae10ed61ed2015c2cb15c9009e4258162804b00f456d8027004a00a657087cf00810096013803d15b600dc014802515c21f3c15d8ae4804f009c0128035005604fc56c8b1b027500ae01e8adb142a00aa01dc7cf0f6900ae01e8adb00561f3c570402b807600ac0204123928224ec0b3404195c218543f3830e807700ec015403f966207f201dc03d15b600dc014802500761f3c570403b85762b92015c027004a010401a803d025a0d6456e8adb00561cd457087cf0e0500ae01f803d15b605a401380250006010401a803b005604b41ac8add069e2b640a082bf15c21f3c55582db0e060c3c3dd87370e760c4c4208423104a23a41a488b9058e048c015897f0c7a049417e82d28247048c097866485a7046c494402b80560d720afcd1d1a65054e6b382891ad100ae01d8041004e009401a815305a604fc015803f02be00f456d83770602000c0b48a1505aa2b8c1a9812b06b50d760138025006a054c169813f007a2b6c01b802906ee0aec572414d92522de4491413f827e2b62097c12f06822644405814d022e059a091c341024626441ae436f920e2b8a1aec80b06ba05321adc8430c2e21fc334868f058d0536412814d124d048e09781230cc90c26181887e85e31b2c36042db883e2b6216ccf3303063cd2169c027007a2b6c1bb835b02a600fc01a8041005600940b482d300060bc45708adb142a2b6c09587030e6e1cec2d389950fce18541b7816710460c2451982d912ea25fc16d82fd15e623b41b842f195b62b640a082bf15c20c3c30d8a1505e10b4e1698ae086ef1f3c5704371927224a2184c5a7132a1f9c30a830906df045c08e868c868b1b2c0b1430982ce0b1c411884511690b4e1ad803d15b600ec02080030056009c3e7836f132a0c2416987e70c2a25d44bc897f0cde2b8c349868f070a2854095870302ce1cec41182fd125224e45798009153e0d121b7c03d06b600d4013802502a605a456c8141057e2b6c3e7830f0c362854178435d8232059a1adc153007a00d401b8029004a009c56d8add06b20d6c57282bb95ba066c10082bb15c21854187435b8f9e2b821accad9056e050216bc14115b1054e16b803d004e00ec020812d15b600fc001802b142a054c57042d586822b6c2f3881505aa059c39a870485ab0d042f382d486af2b6458d813a863b29645c58a5e85ab178416a881502c61b0c0b3415382be2b6c3e7831d02562b8c0a9835387de2d541f542d785ae2b8205cc0b90bf62b621a8ce531cd10d3e5178845069d0d3676481731d950d0e5178a02861b3d4418642d7804e0094015803b008200d401e8adb025a0b5c0af830916362b6218ecadb0f9e0d0440a85e70256059a18bc31d1eb50c3618e8f5886171a1c5b68688860f2264448887e85f718ec323868685b30b1c422887e82572b6c381812b0e0104be08f82d902cd04b609682fb025e17ec4ca830d15c10bee01e812d006e00a40128ae1062e0c1a16dc98112d60fb2169c2d3061226041f642d985f6056c43d41538c42210c334887f023a0b1a096c037007a00a4013802500822b6405c812d007e00ac0b482d915b60d3456d80030686054c16d89910cb218f44ba897f083e150c570830f0f6a1f8c3b58313060a2094420891f06a60d2216dca1515b62b843e7899102ae1c0c1a0812b05f60bcc41181670bb20b6a0a9cadb000628540a9835115c10b6656c80b9025a00f456d8ae1061600f456d8ae1001a0b6401b8029004a05a41ab8a1505e10d5e56e81fb096e2b92185ca15108a0c2a1a9c8bb05f90d4656d8991142a0d0400187cf02ae1c0c09582fb05e6208c0b385d905e10bee08f82fa82a7264432c842115c225ac56d81530e0504960b48991008200f456d853f001a107c2a18ae105b2285456d8ae10f9e000c00c81570e061cdc095873b02490d3650a8845069a28bc1a7c9fd174a27ea1a6cadd040207ec5998ae4869322cc5b888b082a71cec39b897512f226044bf8ae307da0bf41c28153124a24f45798a9f0fd20d165198abe86872b740fd84b715c90d0643e8b9510f50ce649e8af2863b3d540c48f56862f2b6c3e786150fde0c3a186cad90b4e0c32189c76d0ed6058a182c8eb06090c4654e8abe82a71cec39a82fd02a6059a187c7b717161ef2186cad90fce1854340430b82d2003455382d9039a27e2184c7cf0c2a199a183cadd03f608045998ae485af2b843e782d6860b23a40b1420184022b72090c1210266059a181c8b911762bca180c66716f619920afc98112d60fba0abc70115b5048e09182c702ce055c43d412592ea25fc17e8301104a208c0b181670ed604943da87bb14ba)) (q (ReplayFast.packedGroup 6 0xc5e7a9831687533d041d444239e7e108a16ccf2105b1136678f82d8872f3c741cb43af9e360e5a136ceb904d909ae75b826a869b3ad41a683af1d850d361a68ed089af39bc26ace5b09a73924268ce3307cb38741e6c3a31c11095e6ed825684ab376412a424f9bae093a1e5cdd304990e8e12d83cb079a37441d18de0879b0f346f743cb879637f20f3cda103cd08ee6cf823a83ef36740fb43cf9b3207ca12dc4cd04b60f3c6cb83e51b4d0f3e1e78db4899b3604265cd6b09933554261cd41098334c425dcd1b07a3341c129c22719e5092e64c81d0844f0eb41e88253049632ec64b822687a3338c67243ad99020e9662a8c6a835f2fa40d7427197ce06ba111c27104460e947b6422384463dd2138c271075a0e947b543ad84463dca16cc2d91e620eb479442d985b23ce21cbc3971e5e0eb4793439785b23cda136c26d075e3b1a136c34d1da909ae13583af1d8909ae1a68ed284d309a41d78ec084d30d34767425784ae09a41d18de884d30f346fb42578796381212ac25504ae0e8c6f34257879a37d212ac3cb1c05093e12782550746379212ac3cd1be5093e1e58e00849b093412783a31bc5093e1e68df0849b0f2c6ff41e783ce09341f28dae849b0f3c6de423b84da08ec1f28dac84770f3c6dd41f784d607dc1f28daa83ef0f3c6dc41f384d207cc1f28da883e70f3c6db41f183e2095c06f8cbf049d07c66718ce883a3074412a824d047632f20e8cce319cd06be0fb8397035e07cc0e881f107a1060636c818115bd0df615f81630b460df2169c16b016e0b4a0bac16d037e06540ba440f8806103a1c8c40315c629b4207418b83162a5455a40d995b61ce41c8409982d6036405b809889732b6c50786d70e0d0b6e16d8ade84cb2b7c141817f04ca0b6a257c16906f90bc60b682f0862305ac169412f831e04ba004c00906210db65728a8705910bee17d8ad8830712bc0c1845d06da136a24dc4bb0012107429e854e86af19a45ba866e83bf10140c5849b0a6e152a0eecadb03ba2cb40ef413f86ae04fa187c30f15c1035e0b780d6889f113c57244ad8f162b7a255c78915bd12a63848ada87630ec457144a780022022252c18b0a95128e3dc8ae089331ed4570449782de183a247c90115c502ee05c80ba85bb000416e448792062b8a242c0030b8d05ce0b9899e84c3098456f448182da05d212fc25f15bd0ece1d98ae2876b0ed457143b987722b8a219c17308650ede1db8ae288eb05c437a447382d60262238c169007107f60fe8adc862b001418a446f88a22b9222cc45915c9115e22b8ae488ab115457241b382e206ca0fcc1f915b9078e0f18ada8117000c04541d983b22b6a0f0c1e115b50b360b686c0800f001c166425d84ba2b7a133c26715bd098e1318ade88db1c1c56d445b8e022b6a229c18b156911363dd8ae088971e1c56f413982722b6209bc13715b1111e0b585d6888b1a2c56c44438d022b62220c68915b110ee3418ad888631ef457044178d0a2b62120c7b715c1086e3d98ae0838700242a7419f88ba118c578405180a2165456d40df8482037c64e81151926325464f869718fe320c63681c318a2068462940df882e086c63f8c7d033e086c63e841701be070c6378c5503ee0e5c0d781f303a20f440f88be716122fa20cfcc6718da067c0e140df98a2037c629442f9d02048c741442d8f6a2b8201acae10f9e00d20edc1db15b510ae194832f02c110a607480e702c11036206896307dd109e56e81bf032a075a212cd170e7a346209ec13d15b10f461e88bfa8437086c64343a987523d2a211c3a91e91105e10d8c88835f06bc6134397872e30da20acae3103625ec47f44138e522b72207cae3081a102e40d890686d338bc1b48e3088133a044998e8287d3262456c43e7851a100c1f943e59b4a07546d143e39aee354c6ad43e19c5e22fc71843df87d62c841fa43dd8fce1eca1edc19b08ad01b603685a915b10f66507838883ff07fc56e43d794d6299457943d3945e0afc4fb42c3925e24ac5794225850209ea10fc4bf037212520fac8530b0a21f20eacae103aa0b0c3f58adc83ab1fbc56c41cb95be060402041c795b6060415181da835b041c086887a83570f0c4998ae28353114c57241a582d215ea0c0c1810dae2b6a0d1c845141a2212089cae508ae113c060882903dd04063668786801706941e981a3035206c466281ad043e07d400581ab038e072c6528c93194e31440ea810118a632546128634820330ac61f810118a6314464a8c93186630d4089867315b104066268c3b1896318463a8101191507d60fa8c5b044a0454638421f844a045410f8c75191a002c65343d399c633b20d2cd0119fe0f4c67781a519e10f4e0d88cc104a20964123cce319d506c612383d3043632340d8821f18ed0f4e651821b190e31f463f8ca1192a2cac649421b836231cc63881d50387069c62b41b1834e07d462e41a784360f4c1eb81b103860f440d343d7835e30a21e9c39718710f461e88ad917ee16a45fc43d197ee01b45fc43cf9b62001c6d943cd9bd600146f643cb9bf221246fd43af875e2b6475d84231d790ebe75d89951d790eb67928a211e450ea67a38a711e890e967b3818b1ed1088e7b780091ee1087e0fa8c6104460e5c0e38c3c83eb087c1d281af03e90e961cb8c3a874737744148dde8743) (ReplayFast.packedGroup 6 0x33c42f681b11a1a3482291c61f0a4509a62dd861f04d10d3630f834c89b7164c26d43cb8b9a0f2a0f9c5930b9a06bc0f98e24849f173412742558b9a095227ec5cd09f907c62c981f089eb164c0d840df8b26037a1d1c1af0b9a164c1d18e70849b164c2e681af0499133e0d785930b9a133a1d2c593035e0e921d4c593035e0ea212dc1af0b26173412d8e4a844f06bc2c9822687a3164c0d783d0875b06bc2c983ad1b050b3e2c981af059d094e2c981af04a5092e2c981af049504562c981af0229136600584f484e309c426c42d984e20b621cbc271072d0ebe13883ae8a5716ec29545298b7614a2135c61f04d509b630f8ea904d919f62dd8ee08cf716ec77144b38c3618740b142bd92fe114a0e1c5250966108415e853d0385073630d861d039919e60cc848087bb0f74570467795ca19d60cd827a8ce735d41f181531a7a351a32eca0514162bca06ccadb01b2162439c865c8ce3124c78c4487891e2e34243466d91ba237c0b14197896e065c0eb466395b2037409e466195b612a432ecb8506b519660fc8b390401194e18f832302c1193e55385708c8f325434b8c928c8b1f5c22d4643835e164c129815f059e1094682436593422a9452f436386c60d945784641930e256a31ecadf014a0a14133463b833607fa31bcae10482113431483128c6b0da47118e071c1d18ce18b8423061a1862318c841108e058a317caa715c118ae2358ae48c4f2834500461181562b7a275c991130e0d4a005c59309d6189c68186230c22002a313c1f10015188e2f68cee8b773b5c4d78ed88b2732dc0c08cb884e32b9479685bb0c0506be0d7859304e1187e7568eab130118667b282228c2306c406f460f896a1252306c4b5089d017602e802508e1182e4ef89dd02cd15be0338043808611c20aec1670ade205c0ae88848c131a4c34a8af28c0f2dd41b7411995b2059c2ce811880b7009402d84708c0b12dc24a4603945e2b72300ca110315055643f815510f904ce2258133095917fe17c82dc8bfb0b1c0b38817110917ee2908500813702cc04d4009950a00222fac73502cd074668b82191a31069e2128d0507c904560d3811503a117ce7078e228be3345c3a98d188bdf3c244ef8f0a8bdb345c1068d188bd32b940d48b4b08ad177649885f71249176e7768efc8b6f22f42db45d593561752004ca2b001117661b7811f0275175e4d0881b141a16ca2eac80f094d131e2638adc8ba702d406b45d1915a2e4c45745cf80be07e22e6cdcd103a373a2e5c52715c917264d08a0d0da60baa2e3c2cd02c50e1e09a838688e739e4747409b813611ca2e2c41f15b1156e034855a8b870b1c0b388231165170620183ec8b7f116c084846c8b7b107c1ef41ab835605922ddcf2b098e3cb22dcc3f1169e0fb22dbc58d142a21fc5c6888083470b1c0b38817034516d600081628b67271409a89cc8b63163443f810f06b515fe2bf81a4888b11145bc84168b5f206c085c87d021622122d6cae3103629fc09d45ab8bf2111a2d4c0e101c6058213cc277166209e22cdc237046a152a2ccc6d313be270a2cbc57b062516562c181a48b0f06ec0b0457d901a2084253457b8b0a06922b9c161069e15ca2bcc1d50172110a2bbc17b0aeb065c240457382f606d42404571945e27da2a1cae31036150a2b7c9cd1396205c36981668adb2044253456b82c20d3c0ba4569837200ec56d44a383aa128a2b3cadb041201340ee403f95ba00fc0fd4565941e280a2b1c32101c615322b0c2b105722bc22afc7e50f860c3a2aec2e305b9156e02180e3036e11c22acc237046a05822abc1d5043506560ca84808aab10fc21e816083b3076459b81da8aa7081410481648aa30274188454f94da268452b454d808a0704238454b86620ccc0b04549934e26a40b14547934e151641284a68a872b8c4b1813a8a733ba477f44df9dd23bea134cedd1d6209a226bce871d35135672e8e7689a7397473844d19c6a392a267c1f31c3d13367058e1e879f382c71243cb879e0f2a265cd6d1b0513266b68d88874b0e946ab44c39a86355a260cd431ab90b3e1678d32897733d46874227844e34221f2ccf51a110f361e684d71d110f361d184d51ce50e8e1d184d31cbd0e8e12d84d11c99096e12683e51c6d09360f983cd1c4107ce1d181f3049a096c6ea43a3874638320f9c3d103e613346cd43d1875a132c6c243ad875213246b743a9874a130c6ac43a5874a13046a243a5859e12ec69a42cf84a60f4468f4253844e094c68542278496089c67b4039801e00340b48067059e00e203ac4cf00e90bb62a282ec830f15140c341a7834e137a0e8c1a7190607441d68c9a8497069c12583a519090b6616c83a889b313641d445339e0e3c5a298cf051e2d14be7838f148a5b3c1478a452b9dca3bda294cee51de9148e753826c8a3f39fc74a451d9cfa3a5228bce7d1d2514567298e6a8a2738ac720450d9c5a390227fce2d1c8513f612b8e1683cf363c0f344fb9b22079a27ccd631af113de6b28d7a89eb34ec6a7400b801634aa275c00b1a51137e641824a834f137c0d38c5889bf315463742239ebe088a12ccf5d044509467af8f62848f3d747b140df81be344a0f8c0df1a21002e06f800b1a2906c60f88cf881bf137c123825904a2037c0d88cc289bf07c467e44db83e233ea111cf610445))) (q (q (ReplayFast.packedGroup 6 0x1d0c23744c9899207da3aeca6f0dcd1c5650689a113f11b6e52d8ba30e2919be04b81648127024c133466b90361d720c6c18d02ee12022e2c6db1c35112e5728f4d0a4e3d3a1c2ce45070a391446a8e46870b2b8c1c28e4687c735841f1412195be22dc45e82c70bca04843358b690cdd0e1e0d086150b8a0d4a0d6c143070d04360d6810d172e220a090c44b024212b23c1cd2d045e34ba339cd531abe19ca025c04b02c90ee677e8e8b07711e0620387728eff1f9c31b477d8d7e3c022c3c1bd0b0d1de613287788b23132c1e540538b22014c56d477995be04b40b280a904cd1dde56f8d3f02a6351c364463d95be0a8c31e43f187e62d441f84775883e03741f74773883e03741f94771871e0faa36cc8ed11c6234436c83f284fb04b413e424b84961dbe62881a118a508be1178ae086ef2b8c4bc85eb06ed1da6426885302c51d9e50689cc8ecb1d7c3b08162852f09fc14b83628497092c08a864718fd1d76571896306dd1d660c089c48eaf06fc0e082b48ddf06f40dd82b487f70fec377475595c21f24216475183ee35c46c3474f812605921dcc34d1dd902161d88085077107de33d81f6879719ec1e5423b8cf608ea27dc67b09f5079e33d81e6849b19ec12644cf8cf6133a12dc67b04b510462088ae28e9b2b8455380348e8f03a4032847080e7015c0398272823f047c47c88f702b51d0e359862b02c91cee68b875b1a311ce671788c31c611aae31586aa8e6f1424252473395be178c3b4844a8e631f0c3e88af285230a44571472f800a059a355c6b30d551ae6046845885231ae414845d3814a174a378cae3125a1bc2306c60d15c91cb6572819b0d6d0a06143828115e11cae00b801105691ca626382c88e4f02d409e469f8506064c34f47238f821f8c226471d940e289c501471795ca1314164471591da295233dcd95054e364a06fc67b01be1c4468640df81be3492388cd171a32341459e8d02898f131c572470f8c3a16522e3c5490b8d170629f83810b811c265388a6d07691c1e30a8ad889bb29c426e8a5c8e0b08a421c86788e072b7c05582a304be2cfc12e4701805e078a1dbc0ad017a0eda37ec0cd018e0eda37dc0c507610bd617a82dc8d032b6c3e3868086cb298c1b242c995ca1484164456f837a15ba37cc9c7171e272a314cadd0372075a117c22f0eca2b7a312c6250c52058a37bc20b040e2bc236fc9a10626298230cc91f173a24820d4c991130e0fd2007c013001e2b942aa8521033206a206bc165025a02a4040c0810dbe186406b46f599e212ec56d8d211a4617b468183e48de728bc5014339926a0ce2236cadb0e6a1b4423646f19032123a377c40515e11b9633684a68cd33c341cb466795c60edc58c83b889ef13dc6a98d5e8a57258c46c895a823b19a408e86668a53068424c426d84da14aa127c26d0a5107de0fb824e83e307c4692467b81be349a295c67b0a55095e33d8ef284ab09542e682571c311b8e12a8e148d27095470944c7946a131a153c693054e2b7c3ee469395b61f82253c0ef094d15b6077856c8cef25e437245bb95c21f9c2dd46598b9619da2b7c0db0add065e0df81968bab21342ea45778c2a1f9434984168a8f23a42a3455f836a15da2a6c55f15c10c96192854c87b72b9429083da86530ca437142cf80ca0b3a2bac4390ae9121e2438ae288a3196456e4009931a0022057cae5015e032c22841ed903a07b225dc4db09751bb642f885d02c51bae21b86e988720582373c76314ad1b962f5881b14fe2422371c4370bfd09ae751826a8d9b26845368a5e859b1b3416643f7883e0fda291c5230a510b3e06d81b70085094e12982cf02be17b468143c987921024571413d95b204f458782d68c3301e403e82628a733b9c29c8f1305b20c5c30c830d08460e5c7878ef909bd19f6745834d8cfa3a7c1a646e18042006409680b504f11b7e042808904c50206040808704c517d639c85f48ba7008400f8019025a174a1e4ce8107923a0a0a7cc951926053c3238ad88dbb29e422944a786ba204c25346db9c5e2d4c71844d789ae09a2013c851004d078656d81e31616078236cc3ff15c51b5e570821b16fa1132367c6d5141e2712364cd5b1ae1191656d858f0c890e7e1cf8adc83cb012410481e48ba70aa42e9412d850604b2363c3810a16140222bc44f0182115a362c6d1138905260a4814b033e0aa2185c30b15b11b0e17183468d8316040d246bf8cf63bc235ecadb0376076a35dc60b15ca06642f446b98bce059a35bcae5096e113a0bec17b02f91ad657284b708ad1ace2348ae48d6300c40b24139826e2c7c09c4575837e15d2357c18113850186030813e8d5b1f242f5866683b72b6c24f81da8d57182c00181648d331a6456e46a7938e2e144e641db809e076a352ca7308951a8e02f81648d43017c32c469f84f62c6c13b41fd95ba07f458681fe8d3b2854501469b817a059234cc05f0d1b0adc0eb417d95be05f4537844a8d1702a41da468983d201ec09b468787c238e2342c5210b962972110c403070a16e20adc8850216056c0b3421d9a2e346410e822102c90d6634783588d0705240a58af08d032b6c36a8a0f08b519fe14685c08af718a42d1857a8c0f2b740c8820503f915b62a4856c891f2b8c303848e8c3f2b843108aa9085916ee30a84308363164c6828add15b6) (ReplayFast.packedGroup 6 0xe2e0e5832b0a7e287c536896311a2213c2eb838b07ee1ecc56c438b903a0e9c19e815a83971414277832b097e1d5c50a84e309e60e2c1c6881d14da268436789c50d4e06040e581750ad60a142d4805d0e860f6a282c22d0a7e0cac1ef8419083a207441b8ae50a42066c2fd8a710a0a14244d08767044a2bc423086b490731d8c3e38834906f10d4572483589322dfc22648338f92188424c48319ae208ea417ca0d108a27f2356c61d0d590dde5ce8376905b38f428a4627908a189a415c20503c1209e510849f103621f20edcadb0546076a266ce1b07c2133240ac4070f151d264bc858306810a4640a829089f70abc3a482c2864f0c9c27d4815902a123a412c4b30ea90946206815a8447094411147b3955a18b43d948238792135a099c13315bd208611686c68bb318c42a345a58b4a1c3a0adc5d902b60dba40fc17b02e90fde06e83f690331b8c713474180920772099c5eb0f9204ca2e1c2c70b86167c2e8467b9afa07da09aca21093e27344e2813502b5098e1318ade8c3f179c498890884b306ec33d4247848e09622f0cae10ec61f2430f413b8bc204ea39fc73f0e822bca356c9790b061ab2253c9a3094d16ee3e485ba902f04541f248139c7a1e0a3fbce6d09a51eee1c083ff0f151d7e0ea8272808b037402283ec82032b7c3af81008f273b9c26f47919c0e1b923c7cd3f1a8e2b7c26087f68dcb0f3c1f087e28c271d8c0e6879886e734fc1d48adf02a6164211bc2370bfd0a5e140837906e50a5614b829506c517fe15b82ac89f70e2c2ff40f181d603c4372444b908e184c225425589f609520f3c1e704a913f627d84fc862f079c27e4251862e0942123c317048d14563c785148f1b1e3c73347838f1e39920f8c1f10f25037e06f87928477363411d46df9a461e422eacaa70dbd035e06b8ade8b5b06843c6456d8f062b8a2a2c7bb15c5129e4678544870f18841c344a181d6129a202c0eb0ad9036e25084048073036c01c410d8b5a2b8a083c107021915ee423857a832f065c56e457791ba17521e5c57715b101c60368070830b06040c241ef905207ba0a3c049028e082402f808a874b0e941e5480f92c61902331cad90d06198a030cad9028e018204cc09d013120361c084030b710c8e7478e6d1cf104de05b8136836f0c8c0db410182022b7a3c3c0a305a51e0611a82370ca51b764be86dc86330c64203878116b21dd20dbc1b70f0d202e0ea86d6901309cc03e827a900f35c4264437386e604b2402ce6d1ce9200e506881b13891ece4c487b28cef22f42cf88b489970abc33b43ad82be13021d2c3a5075a132c30bc1531a79164e4b386170b2506c60d887908deb1bd43c847db952a28443ed82bc9003268417546279342189a3f2c7e508611ffe55386e68e731ce41e541e383c606044e247fd856e04da3f0c2571e011ce63e984ca884738bc718873908451e566788adb15ba34142f687e08d0f1a1c3ca47fb9c461f8a3fcc1a104351fde0a98d70844b0ac411247f59b1608ea39bcf090e863c2a202c535080a1cda1b8c69f06e11fce69087908fe327ec5d089f68fdf0d744ff47eb944226844ff47e39c721e521b9c37305011f861f2815e846708c4119816080a30144027887c84cf0a9c13347dd967e09d2131c261165a098a3ecc15f1a911f5e2f384968fa7057c26147cd898616423e5ce390f2a39823c1ca6d0f051f0640d87668f7f29b453041f79b0e07da39bc2a50e6d0f461e883ca861702e418547bd8b1621fa3ddc81b14da17623dccf090af23c2a3dbcaa713421592192c06501b60c923dac62502c6168c0d24045859e0ad201cc04500711ece4b1884f12b5134640d8a0d14fe2712266c4cd09a104e609c8ad88dcf29cc37342a9855204fa3d8c353090d0e8656f8a7f07411c3638681c48f5f02d40b247ad8b121a441ab47ab8f56058a34ec8450d391eae0b4837c885b2b84553842c8f532b6c2c78a1502551e964c8898907bd1e8e57087650ea91e861ac8356820329fc080478d8c2a18843c6479f9302259c1f7454590261512319c3970c6516b62f585ac8f3b25e440d887c8f332b8455387548f2f2b8455383dc84b728344228a028233233412d40f981f20462334ceed1e223bf433486328f07206c09d476f8de20a4233dc17b0e0917362e5852114bd164e376898912b50f3615f83cc8a7305bc0b3405993e627d452b4025804a0162267c4cf09a1112e2d18594884723040b343cd8b4a1652186c42306190e16153849884a71e0c3b7825284d3112c29c41af870a1dbc3c1867b04d217340d78593079a3a6a321c7830ede190a268c38509a107ce3c1876f0cf607ca28ac3850a290d461c2835087470e143b787830cf60e8a267c76f0f06133a1d2c76f0f060e921d4c76f0f060ea2113c76f044d0f463b7878307a10eb63b78783075904563b7811482bf1e0c0af44d98f061362005c783001634ec6a8431788960c5a186c44b06191e561c28e4e8f271e0c69c47918f0634da3c7c3851ca10d0e5068aa7134221141a145ad92f216b212dc85904b5016602c84708f1b2b6420f83ea8f170fb459283f48f130584214804700711e1e023874684b7259c55686210c8109363c183850ede093426885c504b518ce22582d90c6515e63a1816f0c150dc60c9828306e215e413b461194da29bc3088ae28f0b)) (q (ReplayFast.packedGroup 6 0xbdc22583d4805726840128aa714da234430a8ae50056297c050865882572a9c30a803500522b940cd84bf00c604ac40d83e8852b02dc13942898626295a015c4bf05120044034802a851308bc1a78a5b05f20db20f4c3510a2d04ae2b4812a804b14fc012412b8622086a08cca1d0db90096207802515b20adc035822d0f9e12fc57284350336148410f82c908ae0ab409782f9053a012c16582030aea1cf425c4025881e00941168ae5086a23442908a6d141e087c36386f10b1e04aa012c40f004a2b6418c88cd064a01ac55384bf15ca10d40f4822d05920adc290819b0bfe20a417b82f906760cd414e81610ad604644c380b9025a0a241018181124e247c001873d12620abc35d84750e36086c525423386c20d9c14a41e9881e009456c83190c410096012843515c9009629f840f043e072c0128ae5064e08cc19e81e90aea060416841e98a7e16a40f4440f92f2287c40d858f06810fee0598278805708bc1a7821b038207543f3802a87d315ec3b685d906250f56572872d06da173452d876d0a910e6e0dc836f8aa6080a19fc56f02c10cf646687b2853316a41f6429585320a5219bc06b07d10c460ea81d685570adc21341e98656072c160412b8c2a1f3c09581e8842f0bdc0b241e98f9e1e82012c32b00490206096808102c904e62208b7f0875047e4bc858f068103a63e78212815b287c36589a905d5029e4e88608812b2b940cd86b480972b6415b806b097e107c214811f03d21a240258202807b0a740b080690595009655380e911a212fc5368ae5033600940748aa715ca066c536803d0b7a234440e84bf014204e44d786e714ae173456f822f0ed61db4139809500e601bc0568029004d02560538095053a01a4014802a804b2b6415b8217135e029c21c86e714be295c2e68adf045e02b432c8273025a02dc04a829d0852009210bc4bf01d2141456c82b700d62b940cd8a6d0f9e234440e841f0d9a0db42e5809f0bd2047c01582030e7a153c1178763148e19641398adf0d4e0a14144812d0172277c355855300060abc30f85e70cc2193424b421389661262063c21302c9009e013819b04f60a1c11282b9025a0464031848908a20fb410b83fa815b031c0564139814218543e787ad15ca066c53688d10a9e08bc3b18adf0272172c52386590bd209cc35382890172182c498868f0fad04e646886cc81870adc15540a183aa13ba04ac0a70dd101de50789a1138900f62de8337012a16f419e833f15ca066c07488d1103a12fc0e58077154e14dc29e883915be02844d780a7091210e41a78a1502c216a41758a6d02d602740c086d10d961a9c52f85cd0f9e009c5418a85044a17741cd803d06220fcc1b7806f10c609cc0ea85470c6d0286553883901422b7a04acad9064a2b6415b806b15ca066c25f80dd083e04e4061835f016e027c14e8161040610e404a808f0d6a09bc0ba431195ca264420c83d508ce0c4423780b91052249a1cdc9770a85028650f80e914da2a9c2de81cb11a212fc1cd80a1097e03a446885bd039601dc5538a6d073614f429b881d0832268424d40a18c5a1dac3b680270142038420780010af60c4a050ca1f14da0cf4572819b07e60284207806f0cd615ec2a4466b8b9a09cc0ea84ee8c5b23442a7449b95ca066c35385cd0bd20894233c46708c22bc2207c56b030220021cdc22f069e296c04f836c80ef16f40e5833d15ca066c468849b073626bc053843902c216a42dc8a6d00de01dc55385cd04e60754277439b893616f40e5833d067e2b9450a8605037e03a4553819b11a2207425f8a6d0a9e1b344d085cd138a08bc3b1876b06da060456f8829013e15ac2bb85a90c4a16e43e7824100de1d7a013c62d1312009a01ec92b055e163401e436f903a103c1b7839b07e51776572819b15be0a8c31e82db03ca05943a180ad815a11ba2dec81d12f2163c50a8340804f009c29542118422083e1078af08ac716a41f94505818e02b4282455f92f223441758a6d0da2187c0b34543952e29a4229449b91a21eca15cc5250572126a284c09104b91416572819b08a913be3e78615061d0e9e15b82ca81d303a456f87c70bd60e843b1429d83820e9a046c08d012a07f214cc29d05320592219c2b7067508c6118855e834f069c31187f28297052c21944438322084c228403d807a0d6a176c32b0b7907b60f682ed05fd0e3e55686ed12b502060528080871b0314096438b80da01ac221433b8a42066c13943358a4219d2154cd470d9207da10fc49f043d069e25d87f3034e1b7a061cad9055202b4061835e828b2b640a287268233066c13d8119059504de2ee86aa8233018c09640e9823203a208fcad9038206fc0b08429026d03a6074843515c903a629f832b103a12fc0748381071e13cc2748757092a13bc56c8a6d1342123c35389310dc21aac1ed40e98a7e047c19585ad154e1f3c40e84bf083e1e2c03583eb130203a4073803509321db41c6833506be0cec04f83a70929047e56c811f065614fc2d687cf103a1eb45368a0f13421b141c544ef9442047c3e7881d0c2a1eb453689a1091e1b1415743a7837e05821c6c58f142a1da443e438b845a207446882af091e0eac2fd8ae4839701a42b1411f823e10d4572411f943e29b40e5832b0a7e234425f838b07021d5c2a1866b092a0cfc42785d7023d) (ReplayFast.packedGroup 6 0xd4474b8ae318ce19ac12583050626069c2af877704761a4c7138e3d0f0635f40fb8e0f01920c443ca86cb0f9e163c38541eb83362b920efc1d5056e18dc56c41b3850608140d941ab95be0a1434440e58a7e148441040c99dce396457184cd0dca398473d84d50a3e3a44291826b0d7e03247808e81076a14cc74580a9069a1cdc3344053954e075415b8ad908960c4c36b402d91d223ac016805315b22b840b1858308d103267738e6d09a63a341a68eed1e0614cc13484d7017b3a0c1e481aa810b14f420e83f4805b23a446888ed11c62e7c475805315b2090c0b680e5047a2b744d08ae307fe3c64570874d154e1dac56d861f106a155c2b4849f15be0a9c2af85670602077c04282e505c6035c0b2812d045a0d3c05483c504ba29740238709030207741de85c70dee067425e853d03ae00b40f54085893e0c8457183ff0cce02141d88165014602f40648347008e05842ae843715c9090e30a8ae0847b0d0c570423995b20d640b385f7088107860dc8ada80a7238c78c832111a22b8c1ff8b9f11da1e2c317853f15c2014c56f87630f9212640e68a6f14b904c656d87cf0b1e116a029c9a111d623a44718f19064223b44688ae307fe1e2c57084910906122c3178b9f00a6238c78c832111da234457183ff0f16124409882430472109c29486d905262b92098c9a115c20d0c169405380a608bc36b855f03c208f40ea88d115c62e7c476862f134208bc2af8343026108f656d87cf141e1b2c2c7845a83c32b841178ae302c612cc074816915b60d3c171855d0cce0ec404280bd047a07842a983cd15b904c657183ff15ba0e640db84a9069e0b8c2ae8667010a1a6a029c8eb11d2238c78c832111da234457183ff0f162b84248847b091614dc29e80531e322b84248847b091614dc29e832115c60ffc0d08131052e1aec0b6874d08522b6c171855d0d86013433380bd025904c678c8ae109223c6457283430525014e36c878702620a5c35d8f1906422b8c1ff816d0d621f3c50786cb0752014c362845a87533c6419083ff0d860d0c1d48adc8d630a0c1428ae315b61b141a381dd05ca1ac435c413182621ae2362cae3008e01340b0812d05c6157405e86668d77058c35c806d0cd51ae678c834315ba0e9c572429395ba0adc1d38127052514a678c86b915c9109e1a18ae0826304c4094829315c90b4e15388eb11d2238c78c832111da234457183ff0f162b842488483091618bc5cf852915ba2b8478c8ae307fe2c94169842702da1dac2af83b105c6058403283a715c9109e1698add056e2b845718f1902c60afc259816908ea109c0b082e30762091435c8ae48a531b6429483130d7601b433546bb95ba3c641d38ae48d732b7415b83a702520a4a213cadd084e207c0368adb0b02069235bc2e307610c1e30e85950b060c1a347cae31e321a3c2af8165078a1bdc252c53709491a962a58161086e19d2347cae31342157c37d83b48d171bf41db84548d1302a412e467585c20bd20fdc55302ca1c040fd43c595c6143c1e2868a86cf08241b3466b90a61c3a316c22d0449187e57087c90eca20d2018c1ff0062075a300c2411712086a2ffcb3703f1177620187728bb308bc3b182da834f069c37a427f95b61f3c06c423384fe08cc2dec0a904c5157e538850b14b9113e50689f887471ae422741af8746135c0d784091cb10b7e16f82f48a873a341a6452b85ca0d1a1bac6a515bd0a5e1418285052e0dd41bd81648a2f1d040b2442b95ba154c0b2819103f90cfe215833e8993288408d44a9840a063c0ff44a195ba06e425f835681030a8c096808102fe010224dc8430a55125e56f8a7f0e661522155cadd097e01ac15541a789b62b746828d0d034d11d6153822f093111a615f87b488cf10e421b85a8888f2884175443b8b1e287c38543f788060fda210c761088d078e56e81ff08ae154a08dcadb041201240f14117822e046c243440f92f6100c0ad43fb869e04b41fd43e995b202dc3fe43d58842106c37b43a982c2152c3a343a19c0e133210ec9af1005074621a86b6818f345c68c821d15b6109456e81d1018d06660b0834f033209ea1c3c76b07090d9e10c835a86af0824031803e867b1f545338600864f0cac1c343199a7e2b7c6a9815307450c4669f8adf1aa6054c3e6415f8496136c68687f307ca057c3c78d3f15be0ea40a984c886131da42508162855b0e5c3c98f0e8407161c24f8494804b0cac01240a794da029a0e5c843101d06562bd81628257163c1ad40a78a92295a037c9810f1500ae29f82ec804f21141844025804e009456f8762804f009456f87c7074217aa012c40f004a009c015404b94ae297c117865880572b6420f806b14da2a9c25f88d115ca066c15b802b135e10e421b8a570b9a08bc370812f009609fc17b835e805729b44688aa713422b6415b8ae5033601ac3e784bf14ae297c2e6822f06da115c3708273025e0be41cd80b70096163c14e8195084e080c0c0873d0951009e013802514da2a9c01589af11a2297c5428a830c2a1f3c08c858f06ae182450c87ad14da163c40d83570d4e029c2af4027814200945368aa7005626bc468802915ca10dc21c840f039605842d48a57045e297c2e5819b0eda1dac25f827300de009c17b846f08d2206c353402b805604ac0128a6d11a22a9c57284bf025a)))) (q (q (q (ReplayFast.packedGroup 6 0x84a0aec15d03220592241cadb0372076a14dc29b0995029e46880a6884f29bc17042cf86660b3a1fcc61d0c3615221f8c41b07f20fc220ecaad0ae109de05c8276881f196448f42738fba09ca1fdc34d0fee3a321fbc53f06560eca1fac857094d0f4646889a10f7d0f363b187c909450ece1c083f6875301b42d38606874f2b7425b863a873306e430242538c86094c56d43938a4e2b921c3c8470b2907c60f88d1701be13d46788cef16763462119c23315bd0e16203840e86b300541fd429195c625e4148403d807a2b721abc8cd0b25039621a80e481d303a4570433d904a2b82197c3a715b90cb61ab8adc83a30744572431b90722b820e5c8cd03950c462778ae0860f20cc57043038b762b8210fc31b043d0c063098ae085cf127c3f54235887e08d433c42e194ba2e7c52b42d38c022b8209cc13915b10a4e196855a82331f7c08c4269906a2b8204cc22b0131097e197856e84bb29ac3ed40bd817a3a02121c53f06421eea11ec01d0032031a10ec21d07b508ee0ea827283f71c8c57041eb93421d720ecc1d915b5073e72c84d283931f3c23641ab8d6e2b8a0ccc171085d062636881c482bb07fc018874e82af06040bd815680e7172c572819b00e5009e013834315c105563bf8ae081af2b843b1879881933c3479d863281132b9422c8b3508a900263f48008805b0cac2ee402793423c6456e8089004e12fc0168ad9056e01ac0f58628805b2b840168763154e1f2441a402d91d22b845538615005a155c2258312805b2b84474802d08960c4a016c8d11cb200b47038d0515ba02242f681f102aa33c427a8d0d0fe635343398d530eee08ec349800b09ee13f44718f1915be34fc5718199080619ec7078e2909fe0d441c9878318ce2e7c5708aa70abe185447588e9070a009c25f81b90952191c0a984a11d2e23b406488d115c62e7c56f8ae1154e157c0448615070a2b7478c8027097e06e42548155030206ac0fd81c9031207ac31440c982ba08f4036806b0cd631f418285c707a205b40ce86e503fe398473d851f039e059406b83c9045a3a3c79d8d7d04d63b9c126826d0d7e1354745834d019108f678c8add097e07ac31441cf9e32073c170832915c9073e56f834f02c2028c16a808305722b920e4cadf014608ac12f419991a22b8c5cf8adf15c2022456e8f19004e12fc0dc84a90942238c19588ed010a072405480a302ca06240cc41c995c62b7c553855f0c2a0e141d883b5018a04b412e8ae515c6157c1da8add1e3206e425483b1018a05941de819b03fe0724347419995ba3c640f5862883132b8478c802715ba234457188ed00da01a4335830502da0584170832915c9057656e84bf02d201a42e3819d0c5105564748ae1154e055418988350f9d05562bd8ae0823b2b8c05583b1021726842af40c99dce3bb4781853304d2135c73684d281132b6c47588e915c21f3c56e8aa71e32009c044849101921dac41a8ad900d60e9c57240c9954e28540b1876901d219ac52788a71405022656d8a1511d623a457087cf154e3c64013832b11da16b424c874d149e0c4c3b48a03114e19aa013c02715c1014e45e8484804f00b446888ed173e009c029868115b6163a03cc75b06b5014e3b18aa715ba07ac4228f1903722b9425b80530ec62a9c0ea86d680a7014c78c8add037212dc55381eb14e2268426e8a5d09c2139440481e280a726845068a6f14ba1a1421a83db03c6014c03c816f076a0ecc4c0881d021616640ae408388020fe437b4079810601e413a4053811201fc13a402791d623a45538add03d600b442288d11e32014c4c080c903722684506825b098e0c1c189815511a22b8c5cf8adf154e23a401688eb00a603244d08981141a211412d830706262b945128a2b067a3c6456e81b907f210040f588ed023a2df43e285570596009c0c48a630dee2974342853d086a2082013c06d06062bcc01389830c9622c44858172823b2b7456f81b903be0b2c0e7820b04b2070c03284990dee0a040d0851b0f0e09d40cc854b016a10dc08e41cf906a2b620aac80b03fd047633a855281932b8c2018981108a2b6c1688a150f9e163c0aa87a90b62059c08e861d05cd014e78c8add00a62b6c57284b711d22a9c0f58243052603240e78ad88193238c4768f19019201b411e81d685272b6c3e7424383be1f3a11ec4910ce21e2a0e7c8350af60c4a0d3c51b04e9032656d82d10cd61b2c18240539aa634fc26c8adf02a613e44748aa7173e2b740f5802d07c2386c6828e0711c63a5c4688e5915c623b478c81b90bda07c46a58d5f1aea13f4289835100a60a9c1518c671afa092c3fa81a70d261ddc71381f71c7a383c3c181df1342096c26384a9006207fc3148ae51df2073c03687950cd60c441828313070e157c41a81a101922b641f88f3b025208b419d40539e322b740dc8adf11d22a9c4688ae3173e23b44d0825b098e2b940cd80530952075c0ff803100da08f45728aa711da090c189866a84872b8c56f80ab0336157c38183b1076a0724062812d02ca01fc1de82750a4a1a3a11ec23d1e7614fc285822d086a17ea11ecadd11d22a9c01689a104b6131c572819b1e3206e446888ed11c62e7c02981ff041a075c036803109522b7c77c8a0d1cb2386c1f08e071aa634fc26c815309f234142f681f11a96357c6ba84fd0a26) (ReplayFast.packedGroup 6 0x40e082810310f5121e55385b0803f12dc21a801e88631464280435d8bc6234c243401f8372007a03dcae500da14840cd84310342185430e861b15b20adc03d86b106ba1abc41784b7073610d422b46af80da131c39285c2886310c43b1436f90120dba1abcaad06ad10c63e486af08611ade0db82b485170a2c00346819a1a1a02213caa7084d07de6a981f6885308bc21843e995b210a41f481608d5f075403687210a4e1ac40dc82cb15c9149e42285268c631f8c32043b78c422aa4318431f8342126216bc491059502c618f855c80f72b6405a807b05ad003e05886fd076e003a31ac8190c690e562f88394842b383c35741999d023a0c0cc83c7077e08520fbc7d903ed1ace0cd84c50b851ac656d86d505a11abe319840e8d532b6c36a80ec8cb304b432c468f90821a3a318c8e30c6103be0778ae483c32b740f084008c87354c0a98738869b0d347764635902618d432142a982a60aa20fbcd5b03ee054c3a841e5837207921bacadf0ec60dd2318c96b0c611a6e5228a4b04d1142619084070a7e0a6204bc0970a111a4e0b0828d05e91a3e40885468d1b1ebc13e468992f215b22e2c3211029159e56d81b9093e159a00fc49f003d145641683790a29086e30a856915ba1f9c10d45bd8c2a1f143f2408395c61bdc04183bd0769119614285bc884b340c212440f9026190c1bcc5c51c45018656c841f00c1092e096827d0172103a09dcae311be04ea077c4c7145e2b7415b819b00be170a076cadb143e1192074c0ed01de1db407440cb819a032a02ac24b0fe61b7c38883e48067015401983790ac207e22e1c5c315b907de69e81f71aa61f4a29cc53902e91a162c880c70fa51a0e1d681530ea10d361a682131d15089e56c8c7d0c8e089a340c7f30c46045233dc7d30c46130a21bc43705f2183233ccae5096a0222338c559086519a62228ada89f724bc39f84fa866f0cdc1c540cb833e032c0a546658a4208b42084619931e1862331c4b7073519166a981531ab620c208ac1150fe61b7c3888816884b187c68686df084a33c440b437795c6206c53f83770219079e26c81e68c8738fc3c146419c7e1e3228ace3f0a2918ee71e878c89ff1b8c27f46338dc638a2301c69309fd07de6b981f683e307c46a540df81be352a260c0df1a99002e06f800a84a7094c26044c384a6130a25dc2531a91092e12584ba89b7092c26d4115822a12ea29ec53d15b917fe5a885fe86b300641ac417392ea05ca220c44115b1113e195844e8bfb17f456f45a58b4a2b8225ec4bd15b908ee536823a83ff238c0ff40e781ce180a18dc31b15c1006e00d8adc8c63210c320462f86fe06aa0f5caa703d512b63cd84ac8c530d9c21541e789ee079a2d6c8450c9d079e2d681e6895f216c257461f822a136a1eccaa713420f62257c5a3095d0e6621a83988c27354c0a9855a8c0b0b941d841e1804a07821bacadf0bd60dd20b9c8b90d5205ca301c3830f0d0fa656c841f07d117fe2cd85fa8b9f1cac19443ef880e0c841f742c186420b021f4cad900d60fa22d0c0970081142e0ea821a894b1ca4301449595ba0864215431b954e0c6a222cadd098a066c20082b700d617fa215cadd056e173a11ecad90b421f9c22241078b16041c33240f59e123c2c4ee86b31a2e346411e80f50f722b6c3a585ed15b9056e2d9815a83fb2b7437b81b903f91046285853f086a14020d5c4110355100656e806b098a164a152cae505f21c5a09cc0b9027100de1c18a6d15c500be01b802f08a1008e28882a50802129200fc3210a7e125200dc1b90046007c00d84b70855180656f82a305b517f605582d48bef08bc0d087968bbb2b6c50f858508b5175e56e8ae5096e01f22e5c4c7096e1fc22e3cadb141e07122e1c5ff03ad113e424844e8b7716ec0d8834315c116ee3e78ae0852b0e4c14a45b193420e22212cadd1a0610942b745ad8ce61fd2220c695130a11022c0c9810b7105760ae8adc89cf26bc1c984e7063906660cc80bc81832b6c2c0866080fb2b7457283db0592030403e4231887e08c2286c403053113fe27f850d0b8a389a1f2c24b07c914d629a853b15e116ae42285c28b4b2ab41834595858e1ef42fe459395ba066c34645718a960f7a2b7cd0d0fe5157e46885cc89d30e4c47684e90db50ace15986628ab7357c6ba412b942a04aa217ce1b07c21fea20bca6d0bad03d639d842e81e703cc07a42bd903609d207cc7d5152e0af207ac0f501f1057e6828add15b633c40af423b94e218441d84205882e110405c823a831f06043578ba3139105760c78205010d01f60cd8031066a0cec03e815c8a7b066c03684dd05961fc2299c53315b911962328ada8a7306040bd845a8a6713140eb4529851a06aa293caa70e29147e2c1879c8393072456d44ef9d020efc74144e18da210ea229caa914161f544b78a6708a5107642c841c89bb01b4263872503ad11162228ad882bf17b40af44d787261372266cadb143e1b543224215842a2bc2265c8eb0b5511962c7845a8293052422f84650d0512f615b819b08a112a60b186310b4900ee01d8ae0894f2b6c24f820503b9019656e81c100ca0cba13ac7430ecd088653786d51342200a0ffc8d104422b8a043cadd03fe2c44100407b80f6021c13a442f8be214e406344279342109a109c42f000602f20c8cae1154e)) (q (ReplayFast.packedGroup 6 0x3a41a2843a818f133408f8e59024e34146338cef07ca0e3426d8add041e130421e8e071afa0c5c5708d3f0ce6351c3fa860306a2031c570868f0c2a15ec189856e818f31fc063821503fa047c571834d143e1f3c2c78add00d60cac15b80650336039c15584bd07d21bac14683670cc219d41ae868c83fb01941a6811f15c6039c3758add03360adc6a9868f096e35f450f87cf0b1e3a5c55389a10d3a0b440748661086e3be436584950a960a340b08387096607f433a80271146227c12543eb95ba0adc07382ab00790f363e784ef05a10e1e72c8d5b0a3a3b9c1c341ad9e123c2c2f787370c5605bc0d6438d95b22b8430a868f0af60c4c2b7438782ee3984197ce6d065e2a9a1a6c4cd15bd0cf65d18a5a86530dfc194432f9cea091e1d884110a4609ac3be8531069a13ea109cae314da102a0d6c42304261f8c73084731cea09ac1368246821b0fac1a988ed0219049e5708127154d050e22686d315ca0e0437c8665028606b45b984aa824f0e3409384cc83fb0e1c0b14127824e0d0c570412795ca140c21a8add033612dc0dc853f15c20e341db844d07020cf42fd8507024e10d456e81b90c2a0f342eb412795b20cbc0e1843303fa049c1f84503908a1c52261cc671cc2398c72c83a1023e164467884c280a7162c029444d95c617ac2d34431934a27e219ec50308610b360928a0d0f920b3430e866b10a61fc438f8240859b1f243b287a3089a0cf430d89a5059a1c643f7449790a627e2232c46515bd0fee26a83fa8823201424b43b19cda11120d9c17f03650e361c68ae315c20fd4506881b12f20d043a48aa70b4e0c4c31c865509310e36572852115c22b7c1c08411141a121a131cadf04c60ed41c683b080df01bc2ca45a795c6234417745a3804a33c22ccc7350da210ea270c73509c113be3658190887f08c435b43f3944a18221e3cc6718fa089c33d43a9803210fa1cac0010965094e414824a83331db44758a54829f0ffc14683f2818f319c06340fd9d023a0c2778199078e0ea2063c253029e34fc6338cef00aa351c56d8adf0d060e5407e80c6872b34fc6338cef00aa351c56d8adf04a60e5434140538d221674029420184120802059c0b302c9094e69f8cef04a6147656f81530ea10eb669f8adf075a14722bfc22f007515be553803a86c7037c21e4347808e0d8c1a342ad98ce2b6463e82ac844f319c113453999e207ca297c8450bc514760a9883089531a3c254430d8b62398216ccae106862b72148c2af0521047e40d8a1f023d032678880c8855b191c12642239df214c477e8f1305b2088c156830c848f19f47738eed04ae13dc1a68246899f386c26744f79df214c226fce5909be39841f087e289bf39b42228e75092e13da26ccefd04463c4c26f40c9897603221cbc5431dda3bf478982d904460c341cb8f0d09b2208c39b43c190320f0228cc14115b113ee13884fa898f0c34111438b83aa0e2a107c20f00a90ebe78c83ae88d721142db407d898e28bc03e43db95ca066c29083db08ae19ba1e4c3e10c750f061f0882c87770eec1e08af0869b3be45728f111e263c2478585ef1dfa11ac1a643c39cb22b8c33e85431d023a0c1e484d307861a141d0406195b203740304513898a181a27dc4df0445083e311856e83330664001820e848f09c4123449d9dda127227cce1b07c2144a107ce811d0602f41e383bf041d10be703842e89ef148c135852d0efa09c47888247848e137e1d7830c89b3137c787425784ae3c0a25dc6bf0a5d127635f8f02892f39ec74844459cf21472005c00b09f1110e26c84f8887b002c27b42719e7609c216ccf3b05b10c3679d830c886f08a429c442787261e12206c92b09f50e6e21a85fe86bb110c56e43598d662b72177c68915c503a60748ae0859f00341ac42c98c3a1b02058c37f01610a9621b8ae4851716f457042538516094a011c49d00450a8631a84268517015425d412b82562b6a128c6530d25056610382a105620564145421d8b4615fa0d1cae5087a0a9203dc07b0a4d05de703817680f701ec29f83ce80f71d8c03d8ad90f922a9c1344147931e0bba0a0c98f116101ee1e7807b086a2b9203dc14106ba169c10e881b14fe2b9425b819b0a42283416483db08ae20a42cc807b141a066c25b881b056e03744228251028e111420f806b145e19dc206839b02de068a0a3c2ef116227a40a3876684a326444c384eb0ee209420a0c331043a0b3c57284b70336148422b814086bb08742f88ae4843b0f3c2d38adb143e1f1c36a85bf0bba1b5453f8ae5096e087450f881b0a32125c2a4859901ca0d722d3cae5079e169c0dc8ae3056e10d406e83430b82166c2eb45c18b820eda2f8c01f079d169e56d87c70d5110be707842f1cc10dbe4b58594846f066c11b4141856e14840cd81b9096e19c42ac80b5016e0dbc0a086a2811b1a640468164816702cc13e420180be08022b0c5d1116220a4252443f80be198a1d4c561074d0b2e0c0823482ef383c217417580da169c1654147917e22f40a38578828305840a0817702e9031e2f8873b018d04964d1812486f318ec1bc864086e30ea41b8418d887e06322f1ca2f0fe1109e70d8819084d16c67088e230d0d133e1f084ce8a33287c175435d95c60abc1ae442787c2204a1e7c763084d031e39780c6820b381c3c883cf0c81) (ReplayFast.packedGroup 6 0x109c3e040f383aa002456e821f02de34fc63384db1a0a083c6a38adf01be19cc57081770c8a354c6ad815315ca035c1f580c7100e089c6be85ed0c863844319836304aa13fc28a836915b2191c63e81ad19e207cc3f18379076212840dc80230c2a066c15c822f1cb23984208824f039a06cc289845f0506112407e8277066e03ca0e6c16f1a7e2b7463384db1a0a083c6a38adf01be19cc57081770c8a354c6ad815300122b9406b83eb018e201c1138d7d0bda190c708863306c6095427f851506d22b643238c7d035a33c40f987e306f20ec472c8e610822093c0ea84a1017a0edc0794121825a073413b898f0241073656f816508ca0b3c1d5850f068e0582079cae115b2185477c8e9704d639b43be8e750cfa3bb477e80c9131e03cc3dc41ad89422b7c12c8add0372002424f80d707d62b640cd822f06420ffc050815d0a66021c01e80b303a60d2c29541a79c2218cc28a864702de34fc77c8c6711a2238c4748027060a396474b8169081e0ec40d6837d0a7105de0048ae501ae05bc56f817702de00244d082e114da2b7c57280d707d62b64570861504b20ffc25080370a1600f20bbcadb02ee2b8430a803a82ef0fac56c403794e200dc0b9cadf014608ac131416f879e2b820a1c8e9134e0c72080c10105f904ce262836c824b0fd43d5412195ba1314303838b073d035e17183288153066c2ae82df04a501be56d8add0036159c0b240559c360f02004c05500de00240548ae10a4e08bc4d08a6f028501be57083cf01510026054837700de04cc02a8ae10152035c5728381145e08b442287c9045e1394276825d154e0024092830107360c7c0fd871d09d616ac2f2833902e60f5c2568af280df2b8405486b1026601bc56e8ae503362b84553805509e202a43e48177045a035c422822f141a29bc4d0868f0c4e10c424b84b302c61abc18281210bbe10842ea891b0ac101be02a8ae101521f240998add02ee2b940cd8b4301ae21142cd86b115ba07444148ae5096e10d429f81b9073228841bb838103ae078c036816f058e01bc28c417783aa0adc383842882672b841e780a88203211445d8a250ba101be080806e824b0c042d6410795ba0824350410190860dba06bc0d7103602a453f812515c21ab43e485eb12f201541178107045a04cc080829a824b035c46880a915c21f2402a822f0ffe073421640d781ae02a45708125154e0b32092c0a915c21ac456e8055045e2b8405487c9154e041456e8ae506b201a41e781a30ab1041615b87070945035e570810515c614fc19380a901ad041605483cf15c1031e6828add15b2191c1e340a981522b841db40a980aa2b7c11680a915c20d0a054cd7d18ce136c69f80df15be184c3fa81531aa62b74682820f1a8e356c3a88e071c1e18cc092817707921a3c0828363062e180c28a8e9715c201541178aa71342031c17083b115ca29c45368e591cda398473a841104d609b40d7808307b2093467883e50785020e56e819b056e08a459f822b0a9601940e1834f051a1bac33a801b0372008c1d48165074e02d405481a7010506be1e68ada824b041402a8ae1045e2b7403582b7154e031c092835915c904965538adb03ee04941e64105839e2b7c0a98d531afa34fc63e8ad90c8e381c56e8c6709b634141078d471ab61d4470782270cf6164437284c301be184c3fa8633020a2b8430a8363062e180c28a8e9700aa08bc553856f15b633c41d884110bda09ac13681ae839f2b842938add097e381c6be8adf02a6354c69f8c6709b634141078d471ab61d4470780df0c261fd43198c7d15b2191c113867b0b2204143728ae10c2a0d8c18b86030a2a015474b822f154e26842b7821b05c23be456d8cf1065a0ec453685ed055a39647738e6309aa0fec2918411048e3bb4135802704ae13dc0e74309867a295209dc26b0275015602a8ae1141a121a09dc26d1dce04ea168cadb0d960b42126caa71e323b9c09d405595c201541db42239342096a109c01d075107de553803b064e0b5c57240f994ce286c07c413b9dda095c27b82711df21362093ca6f0ec62a9c17083f90ea9015602a8ae10685031e571897911a2084c40d8a6d0276088a02acae1154e049c1848319018e2b6c56e81b900aa1004572405595c2049c1e78e07018e2b6c56e85ed18ce33c402a8d0507ca35f40fb8e0f09b613043ec83e30fea18cc6a98c7d15b2191c1d281050f2234fc56f8153049a398c208843d09fa180c28a8e6d088a3a5c135826d09422b840938ef90d1e39b473a8aa71342112c18982e114e229b42328e590e6e134c1fd852d0fc23b9c1cb431995ca031c56d8add19e234146be8ae10372049c25b819b06320adc00d80650d32092c1e78ade8633381c2f68c6700aa0f940fb8e0f09b613043ec83e30fea18cc21e84fd0c0614547368177079211146a98ae1154e3a5c0938ad918fa191c1d283a11cc61044135826d079e06ba184cae312f229b440d88d10276084c111ca0d0a9e1b343b589110ed2147c18441af9cda01541f281f702ee354c1d283a11cc639d41f08e1b1c0e2b7c69f831902a6150c0d78eef04ae088a125c25901ce1a3414686a4839f39b42a78ef9039d06b672c8e6d035a137a0e7c1cf072d031e570834315ca0e340638ae10d1e2b740dc84b7056e164c1d3806d041a07f63e78aa70cd6))) (q (q (ReplayFast.packedGroup 6 0x2b841ec8adb036e15544108adf0ec61f240078ae1004e006c572852100ae08dc00483d915b606dc2aa882115be1d8c5538306801f1eec02a8781036a06342408809006a06040be816506ea003a02bc01b0a7e149c57040558ca61eea026cae10b4a1d8a023c66b02c500de56d87cf01b211b43b7402795c2002400d82d915ca08dc1bb8adf0a4208b4370819b0c5a0adc19a8047004e10d41ec402785b22b941bb8adf15c6002400d8521046e08b4370819b0c5a0adc19a8047009a0fd450787cf15ca066c00d8aa713420f6425b83db004e1dac3b684b300c600da013c3d9096e2a9c3e7819b01d2064401386cb092a171a026c01f07b1011e1438ae503362b6c00f81b701b608c421f855502c2194c16f812d0aa6013402f80ef008e150429d82970116054429a84b10a5e10aa023cadb045a14842808aa70492091417381d880372b84553801a80772b8c56d827f0f9e1384148401b95c2006c57188d1008e00ec56d805515b2153c3b5876d02490156570804700762b6c3e7816f00362b8c53688d115be2684507838915ca2b7425b8065056e066c52b8a5f0b9a012c117876b052a202437586b508ae0234096829d072a00da023c34315c100ee5728ae100362b8c468803b15ba0adc0cd854f07ea1db43b58313057e172c2e1806d0e1d00ee00d8ae115c6234456e8ae5033629b44d0854f0d9a17345428a830ed61db411789a115b2185453683f5131e0afc234831301fe0f2c10286950c96193432e818b07e6280a00dc01b0a4e2b8201ac20115b9006e57083430035009e4d08a0f00c61dac178871b05d1006e0b782d900120c8456f8ae5004e066c15b806501ce1bac00d802715ca01940b78adf01ce1bac16c819b096e002419083ff15c21f3c01d8035037e0a7414682b7001212443c581a911c618842bf80a8806b05bc56f82d915c22b94013806501ce0adc1d384b70b2601b402380350c3a1a3c18981ae806b03a401a82bf05921a3c0b1401b95b6159c00d82590ae60a3416f89a100de02d41258273045e0e4c26b83d10105011e375819b0ae6083400081fc80770adc08384950b1e198201bc2b70d32041c24a8569053a03043b685b4804f0b640138ae115b2185456d8035131e2b9400489a10076283c257876d008e0c442a6830506260afc3f680010a8e15f42b28a25006e015424881bf03820a74098828f138201cc52f405595b2263c1d3817500a900de2298037071d015656d87cf15b21854507805504721b443a981c480ab2b6c2c48078806f258457982fd06c9009e01b8ad9131e2b8430a82d915ca06e4013876d11d617e4265830900aa075417d810480ab05d422080f905160402013cad90c8e05bc63e8c6700ae057c01b82d90bda33c46828adf1afa0dcc70884db1a7e037c10786731a8e089c1d68e1b103216c41bc815306c6095427c80551aa6133c731841102de0b645728ae115b2185456f819b076206e44c780f9076e1a3c74b844b0a920c4c05382e11cb2298c1fd813b004e088c18485571456289426e839304e6182409c405795c22b6402b40698d1e065202bc615007612bc3478312806f00dc02b806915c22b6c074861d0a92283c0318adb0ed60bc4365870d0dad01a601b805715b600d407489a1141e018e15f86f280af002457280d702de2b7c12c806301ce015a031cad9006e2b84031876d0ed62b84254406395c200dc30a83dc80af161c0738788808f0adc0508ad8806f05bc56e8adf15c205dc0048ae501ae0fac01b8adb0f9e2b643b5822f1342028402b8047025e0a0c2e68a7100c60604076406395ba2b7c2ba8261014600f2023cae102de2b740bb822f0ed62b7c0048ae501ae0fac56c803715b6009425a819b0f9e02840238057134201a40df81c1010e29c4031406995c205bc56e8177045e1dac56f800915ca035c1f58ad9006e2b6c01284b503361f3c050804700ae283c4d0853300d2018c53880870872163c21b408795ba066c06b83ff007a0a3405186050165018e572819b096a0ffc52f85cd0cb20bdc172845708de10e4066813280af12bc182404795ba018c0fc8219025500de004832102de2b740dc89a115c205dc2508adf15ca096406b83eb15b21dac3b6822f096a06b404380f3091600dc4688a6d0abe0d5c09083a3094e144c1418355008e09e40b08057029d00de56e8ae11dce05dc0048ae502de2b7c117808701e6122c0ea83690bda054c6be8d5301ae0fac56c864718ce34fc26d8d05041e351c6ad80c7100e089c3218e1118fa06b467881f30fc6037c33986450c660d8c12a84ff0a2a128430a8ef91cb2398407e803704ca0a9c120403795be2b9412c8023093e0ae411780d706420ffc0908a71006e1194119816102ca011c2954133851a199a090c9a115be2b9412c819b096a297c2e6813308ae20a40b282cf02c205a4189884d080903f61bc88e3004e3a5c197408795ba06e44d084a104b2008c0cd82b901ae0ffc0ae8087007a082c10380a3070602cc1dd802106c20bdc1728709062a0af433340f39a0a3b9c57081770eda1dac6a9816f1a7e2b7463384db041e351c56f80df0ce619140a9800915ca035c1f58ad918fa356c063880706c6095427f85ed094235f41138643034e0c840dc849f13420964011861503360ae411784b507fe0ac40798a6d0abe1b34090802105ee) (ReplayFast.packedGroup 6 0x1e408640139d2e0352007c01308f23b9c39b8ef9001d046e1dc80c88183030400441179342200a00cc009003200740204115945e03ca087cae50326043c34f40eb82f215d2048cad901d618dc3e7408395c60e0c04140298c26037c30f802918fd00360068090819700340654059801a016207ec00d01f9003e006800e822700340a14107801a0662064c00d019104060068396814f003405340ff801a0a2207cc00d05c103be006831c8097003402540e5801a1b3206dc00d0a9d03465718e57042a0342046ce1b1c0e0f842f9808c80832b6c2a9804081b310942d1811481af31f432188170f9e33c2069c7431399024e04983fd033d03462048322819f2b6c0828adf02fe20aa063c8290e5902d615780c70b3e22f405a408d8c620232062c10515ba2b841a1408b9cb239b404540a19aa60aa203ec22900f9025604a8aa715c102564228714812307ac570407d8a520d3a03dcadb054605ec35e405d99e213d2026cadb00320492022c0d1019e034a00bc37b002d010e20381008083048456d403d8c220312019c37f069d00ae6828add020a34fc0f8401f931e0aec077400d801a149c570401780662b72009cae50e8617a406b8458801b0034572401195ba0aac15b803c801b004c29f8009001a08b4279884515be01ec0268a6f15ba00ac56c8011001201ec56e84f3009a00ac56c853f0bee2032008cae311a2206c2e48a0d0bee0e142dc400d95c200240098521086a14fc00b8011003e2b6c4d0800d04b206ec11a8adf03021342006c53f086a1484009800915c2005c19588d1003e2b6c0208ad9008a00343d2850113422a9c40d8a6d0ece105c4018a0d0302010c00082f90346173c33c8add07561f9c0aa805d11a206843fc82d3149618f409b405d8b72160420a80f90ef618f2021c32b053216a40b0839101360abc00180da80232b8c410880d07ee2b7c0d08ad900f61d8c3cb8adc801b0cac1ef89a1103629b425a800d0022038c02181bd0526143410182990b020d543078add072215143068a210fce105c1578135033a27b40504045803e2b6c009853f1342002440d8a6d0656148421a872b07021bbc30784470ece060411a82b50b52017406d863d08990106009853f13420024176825f0dde0ad450682cb05d5007e00f8ae10026009456e8028803f004c29f832b11a2002400b8ad90eea0e44499801f0012005c009853f15b2234419583b30eea26045368061086a283c29080d9134203e200fc5d304422b7a00bcae1009a041c5548adf01ca072c571401380262b741a18ae08027004c0828adf15c2261c0728ae31552041c24d4013820a2b7c29f800915c2039457188d10026000400880170e5629b4020801f0582171456d81a115b20114525806e808b175425740418026005429f801700121cac2b88991020a2b7c21a852102620cc416e882901ca2b8c53682f511a201040828adf01ca2b8c40d822d0a4229b44688009096e14fc56d82a3037226844228a0d02021d6408d83ed008a18f40b281a106e22b62020cae308d6105c4d082af012a1f0449381170c15004e0828adf01ca2b8c468884501fe21140828adf01ca2b8c4688ae1045a066c25b8521086a14fc00f801315b60a7455383f50f6e12945158a2500fa025422b811310520adc0ef82ff15b21f0c3e88187058601040a6816d1496024207fca0d14da268407f89788123189428540418012041456f822d0a120ad4271805b012204b40c2804080270024006801301c20b02098c10515be148421a853f104212dc29084350e5a141404f81ed03dd04be1c985210d9903561db8ae08103020456f405d837a0172069c0d501a60aca093c22f0d3d010e0de80e300850446088869680b7038c02d41258aa6041456f82a303721324090c10515be0a8c0dc83490a2d043e152834e82130a940b0410795c21882081c09f0111031638480c50475032e52f836d05ee2b92050c1030826043c084887a8127067c20d80ca80b329b405087b70eda237c02c408f811e024a082c07b0011025e56f810b012d04064c0840315c603fe40d815a81fb19b42a7405b8666070402d40918122168207cc81b0a8a1aac4e6407b80f62b82079c9a104b503be4c8898707dd036e3a180d995ca17a433c80d78326085a060c36b029502d62c6848481530be419f40a1857e1eda046c47308221024060400b9aa6002c30b8362801f1df425d800e8037386c186400f811a02842634009816a006c29f800f15b202d400d8ae5086a02a42908add01ae0024410801f15be2b6c18d40a981ae2b9400d80b5086a14844108adf15c21d8c05440d78036036456f822d01ae2b6c05a8ae315ca10d4290800f15b22b8401483110f9e2b740ea869b0e5a0cec41480b90c31036606b8adb001e0c6c56c40d7803602d45728009003e0b62063c2af0e8a1032060ce590f9502d6570852681672b6c2fa818902cd02a60078ad90605028e212861f0d01028678883ae811b3c64138408b86a21112043c2a70931020e0b98ae280f314fc093407385ca0942037c56f15c1015e3e7859880ab0084167403584aa13e2013c1e709f1003e013801b15ca003c0048243070219942f08ade801f015c013801b0012268400780351342107457040358f7621243278ae0801f2b9456e819b056e006c11b8009004e0ffc1c0852100ae)) (q (ReplayFast.packedGroup 6 0x9cc0198ae100120e4c06e8ad9004a1f9c56e802d0052025425b8467001e00240628ae306fe02ac201811d012e040a019c0bd0cfa127427b8ef90202176c26980c9074203d406b402f800a0314570800f0012037456c80250fce2b8c016837f012a0cc4233867503aa2b740cd80290002068407180e1015609f403f80bb02ca02fc300807515b601c42bd84510626021c0474017876a199c384881d013e0db4004800f15c2037456c81a1154e2684422876702161154189821d0af1001e5708009001e0014571802d06fe025419884670cea037456c80250fce2b740cd81d501c60384055840305c606ac05886670a1e1444414898f000e00cc0048ae1001e037456c8ae3005a0254055837f035614442878403004a1f9c56e84b703360cc40ea802f0062005c23f86c2806704b413e827b017201fc05d852505e6059405f83bf00ea08440388450800f2b84004800f01ba2b6401287e715ba02540168ae301560dfc0d5823f090608bc003402d95ca003c0048ae101ba2b6404a85a904b22b6c0b680070eda01a2012cae1154e0092014caa715c10096570800901ba2b643fc876d0ed600942d4800103420c3c234865e804b00240078ae101ba1fe43b5876d15b20254572825900d22b6a011cae1135e1bac0b480fe803b003c00886130052017406f401582a6003a008c0c51a7d003e56f80c4801b386c002c00515ba0d0c570400b820a03ac56f400795c22a9c13487ce800b001c56d8ae1154e0014347857b062609a43e74007802200240068ae3020a2b7c57081531a7e12fc0128d7d19e229b440d84f51aa6037c005855b0fea095400a800711a231f457280d90336028427f800f00122b840068ae3004a206c536801d13420132007c00f1342010407782f7072609d4237400f80262b8c73684091cae07a4773852315ca2344536849f1c0e03441358aa713421f04097800e802b00240828adf001a2b8c5708a6d052623445728259002a0e4c4d080ee802b2b940cd810515be01540844011941a121c570400d812a26845708aa7001a03e457080050c2a00441ee84a0802303540048ae5080604141498adf14e21c0c0bd828d047620740558709007a0cac042817f14da008c1518263010605941a786eb002200b41de809f141a19e45788461031d0036004810515be2b84149822f00660034572800906fe00541958adf05461bac1948675141a2074040877914e21d62006c0d50012041456f82a315c20a4c11785fd0ed61db401181b9097e0cac2018005001a0354004810515be2b841498033054608bc2fe80ab0bb2008c25f832b080623a401b828d02c216a414c80850ac6026c20c81650dee00f408980cb15ca0e4c23b819b03060894578400d8c4a0c4c0068039020a00dc56f4039851a02142b1858308321bdc01f806d0ed20692006c009020a2b7c5708313000a1dac312800d047a0554328403381aa0024006832b0156100c00282a3094201240198001006e0a340b085a90ac61544088861513220c2a019c0090ed61894189823d0ca20552016c159001100460048adf15c602ac20183c500660b52006c00901aa00b41c1837f0019001e0088aa711a2001c57289a101b61db43b583d907a619a2008cae3012a0354004802d06fe0e0c5538ae5022a0042006c009006e0cfa003cae506860782002c09501aa002456c80dd083e0cac03c8adf000e003400283e7006e2b6c3e78adb0b1e287c0ab870515c9001600281d515c6234401c82ee800f002456c800501ba107c195807915be075400380e7013223b401c82ee800f03540048ad901ba107c195807915be001415b8add092207fc1a9877515c60e4453689330076174c00340398012196c31f830e800b03540048ad9000a2b8c04a840306561dd424880d500122b6406e841f000a02541958ae300f22b7c00683e7006e03540048005012a2b6406e8ae3083e0cac00683e700f22b7c56d87cf15ca1c140c080ec806f0964572400d80122b6420f80dd00ce04fc07b8470800b0354004806115b203740a2841f15ca003419584b5038601e456f8005006e0a8c003822b013a02dc16d8045027a059407d82f70eea14dc2448093011100de0048ad901ba107c57288d1028a003419581e1000a035456d8a6d0922283c1a9879f006d001e06a800915ca037420f832b096a2344536825f0376206c05486eb07ce123c04489310d5626843e04005954e002456c8ae501ba051400681e1083e0cac03c8adf11a229b40288adb00ae00140048039023d001600286eb01ce00ea002c0d500122b9417b800503c22b6c3e7827f01ba107c195807915be070c25a88d114da283c04481c9016611740668463055e179c1c887b1018214dc578828102920a7c003873d0b1e0d6a02bc00915b2037420f8145001a0cac03c8adf15ca29b40288adb00c20594074805702d2029c2a4855f024d015e468810f07260392028c0d500122b6406e8145001a107c195807915be2b9446881e104be09641f38051023200243e78a6d1036123c17780570c9218fc18787e901690146004881b14da036c4d0876d0ed625e41778a0d0ed2200c32b882700a2071a006cad915ca23445368aa7001a036c4d0855f15be1db43b58127089e0024572806102ca0bdc56c841f00d6268455383d280d72b7403584c5033602bc1af407981aa) (q (ReplayFast.packedGroup 5 0x144d08aa701f208bc0038181022d001e007800100120314002881b0546268450681e50c7a034a002ca6d00032b84000834315b90006008800f15c235f400080a1000a34140d880a318fe15ec3478aa700222b8400783131afa000405080051a0a028c63f85bb0c2a1262002c34315c10006570834300162b846828ae51dce001c56c800118fa2a9c002868f0af60c4c13487ce801702540e0800a800b005400880050012004c007800d1aa6110c04a8d7d003a1fd401a8e590542022c2918ef91cda2b6c67882a30bda205c00b864304d6006c3be8e7509ee040426983a1093e013c06781dd017a083433e85db0192014c3dc4001801e002406a8095096e066c0008ae300b6002c00c834315c1006601881d50d1e008456d801904b211ec23e867e80432b8455387cf0c6d002e00480d50002025457181bf0926124433f400780220054002800d00262b846a98443012a35f400e87f5006a3964150808b0a462b9425b819b103239b415b800b0012003c57082b7154e2b940cd8095064a001c117876d0ed60afc0128a0d06861a3c013831300f609640df85750b0614f40c0845b0f4e165a005ce07011a0d0c2f9826b0016084c24a8adb0f9e04aa005c0d5001e0024570809515ca0d0c032868f056e2b8c07389a1154e066c0008029001e0adc572819b1df20254114800b004100a62a5867f07ce14dc24882d702520e9c03682730726146c08383d505a2011a010c00f00261df47368e5907c202f434687cb004239d439b811a804f0354004800f012a2b8c07386eb0642000433f83e700e60b5c094827c804b2b84007800901aa02541928321056e2684553800115c6159c02f8a0f00c6065c16b867e800f0024570800f15ca025457180e7064a1bac15b89a1154e12dc0cd80ab080603e4538800700fa0a740b085730ad601ec0058025001e002457180ab08061a2c2748456804b1f3c34682e909721c4c018401d801e184c00e802a802f00340028e5905422064736808d08e6033c05e4007801e002457180ab0c5d00065728ae1001200b400080dd15b200943f38add03aa068404a819b096e001c01881b915b615ec189806e800f2b84004800f01ba2b6401287e715c600b41bf809508ce2b7425b819b000202ac2018017001a002400980050022003c5708ae3005a0dfc04a833108ce19d472c8d7d01ba31f430f80df15b2009430987f50fce341405180a10542001c217841104d62b740cd802701163b9c29181d5034239b40148e75005e08bc23a826900660024570800501ba2b644c787e715ba025405c807f04de0594063817105e6250409182c70b3a051c4f681408067) (ReplayFast.packedGroup 4 0x22b84293400180022b741a18ae08003000c245800500022b8400188d109ce2b940cd868f000e02b40058aa70045001e001848d000a0354062800900022b6c40d88d100062b9423389af141a1d6400383ed001a0e74381400d80120004002800f000626bc4688adb0372206c3ac81db12f200241a086570ad9002e0078ae102d608ac061806915b1001e0028009108a010a001c00500022b8455389a1000e2b6c5078ae5033612dc2af86b50e5a20a440d87c1068621142bb80f3015a000c4ed89d5058a28ac005857903ea15ec2c2897115b21cc4314400b95c20004553831301f9000e0028ae10002001c56d8aa713422b942af872d1052066c35a80770d4e0604365805913da03c4005800115c2001400780090006001c56d8aa713422b942af872d105201dc365805913da03c45178a0f0b6612dc0cd88d1055e03fc006803104e6124405c801f05e5002e0058742801b2b840ea82b70121002e004800f0002001406280a5050a234407c804b045e099c0ef400795ca0004002800915c22a9c4d0855f096e066c0dc881b0d6a1cb422b8829000e288424f8447139a0d0c42285770016013401886ff03bd002e00085790b5e25e2003c00115c2001455389a10abe066c35a8ae10002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808600080a000004004002000000000000010084000000480000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808600080a000004004002000000000000010084000000480000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808600080a000004004002000000000000010084000000480000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [55, 58, 86, 91, 100, 157, 170, 182, 205, 207, 215, 229, 230, 235, 243] 0x808600080a000004004002000000000000010084000000480000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
