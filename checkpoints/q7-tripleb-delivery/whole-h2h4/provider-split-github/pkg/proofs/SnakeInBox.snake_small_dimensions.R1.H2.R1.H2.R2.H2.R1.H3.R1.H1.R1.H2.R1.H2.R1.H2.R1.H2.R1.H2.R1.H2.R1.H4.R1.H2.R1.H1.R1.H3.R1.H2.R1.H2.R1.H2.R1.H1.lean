import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0x10815f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10e195) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61d439863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043f879) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac568ab)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1de344678c7)) (.fork (leaf 0x1ca19431845) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43b859) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac3284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622b4558a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x11318d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11a804)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a23346284d)) (.fork (leaf 0xd619431823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1922a444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1b235c6a8d3)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45a839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a228448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbcd722e2)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021842c821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21d439855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1d239462865)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3946a8c5)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1a432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xa213c2684b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xda1942682d) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1da2b45288d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1d239454869)) (.fork (leaf 0x12223c46889) (leaf 0x125643274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb7d68236)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea35469855)) (.fork (leaf 0x1d61ec35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c53867)) (.fork (leaf 0x19626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1ee3cc738e3)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c2344678c9)) (.fork (leaf 0xee1bc33847) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718c3)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108a0f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x4e01c)) (.fork (leaf 0x1e22c456831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a626c49883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc0d7a2f2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842f859) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1101d9)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d2394718c5)) (.fork (leaf 0x20220438841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2844f89b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214426811) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b43284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc758db)) (.fork (leaf 0x17a2b45588d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb5d64234)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a23344684d)) (.fork (leaf 0xd619c31843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x131832))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x13623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1d239c728e3)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d44c839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5)) (.fork (leaf 0x1822c456891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11d88a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c6588b)) (.fork (leaf 0xce19431843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21d432855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x15222414809)) (.fork (leaf 0x1ea2f45a895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1a233c668cb)) (leaf 0x37c3f8600bf1742d85703e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc54839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c69897)) (.fork (leaf 0x10716d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1101e9)) (.fork (leaf 0x14224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10a163) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4778e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0x106a0b) (leaf 0x132834))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462855)) (.fork (leaf 0x1d61ac2582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x109147) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c234467851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b899)) (.fork (leaf 0xee1d439833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10914b) (leaf 0x5b036)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a25449815) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc2d7e23c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c668cb)) (.fork (leaf 0x10aa13) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x114195) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0xd219c32829) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043c861) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722dc5a8b3)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1a432845) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x10d19b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x15a2ac5288d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e2444788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3446688d)) (.fork (leaf 0xe619431823) (leaf 0x121892))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x105159) (leaf 0x1ee3cc6b8d3)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1a433847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c440871)) (.fork (leaf 0x1722d454839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b47586b)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbdd742e6)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c6584b)) (.fork (leaf 0xd619c32863) (leaf 0x120810))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de39c678c7)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ca19422825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x102151) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1da2b44682d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x16224447889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb8d6a236)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x104177) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2e45b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x105147) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c53867)) (.fork (leaf 0x15a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb0d5a2b2)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10314b) (leaf 0x5702e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11e80c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021842f821) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21c434867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea394718c5)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba354668c5)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1d434865) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17e27c4d897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e42c839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1942a845)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3746688d)) (.fork (leaf 0x1c61ac33863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2e45b897) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3cc728e3)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66891)) (.fork (leaf 0xee19c31827) (leaf 0x12689c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c48821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2f45d83b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7)) (.fork (leaf 0x1e22c456891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13625c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbfd782ee)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3346584d)) (.fork (leaf 0xe61ac32863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ea1d432855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x10d1a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de3ac678cb)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822e45a8a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xe21bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1a224446889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbbd702de)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1b432863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10e1dd)) (.fork (leaf 0x1021e43b875) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21b435865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb2d5e2ba)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12781e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x6b056)) (.fork (leaf 0x1762d4598a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10415f) (leaf 0xc357f2fc)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6334658c3)) (.fork (leaf 0x10915f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10f195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61d439833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0xd219c32849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043f871) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63ac5d8ab)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1b434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3282d) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622b45582d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb4561234)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374688cd)) (.fork (leaf 0xe619431843) (leaf 0x121812))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x11e23445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x102159) (leaf 0x1be36c6b8d3)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce1a433863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x202384688a1)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde1ac3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1822c4568a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1a22c448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbd5732e4)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x130830))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea39462865)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xea1b432825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1da1b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15a2944682d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x14224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb8569236)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a824))) (.fork (.fork (leaf 0x104147) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c71867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1f63cc758e3)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x4f01e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d638c6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc157b2f4)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842f851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446784f)) (.fork (leaf 0xea1a432825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e434839) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda19426845)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b8d3)) (.fork (leaf 0xe21b43282d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6565234)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c31823) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14a19414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61b43582b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1da3ac728e3)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x110619268))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x85)) (.fork (leaf 0x1822c456831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a625449883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbf57723a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 50, 82] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xce19431823) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d452895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21a432849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da3ac668cb)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc4c839) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x10a16d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1b432863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x10c177) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62b45588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44680d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb255d2b8)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3785f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x6604c)) (.fork (leaf 0x16e2d459833) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10115f) (leaf 0xc357f23c)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0x10c15f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x2022043c841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xda1a432825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14227c4d897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb5563234)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe61ac33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xba1540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a452889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63cc6d8d3)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c668c9)) (.fork (leaf 0xd219c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45a899) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c470881)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13625449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11d80a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe619c32863) (leaf 0x120890))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c6989b)) (.fork (leaf 0xea1cc32855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be35c698c7)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x10e1e9)) (.fork (leaf 0x1a224447889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb956b236)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x114a27)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x105177) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ec3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x107147) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762b45588b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb155b2b4)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629c51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10714b) (leaf 0x5a034)) (.fork (leaf 0x16e2d459893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11e88c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021842c851) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21d439865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12620c09803)) (.fork (leaf 0x1722d4598a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da394668c5)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6388f)) (.fork (leaf 0xd219422825) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63d479873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1b43282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622b45288d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1d239464869)) (.fork (leaf 0x11018f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11b806)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xda19416825)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea354698c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c638a7)) (.fork (leaf 0x15626c45883) (leaf 0x138840))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1de3ac738e3)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x87)) (.fork (leaf 0x1622b448831) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc05792f0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346288d)) (.fork (leaf 0xd619431843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f636c6985b)) (.fork (leaf 0xf21dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21e434865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8cb)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429843) (leaf 0x20238440861)) (.fork (leaf 0x1822e45a899) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1bc35867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3b47586b)) (.fork (leaf 0x16228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbc5712e0)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca1d432863) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10f1dd)) (.fork (leaf 0x1021e43b869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1b435865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10f18d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb355f2bc)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e639c718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc3d802fe)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e1458543df90ba2e5443043dd950e2a241c243cf92fe260412e43c790da219c13143b395f616e4436883887632bf44728aaf082e14321d4c8ef07510ebe497892916150eb61ea83bb07570d8c1b2825a875323cc13142db85b6096a1d3c5290a561d0a1d2c88b111e09721d1c35b06ae096a1d0caf107c20e0604280c686ff0b74164436186c20d7c12d4337866e0cf4130437d9ede3dfa161c2c31b910dee1618dc686f30b0c6e243778586370a13dc27b19b90dd613d8cda86e709ec66c437184f6335a1b7c27b19a90a261448cce86db0a2466643558512332a1a9c28919910d261448cc6851b0a346584345851a32ba19ac28d19590cce1468caa86430a3465442b98572315a18dc2b918a90c6615c8c5286130ae46284287850e30e2148c29118510bfe1488c2685330a6460d42838532306213fcc0b04fe0a0c5fe42d584fe2fe2167caef0d350b3657585fe85972bac2de42af95da0aba096cae9025900fe574803e85930f341dd42c78cd219ac58542c58f8227043fa406980d2096a161cdbd000236fa160ccb30d2232d215fc74b0e9a1d3c3a88263110a221c58542bd832e2bd215dc08500fd0ac64c1898504b9012657d830d00920c52146cca504d6329a144ccc3198a051e0a38af4850b32cc5988cb48503337c670827d82ee2bd213dccd104de334a005c00b191a31f2005c2bb057a0ae462c82b518960ac461e8291185e0a3413e8281050a0a2413d800b1efa3dec5df400b80162f3213dc27b17b50a261448be4850b0a145f942818502300a13ec27d18250a361468c20857b316c63542bb98da31ea13fc27f17ce09945f4427f84fe2faa15ccc4d04da313a15ac287056230ea143c2b505720a1c141827f181a303c6038bfb17fa2fdc5f5810717d10ae614c8c1c856b0a4461542b185620a641468c1e85630a446164299982a000c60b42919846099c612428d84fa0a1c608427d850209f46004281850a0a045f8428585120a145f1428985120a347bd8f7917790a360058bca851309ec5ec428784fa0a0c5ff427d850209f45f74281850a0a045f04285850a0a1c7bc8f7717750a1e0058bc8850b09ec5eb428384fa09fc5f6427d850209f45ef428185020a0c7bb8f7517710a0e0058bc6850309ec5ea427f84fa2f7413f82811ee63dc45da428180162f0a13fc27b17a109f613e827f1eea3dcc5db427f80162f1213ecbd304f72bb45e7400b95d22f02004c00916d6002a13cc00916d2002a13ac00916ce002a139c00916ca002a138c00916be002a003c0091692002a002c0051636001a137c0051632001a136c005162e001a001c005162a001a000c0011626000a135c0011622000a133c001161e000a132c001161a000a131caef15d62c1a130caed15d22c1212ecaeb15de2c0a12dcae915da2c0212cc00b15ce0022119cadb0015089e56c800a84472adc005421b956a002a10ccab30015085e558800a842b29040054213947e002a108ca3b0015083e51c800a841b258c005420b92c2002a104c95f0015081e4ae800a840b256c00542038fe6001a100c7f1000d07fe3f7800683fb1fb400341fb8fd6001a0fcc7e7000d07ce3f2800683e31f8c00341ed8fc2001a0f5c7b3000507963d8800283bf1ebc00141db8f5a000a0ecc7a5001507163d1800a83731e8400541b18d5e001a0d5c6ad000d069e3558006832b1aa400341938d4e001a0c8c6a5000d063e351800683131a8400341838d3e001a0bec67b000505ee33c800282cf19dc001415b8cea000a0acc6730005055e318800682ab18bc00341538c5a001a0a8c62b000d053e3148006829b189c003414b8c4a001a0a4c61f000d04e62f58002826717a4001412f8bce000a095c5e3000d047e2f08006823b177c003411b8bba001a08cc5db000d045e2ec8006822b175c00341138baa001a088c5d3000d043e2e880068213169400141078b46000a07cc0070b42001207bc0070b3e001207ac0070b3a0012079c0070b360012078c0070b320012077c0070b2e0012076c0030b2a0002075c0030b260002074c0030b220002073c0030b1e0002072c0030b1a0002071c0030b160002070c0090b0a002a06fc0090b06002a06ec57d0011036e2bc800881b3152400440d78a8a002206ac5430011034e2a08008818714fc00440bf8a7a002205ec4f5001102e62798008816f103c00440b5881a0022059c40b001102c62048008815f0b3c00240ad859a0012055c2cb000902a61648004814f0b1c002409b858a001204ac2c30009024e160800481230af4002408d850e0002043c281000101f613f800080f709e4004407982b6001203bc155000901d60a8800480e7053c0024071829a0012037c14b000901b60a4800480d7047c0004069823a0002033c11500010196089800080c704440004061816e001202fc0b300090176057800480b702b400240598152001202bc0a70009015603b800080a301c4002404f80de0012025c06d000901260358004808b01a4002404380ce001201ac065000900ae031800480530184002402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x99c03f40cf819e2bc2063c0c715e103260648af0819b0334578430d861a2bea016c265005906760ce8af486170c2c57d465d88c22bfa22bc45715fd117622e8afe88b7116c57f445f88be2bfa32dc26f02b913de13984f68333066457a465984d619f2189c31315f50c3e1878afa8caf266c57f4655933a2bfa329c99f15fd194641a8afa8c9f09e456e464d90722bea325c8e515f9191e46f8afc8c630024572462f8e3e2bda316c99515fd18ae32e8af28be7099c2f945bb8cae2bca19ac65f15e50c6632c8af2807b00f42dd8afa85330cd418c8c9d18da31f46418c7118b60a6218cc31918da31c462d82988c533a0c2a28e8485cf0b9c176825a88c7118c57f44218842096a313c04f04c1174e2e98c08894312847a1462589423d0218cc319191116fe2df8c348337066c621462395ee17ec30f4621906e2bea30fcaf70e9e1c8a19fce33067e38d230ecd650ea6359a30dcaf70e9a1a24393460b95ee2c2c2f687510e45026e57d830d01360c3a301c3a307a20f022ffcda30bb636822fecd731aca359c5a243159c6621bc71a4311828a11ea032cafb062a2c7c188406380ca018c15e45f9853e0e122e5c5cb15e517c650a85968bdf21841ef84790fbe2bf22d3c3c70b4e098a0cfc19f15e917b65408a7f161517ae2fc8af107a2031a2f4caff15120a7c22c43b9877e2d4c1dc45e791e223b458545e595fe0a6c241845c8bc7186420645e189ca059425d45df901216dc41a45dd8d6a1aec12e45db8f2e2bca2ecc24b0475175e125823b0bab07340e5825a8b67186432b42b58d7a1afc12e428d84ca16ca144cafb0ff6284c41e428795ee1c9c5be8722850b2bf423d8473012a1f7c157427b8d2e1d343a0400b850a175413d828905223304146800b18b60a1c6318c6d18e9002e63682b518ee322c0058ca28bab0a04675428599fa33ec2ea828519d917561488cbd06da0dd41a2c28119d10a461a285d50632322c14882b518f117566508319190e31f218cc29118da31d214cc27f18bd0a4613f828718c909fe18c85d50bae0a4414c85d304fd175e2df8c368bab066c62245d395e630142e58c068ba336bc0038db08b9f37b40028dee8b9b37ec2e68dfb05c237f22e6cafb0ffe37f227acaf31d6613d475a45c58b8a2bfc78a8a291e2d171678a84d31e2d12862508f3f0afe3cf2250c4a115fd0c6e7af82791ec10ae67b380091ed10ad61438c690572066c15a8c48850f0c6c2e285bf050d17160cd8c468b7f30c4619808b15e116f657e8ddf0fbe37822d8caf7150a16be347871e8b5b04ec0d2819e88a7114c538419b987e111462041979c5a39047218e331c6a389c5ac8e1e80df2bd40cb806f033516ae131826d04c116a654286f914f1169e3df883c83db2bec41b883d0b7207b413145a5926e24d458545a38e9e1d341e345a180020b642cd459f8bee17e4578851707a20a5c1c2459d945e283c501459b852a0a2a2cccaf70d1e2bdc54287870e49165e5028b9d13fd16563928af68b271a3c392459192de163e50a8a028b0316042c6434f869e21bc57d415395e6183432c81530e85163640788150775162e57f899b172226720aacaf30296055432c45898e3a2bda2c3c351068e09822c2caa112f229c22c1c97112e609722c0c7fb07aa2bea2bfca9315ed02b657d831500922bfc2308459015a01dc130457d901a204c12e457b95fe10642bcc45b0aef120c2428260886710d4219825a80f313d4579407180e201e423c4573847609145a3877a8abb265c57f45599436285450f8aff053e0c32151c51d0546264c22d44d389a6287457d4553825211a22a8c16107e5153e23e8b3508ed153637686e91615152e37586f11615114e45584528a93200412e45478eae1d545854545920a23fc13145439006260c4ff454196660672245ca33091514fe2378a70805f00bc578453d91c62bf2296c97d12f60972295cd191a5d149e30687428a4723a45b988e28a4323a45ba88e68a2b2bf43ea81db11cd144e57a81a1166a0fc2238c16708e10536342867c829305240a6865c8a233ca41398f2a8a1f2d0411d448984be122226dcafd0fba2a8426d450b877a2d6c1dc45079cae39a2280cebf04e23b0227ccf4909f10ade27882b684eb09d47a944f984ea3d4227ac95915f9056e0f5815a89e70a8c3e38afe83231b6c0c886d889cf06ac0ca86d689bf1ad423744db88de237a26ac7cf11cd132e1c48b4d071512b65018bb31401128e77c84871df5128679e851d1e7d127e4808b0a84eb3d3413a8f4e893b2294158449b8306062436b448b94361fec245446f914a11ba24ccac315c912460ab8262891f1c34385825c89172b344bc8a068913070c11c447182b21b62237c8a304b906860d08af488db21a44358b0a88d70554131415b82b60972234c45d169a117a233cafd11ce2e94470446590b62e6442c44638f8a2a0c4cb445391520972227c7fb140111262b689791409111630e8afc887b1c24206443b84ea0e742a7442d85ae0b4412d442984c60f1c3e7886088232bfc22c846100ee120c130440f95ea051427182bc85b70b8c16d41f391be07cc472440d954a1cf2205c26b0e0a1a0c33e4409828a11ca1fdc6e30dd20ea21fbc26b0d061ad433e43f595fa1f6446f43f384862d0c11e43f183362bd21f6cabd150228ac56e43eb8f06) (ReplayFast.packedGroup 6 0x1f9617582e50ba91f8e1df8b5507751f863a585e68fb71bbc36b47cd8dae1b74127827d07e51f2e57d85b914361f263108b8d0c991f1e043847888d72bf457986190c9607cc235862a8f4b1e943dbc74f0e850a2657d83c704c61f0414447b588fe137423d47b38e9e18443a147b195fa0ea413187cf0cf11ebe1e883be8f5b04ac36d47ab8d121a8c3a647a995f6284c3e287a78ca2046c33a47a583e61d0c3a682628f4718542f947a18492095c1f942558492095411f414f8c5e053c2ca478995fe1db43c4479f95fe1a3c51486548f3b047436b47458d2e1d12109c1c30afd0846108821314011e6e35b86b304b91e662db828c8f2f106c20c825a8f270504335430f861e2d2c189478b84c60f1c3e888628f132bfc32986550f821a3413141fd8caa07f42ae42cd8a820b323c0c96b12da09723bec7bb0d151dce3bf86b90ef5169e2d38afa8e8f18343a7874716fe1d0a3b7c51d0a2e29da022c045009603323b6c9c11386098a2a0c08b15e1108657a854107e1107e20f84208ed70a4c33b41638062058c01647678392071c12d4763852e19da09fc13f0cd51d86218842f04b51d6e0d281a904c11d6657d829f09a20c323abc6b91436165a3aac5170a1917e628e8a8515fe0e8c1e685f88aff097c1258161048914762bf851d15fd17c635c85f08e772a0c4b78a728e7318d42f9473585de0bc412d473192ea25dc12e472f8df22bda396c97507db1f5434543e387c624cc57d4279926209e43c283ec819f2bc40678b2701911cae1308577026e11e2300c0890195174676d8eea86ef3b3c75583768b9f3a1c74c45cd9cba39ca2e2ce391c9d17067078e2286a7383c71442ff85fe0d4a2d5cd6b1afd15c669f8d548adf34fc6ad4349869234ba140c2811a1514e66788d0a8a6f0a0468243f999e234121b7c36f0ba2355a1b7c36f0b9e35021b7c3490b9a34c21a4c32106de346a190c2810692341a15dc26700260d8415d428186420a0467943518d560fe203fc267010a070403f434786a221d443f83470b5514d63c28279126e28ac5478adc8a2328dc2e044f195aa275a202cad50c0109de56a893c814b09dc0524403880a100a051c40501450be620282f889b313c426c413189e204c217bc4f105ed0ff629c853683a714e40e9409f8a72027a1bec5710a690ace2b883fc850715c4159410d8ade043213fc27f19060a0c2e28c98864309fc190837d1909128628884a08d5f144435745d38ba61aba393cef51e0d1c9677a8f048e473b5477347219daa3b9238fcea306f51c7673f8e948e2739fc749470f9cae39aa386ce2f1c891c2e7188e448e0738c472346d586e6386a161cd8b05851b4e6c682c28da3358c6bb46cb9ac235da364cd631af11b1669b8d4a8017002c69346bd8016349213fc6bd04fe318235ecc5d18e50ae67ab82b886eb3d5415c436d9eae3d6a1a2cf551eb50a461488d0e85ab0a44686400b8522002c688429985aa33d2148c6bd068a0dd41b68299052232fa35ec2d519f11ac616a8cf685733d6415c42759e9609d2250cf3b09411abe79c84a08c4b3cdc31245ff9e6a1892288cf130a21174e78885108b7f3c3c2df45bd9e1a16fa280cf0b0b790dee758837a86f33abc1bc44f59d5a140427a8eb88a03140476243739bb60dca1b8cdd906e10d566ea835486a737441a942c39b3e0b0a199cd9d06650c266cc830885ff365417f45d19a7a173e69685cd9a2e0dbe6818349850233ba190cc9705050a062e2828106de0d2465b8c9506410a061408ce28b8b32041becc5d18dd066e5fb819a86372fd40cd42b986fa0ae418d8f6485730ae47b6437d86fa171418d8f628b8b0ae47b545118a223c9c2e28f1c8a23144479845bf8b7e3c942e28f1a8b7f144479745bd8b7a3c8c2e28f188b7b1444796437b86f613d475e437b8a023b221bcc37909ea3aea1bcc5011d8d0dde1bb84f51d6d0dde2808ec286e70dcc1bb85bd1bd50dde2e78df886e71734703437186e20dcc2de8de886e7173c6fb43718b9a38121aac35506e216f46f343718b9e37d21aac5cd1c050d4e1a983550b7a37921aac5cf1be50d4e2e68e0085870b0c1a985ff1b590d4e2e88dba86670dec19985ff1b550cce2e88db886130de418485ff1b510c262e88db685ff0ddc17f85ff1b4d0bfe2e88db485ab0b541b9829919760d5216ac28119cd0a0e141837106a60ccc65c4283850233920cdc309033616fc17f828305aa174a356c03d15e11aae4aa8afc8d531864579459b80021fec40a859b15f504861358171027e0482227ca1b089d11865428aff15120a7c230407980f2242c1df459f84d6106c092812086c70d8c2cf45e9950a17a20a6c26b0299154e57f84850aa50a2e000829508320a2a353c94912aa0f0224cc26b02de0504090400980121262224c56908910b1600282c48d4b08ec59e823e8d472bdc3938b710e490576137848502760694094815c8293052457941f383e62bf2234c46915fd02ee13680ba8d431c8c57b469f8e422bda34dc72715ed1a2e00087b484e709cc521468593322bfa2bac2790ae9032e0658af08c6709b4319467d91ce2bf233dc8e115f919e64748afc859f051c1674099888a2bb404c4097888a2bb404b467780020a2a33ac83d15f519ce41d8afa88b3116457f466b84d60482209c271082519a613786b08cbf))) (q (ReplayFast.packedGroup 6 0x19e457986190819088e57e8aa50d5200245408afb14362bcc43c86190a4e191c11181ec84ef2bdc1df86ab15fa2a9435487e3001229fc5408833115e22b413b48af95f60a7c1ee808b0c36098c57988af0b8e21ec42e48e985be0b64461489383d21a9457a48719dda3bf20ddcd130376345241bcd0107f1209e57b874f0bf6202a40acaf70f061d2c351469d8a3615d2278c4f10d39202e57b869f16f61a82293c3c70b46149a13fcc6d04fd1f8657f896f03d21f84127824b06362bdc5428a150b32053c0fe86550362098c08c827d15ea08e412f80788fc307a43528af48dcf2a1457b4541807a031a18dc68f15ed066e18d803d0335124668986e71a2906b677c89d11df5010e0658043018d049e68981ad1a2901e61e887e3077e0eec03c87e10d562bf455286a9024e211c3528af4824f0f1c40a8afd154a2bd43528847024e2bcc24885c710da23ac43b412795ea1a94423824b1436093c57e8aa510e6049c35288470496286c57b824f15fa2a9443986ab0c46209c1e3887102320b7418083030d221a3c256845909da13ec4498af2824f23a428b880b053e0b7c16c8385010a150412d862f024e1262405c5170496286c57b824f1016000c08c83b30d221a3c27988369017124457947e195f62bd457e8aa5121a23ac27686ab15fa2a9443988fd120e000c352824b049e242c5798619101628bc57b86ab15fa2a9400486190b8e1f8450c811712120c62405c64b081a121428b829f1015243657e8aa511fa1aac354883304c62bcc30c85c70fda21da206cafd154a10343238147109e21042f7490b95fe28544744909823a1b6a483c49115e5240633c865c8fc32bf432587e10e8523f642386a515e91aa657e86a891d727ac4f38a7c91d32bdc57f896f0b321a3c3a781fd0232098a473c61504b9148e2918afc91cb14c4294887291c711dc5a7847a8f5b16e43d687ca91c32bdc127884b0d12069c36f48df8d121b9c36f48d991e6183c32548d594a6293c4ff48d3868a0dd2468cd3b1a85232e43687ca918b177433f48a984ae19e241ac743031e1cf2004ca350011207e50d89fe8f8f2bdc34487830b2902ee05d82608f4b13b457a43e7890e09ca0f4c07907a21f8a0f3c2eb05ca096a03ccafd00f20f5441c83bf07760b7c16c8af71186079c552800310e62a1c28e8a8515fe0a7c1c280550112096c033857708b5079e57b86ab15fa2a943d2861915e501e60f4881f15ee07040df8b4103862bec436800315ea16e450d83b30c4213cc1f383bb00f2231451988a903ce14c42768873106a2a141ee817315fe022412d85770f8d2316436885d0b8e2bca40fc81f15e9230e0df81c104b521de42e8b9310bd207e0f488c315fa2bec0f4886d0a0a207c43b8a3309da224c57948c395ee2bf4552887315f62a0453f87af0d5622b45178a35115d23062e3885c916b1a0c12e48b18496058411e48af95e6171c30c82c7063122b6436885d0b8e2bca449c5c70bc621840a387df08e521de57d886d10ba171c579487195f621b43e5484795ee1d3442541e995ea07a40f7884715ed1fc677484a30e4a3bc478087f0906b2a1457f819f057a0094015825b052e021c1ee883508f121966e584f31b99209e4138afc89232bf430c895303e6192c2488742908f2bf455287af0d561e9430c8af290870a5c12d427795fa210c57b8afd154a09da421c87915e51fbe75383e71d511aa6308864b02ae1d0a13bc8650d561eba0f4c7af0d562bec4388afd154a21cc3f78b4103d209dc57e8aa510e61aac35487dd0c8e186457946a987a22bf435586a90c322bca354caf7150a2bfc3da874d150e147457e8aa50c8e192c3a487df0306153c239848109da13a443b823d049e0934124869b1612022c1ca838884ef09dc3ee8a33108e191a13bcafd154a1aac13b84ed08e61f7c32386a884ef2bdc54383d11502147457e8aa50d562bec41688770e9e184411e86470c961d241278151120a23e434d838d14361a0c27982cf0d3a055413b884311251fbe3558af715fa2a943d2861915e519e624087ee829719e40a58646915328cc0a2889989da11cc043825b004e009415e48978f8a2682449c93b0ce9224612682491611221633c864b0f9e1844131467f8cfe196243ccaa50c32178c0c7874290ef05d40bb844f1436292c501487394ee2ecc53a48718f5e2bf40e18aa515ee1aac3d2861915e5219657e87a5108f184441647bf8e96211a2d3c2630b4e1efc339cb6d0ce51d163a687448b27093c2c98af690af022c063484b95ee093c3448594820b324c64880ff020a0982424c65904b906560ca8594908f1d44585483f9cf63a3a040c0810cbd20f66e582a11b9920ee0ba823882c7014c0b142ad855a19da08bc117021e0c6241cc3d507760b7c16c85d4903f1aac3d747cd903e1f32111c64b0e86081c111874b161520de1c2845b106b02242bb4227844e2c2a419cafd0f9e19e40ff8862904f209c417c3a90c9520b61e382630f9e218a413cafd16ea18443d8482587a20eea08cc6d902321b7a411ca0f14322c2a410c5dd13fd207e5bd86da903b3b847788f00902b1f74519886290170e141c680890feb0e6413047f39e3e13b479047f18ba616f413a85ff068a13e41ba47ef88fe2c223f6c115023e0c623f5c7d50f7625c434547e98e9e098a3f3c2691611) (q (ReplayFast.packedGroup 6 0x8841dd4a6382e62986029802c8d5b1ab40664a59911a2a1c525c6f90f6d292657e888d154a192a520c88d14810f0e1f7855f0785291e343865894872a3c327490195fe15d44804a41856228ea51fc45b0cba1a4426986d8947b070c2984a3b950e28e637c84f2946f244412e44258846109412d458995ee16243174a3195ee1e1c347858912791ffe57f87ff12821aec2c14a2d8ffe2bfa488c0e901ca1bd448846b18d621c821a7ce0b1c250d2e1a5834f1611266674584f593323a6c27a4a2b9a26152c68a41bd9a2606f468a4a278f1e1dea0d5c1ab04c52286741839f1d09201e010801f020a2bc21a7ce33069e38d21a5ce351c660d2c2e7c31515f50d0e7198b591c690d061a0834316110dde2e783768a93228457e416b900e15220b4c16902d6096a4c5c98b15e11ffe3478a150ab916265c2858885c30b843ff8afa820719e407e81030aed02ae05582609447353c30e8d591add20762de8997103916b62d68af4943f11cc04a847a943b2bdc3a6880a942f044441a846a9423226c44f825c86bf0d7c457c29305a222ba4fcc03313f1282e019830c897b12fc25e45fd9aea17f46a78d5893f300b412d47659aca1d946b349f189822bea373ca870dcd279e4cb8ee093cb138c23949e189c611ea4ecc29d070d1e4e222864682e305c43c949d787c624b41c444f3954a29f2150c2a109e62bea1c3c38d164e0e1a373c9d7053e1b9c57f49d787c20e324e9c78f0e79022e0458af093a31c045438a7c8fb3000c131468b8fb21a2a4e4c27b04c5271e5428a7c938b2bc401c83e10199270e0a7893a9377286c50449b387c624b41c245b18b622bda4d7c969154229f22d8c7010b6126b670f8e3d1c7e0c5470585c08f4f0f441ae87e28ceb19d43d381ff04c526ae31b87a2934b2a8c538405d818e0174064483b8ad220ea4d1ca8507ba0a7c57f4137826e19aa4cfc0af04c125063478a150db11b5677487250ba609d436a8ef11e0216f42ff84f9159a25024cec27f18f9266e1d1882490cb18e435b87f38b921e623f8caf5027606940ce47ef84de098a38fc4f312b61a2a36ac7f30fe11ac63f7871e86ef21943f783768a031fcc28044f58fde13d2160c2c10d610bfe41e82fe86ab20f41aa4371907a0dc216ac83d0da90a6616082d485030b0414c419b83360b04140429185820a421b7c2c103360dba29bc19b058214da1a4c2c103360d22190c2c103360c8213fc2c1033609fa362c00b0d89174e3f985d289431fcc25046af8fe61aba2dfc7f30b7d16f63f985bc8e472194391472190ca1c821bcc7ef06f10dee3f78ea506f526664328ed0932f219476944ab8956134c256499595fe09842bb829d08b5264e0b7817304b5264657883d500851da657f82610aee0a6c22d47658ed21d94131498f89723c224c6c33908262c224c5c0cd163a032a4c4c0a704c10d1e71983471c69260657d8033061d25fe2b68acb0d4925f616c82df04b525ee3848aa514e125de308853c92eb0f4426549658ad20dfa4a5c73112960972120c25f04810cee0cd82c11a020d2219cc33906762c22408c81112c7252449348d991b22bf22e1c5c30b6a0a324b0caf504be257e0a2819e92bb0cfc7138e091c251bae3758d128e7f1cfc5c2873c92b71fdc3fe825c8df71bec57b495994362082306c74f0c1a1d024aac7fb140513be27284ef100a284c503494f8efe2bda4a5caff150624fe3de855c8d7b1aac4a4850a80170b0435e894b19fe251c49f800a92970b540054947824e33b2432cecb130e3b32160c2c115ed1fce3f98af48337066c578483d907a219457d47ef8fde2bc24a0cf5d057124fe14c82908c2718dc30985f280af016402b80ca89c305b427084ba80632bc41258031018d24f6127831b0c5d24ee4e889cf04c513b627684e3140124ce0ba817713fd24a627684e3140d246e4a78af292332bdc2fa861e8d1b0f441e2412f95fe1a343dd855c821304bc084825c922f2bcc489c6370c7609720f8c1ff03e219ea488c25d0a5a1a641fb490d959225bc53e490b913a1eda315c25d0bba1a0c08c411d8226047418c41078212041c2dd41118c5604442dd47b7954a21ca023c60d0f6d00be01780470059242627184ba920f2bdc3a6868d0b2923f651388eb89a62bfa472c297115d1a8657a805315ea13ac0a281730579064e31781930d4122be1558676915b07fc0f8853c913302bc449c39f04c121063328663161520ee125816d04791f862e38af28b4f2bec1e385a68d532a8c3a246738ce619d2298c5290a1902060478080897b12f458441e984be20ea03cc3d1077e0eec3f187e1112607a403c8af515ee092412686ab04be08e40b78175004e22b451984ed028a22bc28e8a87113214bc298884100fa021c1c686a908f1210612d807f010a111426586470162213c42086790bdd22665438a3309da2bf444c847308f6005404287df012a0abc2fc828305ea0bca457c8e515fa2a943aa8872915b097c11c827d004e05d40b78af7095a286c57d82d904b622b454380850bf122b64728afd154a1d54439407980f22bd2004ca9d00111aa60588678881b2bf455282778c32191a111c26b04b901e64498af703d2093c124824d0fc20f443f183bf0d560eec57e80790a3a2a1c13b8a2f09da088c16f82d9053e0f741c680850162096c0b7823904d2) (ReplayFast.packedGroup 6 0x3be45778efa815701440554b9f9a3a2d7a5cec5f70c252e6e71e8b66973309bc33346138dee184a5cbc52b1a89189629585708b8b140427cc62509f116ae2d585c4972b15c417f43099b060c22523c699148d2e4655e825d0b920a325c7c97915962e3635c89ba97171a243514b89925a20144934a8b951e2a2c5854b8584ba1ce630a873893a325e45658aa113a12e0e2e085c48f731ee434541098db204242c4464f8f0a193a5bfc7b916f71bd437b825c96f32bec1ea830c96eb1f0c4d04b738afa2d622d7caf7152216ba5b8cd650ea6359a4ddc7fb13752ba657e895315d12d4e32e845d0a3a2d4a3e8c7d110ea216a4bbcafd11e625da5b7c5db04712db657b8a910d1e16224abc6f915ed1ef6099825c87db1ef41f6463194261fec50445ff92ae18c20cbce1f1c2a065c7138b5d135a39942ff4b6b8f7a1cb22ffce7b16ce3a3c73085fe96d309b41314b418df22a8c439485f90be2dbc43148d391a62bf259dc87504c5091e1238b3384ae08f2469c7dd15fa254c30c8aad157117fe73b8a651d16279c27a8ef11dba3c0477686af1dfa09d42df88d3079317fc27c40b981720f2458480b307791b565a086d486772ccc62d833a8b8b2cec2e2470f96761c3a283cb3b0a0d066e62d819a86df316c599836e8a6f316c29b432198b60c8213fcc5b04fd14ae599852a8d8b2ccc362400b9666002c69b8d4c84eb2d0413a44f9968213e25b3cb3b1ca52d965998d3496bf2ccc6994b5d967639525adc9530b8e20b25acc9530b9221625abc5cb10ed1fa63a687e896ab04943354b538d2218ba09ac1350cd52d3e461857e969b1a1c55943499666316c29b852b128e0d22544ca8515112d26509896f13fd1dce3c786f30ee500a6014804b0a25013e030804f01552d1e57d84d106152d161a18e1e96833d144d58f46967739241ae8e4a8bfb357c2fe4b39959625e453c41958362065259ac125027d2cce69486fb1a552cc61ea83ba903b3a3c40e4b2d93ce3bc2505c3e114152ca61f08b288b57170417fc5ab05fd2cae57f829f0a2e1972594c039062d115e14f845696470f045ab83be8ce315a40f4466f99263244338866f16152c862b28824963f2bf429e8ba30cf52c762be88769637208444e83cd0781267662d899c96332abc715481d94ca2072401c8031012097237fc6fd0dfe097224cc76109310f4e1f483cb07790f261e483d2962f2bfc130829d0821161e71985871c6929ee1848d6f1b0510ae719842b1c69187e53d8a708327187c0c94ad7824a116202fc38500be0e320a1c1430b3d0c2656b830885ff2b5c17f433395ae0cca369cad70da50b0e56b82c294f72e1c53d4b1595fe1e5c2bb84689627022c2f9870715ed2c4626084ba8b1b1fec57d8359079a1632587c25f04712c362b181e8960f2bc401b80ce89e722742794b058b960af2581c699028e279457a4b01959e227453848d19ae617f430e88d095f3000c2bb4aef892a125c13048fd9a261bbc68a48ef95fa1f3c4778520917738cc43f8e34835704640d586de916f22ec45b862c898f131c47e8afa95db1b845b686de8d231a4457b4aeb95ee17dc383862e95d323643d84ae7800a098a039c07308f901de03b865c95cb05dc2444ae389a22bfa570c7050e0e097256fc6990cb12b764108a7095b7147428b8a7889a7134c50a8afe95b32a445184ad79b221e1c6c74291852234046844ad595ee2a1431748498e622122569c561159b0d64412466d8c5a2ea42ae46678cce19b413144fb8ad2142a057c51d09f629e2049c7d50b920972048c09101260e2a054c0af01520e2a053c92d07c6275c053838487032bc41c0825a854f0a9c33b4ac78fbe0aac42c44098a521022342caff0d0a2e3c32a4ac195ea059415e4abd8c6a18e412e4ab995fa191c5d0867a9247248c17083ba940f281c5c089fc956f15a40ba824480932bec1e6829f00910666014804b03312ad67808e7b1de23a3c53289e691f3092c287c50f04790f5e1eb8afa8327064c13148a78bb6097c3a1449f91f2127a3efc7df15f920864538afc87a70f4c58446d1942a2082364c6d10d9235946b38d5d168a353a559caff150a157251fc81913fd265e57b8a85029d20f631a863905611eae404886b145e172443b47238f562bda390ca3f15fd0dee1bd872286ab0dec390430986120d5214cc2991a410a461488d228e47265c3914373932e3b8a1b8c371107a0dcc70e4ab186e23862557c3711c2d0de6750837893572bf455747878f0e2bda4a5c94b15fd238612588e08bf32a1c2fc48e5911217dc4d542e585ca0d5c4724a3b911a28ea373c51d0dcd093e125824f06361b7a554c24b049e0c6c36c49518832239241ccb4310711fae40187ea9223130426986b90b2d084e2b282128f3f13043cf472d91461cb239cc6ff0bee1ce22efc5df15f50c4629483108577003415d442f81da24421afc42f06bd1fbe44f89aa885721d42c3887f0fdd05c621581708c131bdc2fa86090be500264a880088f931f2457d4aa78dfa1a0c3598658861f0c3c57d46eb8dd6345229cc2c10a712a762ed878f07e518063008af095331c1c3828a979032205c12e4a95954229ea266c6ab12920efa264c4cd09922c22541caff150607f253bca8714ed2a4e5528a7695131c0453945218a422bf2537c7c515f5299674f83788443)))) (q (q (ReplayFast.packedGroup 6 0x2bc2462c69311892e264b08b890e81304e78484b3095227b44f48b1794f216a428e8b1690cf09940728f090ad222945d288a315e6186460a82e105d20bbc25c82dd16b22bec2e48953145e28d44f789ed13d22bd44308bc110ce21a4436872f182608e457b85d511861fa453c87430f1a17b260ac89d1e1215a4410882515e1304e57989530bb6097c0a9883508512dce5198b72945325e4514402b833e00ac15e47f98ff22802055c05f01560e325d6ca93175a25ea608c701150a29d24cbcaf70e022bdc347877f132d303e042838a8b63022c2d84c0d8d1e2a1432a42ab85560a2a40fc6b9103d16be2d78af694532b24519880f140d23ae51488ea80e701cc2394c0b9d0a3a0c3c18785181323ec4818b0a8d171eec34545e18bc2098214dcaff04c20a6c2084c0795fa25242904af98fbe1d8a56fcaf90a9d278674684f48c5f022c4a7862e938f1c044e3465981160e121fac94d07e9025632c814715be2c0c57a809513c11ace1508297052615743598afe980b1a3c5594c0380de098256bcad715fd02b602f80ac935f2a1444e89ae980306740a38421175f1e3c39f48818f0e15020cac14f032a098a267c3e5099d1fe65d789fe857f1fe444082be8aa3092c2a84bff932629825f3c2c115ea34046848be691a3350c6af88d097db06cc57a4bd984ba244c3cc4bb985c2201428549398d5625341df438f853e0e3a1ebc93907ad287e57a819f143e1d6a4adca1513fd0fb64ad83ec970738245c14b89828e067a1edc3db15e12c0657b85f716d92bae21389e48a032bf44a685008377344c68a8af503762fb24d2c70913492a0e5508b0093e3230c58749638fba254c42c44cf899e1a724a5c5570abe2c22441c35915b9138626184e0905f2bf441a882e883b0ba420e47f98f7e220c15f46b78c7a2ef22f0c577055211f220ec41d15ee2a1c5658bd915262bf222cc7f912c501de03b8458883b2bcc4a585610bc2107427281750d6e2bf24a5cad315e11cee0f987e88d6f222425d8b8913e11ace5128afa8bc32bdc56585e115fe2f64380873a8bc32bdc3bf8aff15221a3c57585e10d6e1acc50a894a8bc32bdc57f877f0b6217ec548868f0ac628542138aff12de2ee4541858b15f617840d54bbd8f1e2ef25fec63d0ee511ae088846a8b5f17dc2d74bfb892223f413147e784ae1f9a5fccaff15ee2db43478a910bf6162c0fe81aa97c723c45f14bf7835626825facaf70d121b7c0d386a297e706ac32a4b77866a2ddc18c4a938e122a4a5f8c14513c12fbe0ba856909752fb60d9826097d72bfc249ca1512de1572246c493091a2c225f1c8ed075216e45f14a778e0229da0d7c1af16112e163ef847890e33ba42518870874b0e945c246738ce62bea5f4c6e50bcd2f9e41b8947173d2f9609d847897c7153436d4be187de0ef25efc117023a1b722e1c5c304b92f7630a864697b71db43cf45e1898a178241bc539106e291a2d9c78f0b65238e3ef86468d2b04ec24288e28cff1a5433f4bd9911a2bf21bacd391a860dd457b4bbf87aa25f43534307955a2efa181c303060e0eea5b5caaf16d51a06349868110912f06579878f17812f5e01d83d501912f56720870e97a70bfc30e8af694df0c54705465194de19425c1ce1f062a2e0a1e5c3cb0cf12f460e681cb0baa25f433b4a238612350c51145018c32192a15ccd4f0a0109d613a82b88a7b192c5c9853c97132b4431e8b888f171aa43c54bcf8baa2ada5e6c5d50bb11e2e3a383df878e1e2c2e383de86f33a2c1bc4bcb82da23e25e4cab11c552f1e74683789753069c13143758ade2ea21a2c34506e916ae29585710b552f1651183089787324c3338c9097832bcc30c8953020e2e424bbcb9312ed2e762fd86110c65101e1a880a5080d2e564b883ec971f09fc1fc4b6b9c562d9e7208b5e879b0d641e683ba89f33b7c7768f030b7a12841a284f906e909060b08240917700ec1ea80c68ecb2bcc33387e90b8e0c622e8c80d16d517065cd8b67117617043b282fe8a032bdc69c861d172913e627c85011dfa3bfc2518ed70ba12d96704890c96bb2aac2ff490d86a60c545cd467d91e619f2369caa5121912660e5801309310dc6369837085870b0c1b842d58da60b521b6c2c305a909d613a836c868b09d41a2470f96ba1c3a5afcb5d1cc90a6614c8b6485230a445b243339b120cca523cd1f16bd1c8632e8720941728cc5c743ed91160fb238fca0b15f503ae07580ed0e3d25b620a816509862422179c2e105e5073e37d81ce886f261c21b4895912a2e7248dc96d148d219635580251236142a172c41905c91ff63fe8864855f1f7c157412d8d2204b240ece7b1039258e4968962977f1a641524ba3992632445d1810493a70d641e887e2854b18644e941c9854a19da0e3c1c7039225f25dec6f30ef52eee3af826297732bfc50987c50ab92ede34c85e296e71f745b94bb587a20e8c3f14b89929a2e225d8c52b0add2eae4b38afe96cf38fc5b34ba98c3a35ba0abc15711912e9e1e683c08dab1c4c73d86d497331fa43a14b2f992632445cc81048cbb2bfc32e8b2f08b52cd60af8b348e8b1d1c3a28262974700143334b3b80aa031a1b9c3731de1291e37a8a46935b38cc71a88bb16750d0e5b383431359279e7138b9a8203040408146d59d1e1ac453289e70da92e866c3833295df) (q (ReplayFast.packedGroup 6 0xa741cc838291af2bfc3478a1503f9231657880cb019a00f455448bb942a093a447c4d30ff228242608baa9117182c1a345bb95e6176c30c85ba910325e451989fc90eb301457f466795422a545c38a708b832e6c2e088751c6509be3c3824b0321042e57e861111e62a9444689771491007e00f801b04de2bcc333810a90cf25bc2d44865901a2e52157caff04c215dc157473d828e051439e485f8f361b62404cacb0562207a3fac5cb10ca21623f0cafb05ba0122303caf509c6257a2fac5f50c0e17ca3dec165121103d607b80f517862bca14cc2991a260a441408ced167e34523dccaff090e2752299cafd154a14ca26bc8eb09ad0b2e578803d059502be0578af08f5705ac5ec40e981d223123ccc01117fd1b4e44e86d285672524159476581c62dca2d8c94f0b611ce66068afe8d1725ac34544599112116236ecbd715e116ce2d98af28d3b22ec578469391161ee2343c88d13a1133e53c8ba514e50aae16882aa84a7094c26742eb96ee2bca0b1c2eb02c51a063ca8b5c8c93223c39c4499801e12620cbc1971d050f362b082dd079914fe07380ed154214fa00ec01d003206ea305c023003e06ea2f4caf502c2258222bc51d0bd22d8422b4069810e02342394027811a009c03445ad96ca2bea13bcafd155a09da2ccc26f0c5105f60be87bc8a5704640ca44e185421972254c47d166e11e2247c25f0152092c55b82ef05e2230a1edc56917950e2639a8ad28613037403d42b98dde1b6a159c6ab16450abe14e865c83eb0a841c241d9856e0aba0cbce8511421fd2081cc6d15e231f4579852b0676344c68a849117da2e8a054c5691049024e57f808b011215dc5a9403f9e1215a444e8f09007e2bec410837e80830a4c1c2403f807e01041258af0808322944518093056a00fc0208a13015203944048bc081532bcc3c788a511460ad45658f09104222742b4896f12ae02a446e88d708de129c1358af107a220941708735141202143e7884f1316199c18c40939e1200fc0b685690a1e08f42ed823b00822bcc5d280a911ba3c2444e8957106a1d0c2b4896f11ae208457888250f4e0b8417782f10baa1f3c57b85270fd216a42e389ed10b901065788f09007e02a446e88d7113a2e9441083d107122c8c0818f0915fe1f7c25784b3096a1f743e78af715e6255c26783d11e120104049878f00f6037406d8473028e04043a441038ad20eea080c74d0ec90376081810101f615da03dcb0700f5024e1e8883b0a1e176c3a188350fd21d94001807b8c0215da020c47908fa051c0fa873f054a176c41d403f8152233446e889d1d2e2234452882111463c2457885690f5e20941bf87a707b60e2417082ef05e212bc259803f0152227457888a310422e9445288d711ba3c242b487cf104a0bc417783891436177457b84b70df22a1434784a90bb62f7c3f485950e861dfc287403f8fba2bfc2518ee91db239b47428e59062a387c7048ced05020a44005899d106e35243648d3911a20b5438685070e261ac43928af70df22bc4784856907a2286c2ee87df15e631f401f8787049a09240208af70df21f3c50d85dd01160214044861b04b609ac12e80930b6e1eac3cc86d90db61a4458a80030fd2098c0c986331502192433281d90012182a020c97501620104030807b130a0fdc0a38b0308f2036c081407b95fe09742db86d90d2211a4247857701ba00a2020cced18da267441b82810522352469c88d115ee2bfc2518ed915e2324419d837506662abc066803d0db21a44341848f172203746bd82390612230c2ea82b9032d00fe63e8af315fe128c7748ed91cda396418a8e1f1c1233b41408291001631b44ce88371a921b2469c88d105aa1c3428387130d621c94578856907a2166457883d115fe1a7457980b5007e021412d826b04ba1ff411e823b01ba01ec270403f816a2bc41e88541018e010c4ba803f00c201042bb82b308fa036c1a845999922032c064833b010a00f41ba825b066609ac5578b911af608ec28782b9061217540cbcf33032d1386033848e896f2bdc34786f90f0e166408c87e8895325bc11e8245159617542d444a7914a228c340846e891f2bfc20a867908d10e2678484b7131e2092057c3d1010a30744c5838900c2262204ac26b07a2147456d80af14f22bfc57b842715a6140c3438735012a021415d826100b2262a1edcf090952129c412416792ca2bea054c0a915e9056620a856905d21382054caf71e12305416e8afb05d2219c237826b0e6a12cc170817509c6228c2478569111a2e944108c17028e059c349869902b2306405485a3078e229c5c4826d057a00ac2e58af107a20214266885913be0f6c78482f105de05d427185ad04962f3c60943db812209845f686df11021b72054cf0909c605d460a82e1113a0ba460b814710ce3064451848f0ad22e9441080a90e9e229c15e85cb10c21aac3d78af0815322747848c1505d20b842b4882101523c242718175182a0b8417482dd182e051c433846f0d2630640ac826b0e6a229415888a3091e2e942e582bd114e1f8457987e912a6217c4f689df0cf622345d2882111fe07ec33a8ab307b62b6c60d40a990c21aac3d78af0812302a40488478983b0f44042838498370e240428af0983318645794c1790ce11bc45282b11146123c1fb4c15904222747848569104a) (ReplayFast.packedGroup 6 0x247630c867a92132374001889891bb151457e48c985ba158425d413d827a121423b41439186050c12d485f81ce038c51285b710bd08fe3c3877f047d15ae1a2856b04e922ee170891d078122ae4468a7690c723445d046658cca18ca24ec51d12be1274439445395461be44bc842f08a5206645585f48f8f2d3457f45998b32065a34bc6971d050aa6154848309511c2e1e883ba8e071c0c3858b451c550fe64ce83f88f8b051438447a985de0bc42ea47a38ff620b2336caff0f82270410b46539a122e7a119c97d07aa0eea10bc65315fd081e1198207042e2c2a09bc41b026d026e042865e80bb032404d805c8483070c12043d98cda2bfa1e5c3d907951e7e13c846c8f3325243ea86468f130e4c209477d9aba35ca3bcc58312b51dde24f82628eeb387c18a89e68aa723f42a9410387f2040a0d4c96915ee265c5428bda834701340d481a28ddb1bb413947098e122bd23b8c11510c51d7e30c894d03e51d663c7861910691ca657a81410e1313ac15e46a9913e2f72147cacb169107ae1d188ae83930a3c0e4416b84ba05ac0f5469f8f82098a32bc5cb0f4a0af2329c65316fa195a263c4c70f3e1e2457d469798123a12055c519015519462be8880826f048c09b4641898224220dac1b5161118fe26984c1140917464c282b108de1e8a2e0c51d0a2e133a2d2c1b30db50e6e57d83e100761d6203ac51907360e0a036c07500da158a235c3fb17d1086e34b846a826b048c09a421990320a320c7ca250c59060e0c1818f0b2908564028b4884031a3c42f41c59c4e06e65cd85c11c6906c657989530b65055e57e8afb02ae1bec38087070e0a06c45788803037207142db85d115c1071655486a515e906e62b4856d169106c62ee85d115f9055e57d87fb15f62a14578815707ae24dc49a81b115f6055c54286270c7e1f144b783b30f8a1a3c4d08215040208640dc868f0bf61a7a0dcc263139a1f1c2d241b18f921f2c3208a850c4e2bc431f87c50d1e25bc4d0821b0ca206c401e896f0c4e1a3c0dc875f038a098c0fc877d0d5216bc2ee46a99176215c56a46519616272c3f44641807a1a3c2c988570d3d086610a8201043606c45dd85a482af2a143138afb0c7e1f14347896f13421ea43288673040208640d882630bf6055a10cc7c5150a1a3c4b789a10c4e08640458af107a2164c2a0463f92de2b0c53e8a9e8433085446487290432082c1f54627911a2bf2300cbaf16de1cfa2bfc7e907522e74131457580661e622b1caf5033e2c940d043f595fa186455683f48aa712445b481ba8a7b1c24513448f8d7209f45878af488bb09f435c8af504be090a02ec05d0c4e0c3a21ac24d0ae9049657f81250836117204ac96f0129107e57e87cf1571101e29e8afc87bf18a4001819685672bfc3478a1511ae17745f9424595fa0ea43e78889180d08b60028af483d72844345416d8e62025654284ce80f71ecc416400582da02542b4896d15fa001417782f100f60acc2ea818b00260f7a03dc095082a130c03d877915fa0014552896f138e2bda03dc77915fa00141168245080e02540f5835900f5101e4bd883d15e50f7e578824b07a200dc1c042b38ef225ec41e8af283170bc4177818b0e6909162a982ae845b147428b8a92834b28bc51a87be800b00140f5809506ba01ee578824b07a20224300806112e9001657e80950ad225b417084c302da10540d287750ee21de4579863d0c322bc416e82e905de0bc41ae824b07a22bec5d28af705661cf43a1875302ba0014116826907be101c41e808500862c5a002c619106a149c3a1873d082a138c12280050b961f3c2f7810100f50916271873d158107ae57e8af315ee1de431c86351481062e0a083de82e30b745f7415385ba2cc204acaff048a2bf404a81530c7a2bca0a9c43513562bfc1228569034a0d744b28afb091e1494509856315e2092c59082ef05e2175457984070e6a09ac0b88abd0d221eec0f5855c812b025444e8afc812b18fc552856906ba062c213896515f6158c3fd841f034a1dd43b887770afe2bc43d786ab012a172c0a98861094e0f1a04ac16d09c61fc420f842706ba1dd43bb877915e22c8417782f10baa14345798a6d08de2bdc30c8c010352025231fcaa5091e2a1457b457f8fbe237439e89e48ac7274c578448f8eea1de44b78a78886b2bfc5428af6800b1d3c2d188610b96171c2898263000a1d6a122c245083e2bfc3bc873115ee2a1451c8afc883f18e457942458c6a2bca0d2c779034a08d40e181bf03822bdc122873512da2bfc20f896f1511107e0e081bf0e6a08d4410882515e1091631e8af2834b15a42bf8af08317062c2b181a5038615fc57841a583162bcc31e8af1034a091457e8af3031618e431a8775060e2ab4152814704ba05b421a81cb16aa2bfc20f82e105ba2bec3dd872c848b107c578824b0ac605b439a81cd048a09a4203c365039a2bc41e882bb010a1ebc02b80cb013202d4203441f95e6062c31e8af10ac62b320d2c56313a5062e4bc8afd031606943ba877915422b742478af0834b1dd43bc89a515462b740d28af287bf096c20f8b54834b062c4b28afb154615a43ba877115e21e9c41287af05c21aac57b80470d5228cc1ef418b8eea18fc32083cf15062bf2094c1a50252062a4afc51d09fa29e24abc9a91dd1230643688c0929f))) (q (q (ReplayFast.packedGroup 6 0x59426241c7838e0eea546caff0d72285434788d717e526266768491131113de26484f69513105c51e4a878b96051c0ce4a838c120972298cbb10a610cf65658094861f2bec169833d061d060e0c18a7d829e098a263caff029e131a4d7c701159e26ba263c76d098d15ce2ea8572851f1fec1474a3d86b2145c51e41f5842e14740fa4a798b0e2e6a3f0c80505a91c3e509858313fd1a5603084ca80931f8438780488bc31a542f0417f830205fc2894a7385b21daa538c1131cc1281650286288da72a143694a6b853e145c02f4a27923a283e1f080850fed19765e4865c911729ec5b841139c16044a0e2ce130d15044e08981c509221892089ce0b15f6389c0e28b9b11161892087c113021e1b6a0dace831d0a16641ce83950369282646e867a940b1b9434b43a590ca0e924b5c9650be11a2e345896a93fb1a2457649d1945e283c500495d853e145c1c647f7853e145c1c2470f85c228cc4fe45cf8fee173a252c987094a134c2cb44f589ea3b7232ecb6712ba1c3a18bc5250a3e2c2206cc29f062d035e06b80d90cb9272e40381ba831f063c57f499f85421c824cecafd11461f5457987d795fa254c20647678fae2bf445189428243003c3b3812092872bf44a982768bfb176c3c7823885c7175411c417985c605e42fe48c988ea2d8c23c472d8ac20eea327ca25157e2a34498864e8d3b1a7457842a784b60e8c15345cf8f761cb2262c4c51191161e2c385ce8e072f544a18702861f0f54187471f853e0b7c38f4989971e18924b5cb670e1e250e5a28e26924f256c57f491d81da096a272c2e909ca2fba3bdc7870efe08ea334c2e105a62622229c453148e34041fc462395fa1864334453195ee29ec30e41c78c460b7c1d582dd038e123c2f88aff082e14c43118af70efe14744be82df07560b742f88aff112e26cc57e8af30f1e1c04565877b107a28e2311caf5042615940e386a50f0e2bdc57282dd05c2249c57a8565038e1a9448e82df07560f5457e84cd0a5225f40408897082e26cc5798622924f2bfc18d8a85142a25bc08c81fd13fe195453581948c472bdc5438787081a1be4311884711de1f7c56f8262923b159416e891d15fe28cc0e382e1091e163a48ec2df075625f444b88d315e5225e14f8517183921d65fa814f04c61db45ba430f80720c3a15cc5b90571122e2b4848a906f0bfc0dd862489eb13d41ef8e8a903711bc333445d9186117240cc9431256249a404c625128e15c20d9c75b04c206cc57648018f4a1394502467d95fa183c33e47f5944a225a2a3ca250a8d19a657e89531571151e2db820088bf23b42f385470dc619a222dc45f1696116a03bcb2b00ee267a3ccc9ab0a5230421f6c3ed04b909fe13f8a471a022e3a3b2c5b70b051d7e3628a2689fb15bc31986c90efa29c224ec4fd0939066e4f3819a8e1f390c5af47039c861c3a354cab10e051a2e5588e2c8c832abc38142998532351a005c29900150a461488d468c670a446a4456f8522002a19dc33b0add15c619d85708a730cec6a24453933a14e2160c99d058109fe13f853883172b24229416982ca062a0a1c16902851846355891c83d7005c0f545fd882a19022cfc0530fe9115e22b8afe8aeb25ac57e454391361e62279c637103112be3af8afc848b03e412242d7913a1e9a076c2d70ae903a607680e882bf057c2cf43cd85c212ba1bac6110c650d2657e894d0d510cce072876485ab253450889268587200444d868a84031dfc100410382062bd4161898712de2bfc26084e302e10b0e08182d50d720b0c1ed899d106d0b0e6bd8d010532272c1618ba10efa34e46a342d59a020a6416a8d7b06920b54199434993960b0c5d0877d1a72351a199c10307b6267441b42d582060b547058a0905ba2bd43d28333150a2bfc260841517dd0cce565870115fa13cc1e684ce8207340414c899d17ce27441998a7315960b547058a1b0d72150c3bf870118da340457a8af318fa040c1a48ced0076092c0b0853d0c7220f455e837501d2206c5d1812910e90dd635c8acb101218d429e43338bfa0dc41ba833294ef2b2c41e853c94e7340414c899d17ce35244e88d7b05862e8469c88d08207267408146c78d8e1b046768d150502194a2f2c5e50eb5289e3648a26906f35ec160829119da20dc4e88d4905862e8469c88d094e32e841614a2790c60b0a504cacb13750b5616a8291133a0b0216ac00b1a72351c36482d511a226745f349e784fe0b022fecd491a8a17f22f8cacb12de17c23becd4f0c3a1df24eacad117f927460058d490d9104a62688128939b11bc4bd49cb9a9e002c36586c90c3a34ec6a349c1952e28224d9c88d15f9265e16f89968b3f05042cf469d84961a721b7c36f17a526a65c18afa934b387c7138342932f0f4416c803b070112be3d284af0959135626a8afc931f2bfc57d8821111a0a7c0564989903e2bea349cafb053e1c7a32fc56513a50f3e16e83ac81d7099c1e787dd04ba11bc34980eb1839023e57d864d0c420a844d940838106023c1ad81c10cbd156e174855b17c125de01e803b0db125ae30c894d0c8d257e2dc86da8ee31dc442c46338bf61d3c4798632926f2bdc2fd8b6c892b3be477d89cf092a154a1a1c34317350b26009800d07460b223e6c5b90f9917de04585f700830f840204935914a2eb22c7c9670b1d) (ReplayFast.packedGroup 6 0x11c1e88acb0ff601ec517845113d2277c4f78569099e2b741df87150e2217b45de8005034e1f3c47b861088a32bcc215443d94b22bfc57d829f07a22a9456587010efe1ae43b98a770c722b744bd85c11222273460e826b12fa263c349879688572b2c3bf86b914ee1d5a213c4e302e110763d28b5688173ccc36a8bc51a72350a1f6ca1b0f590f664db89b90a45094606e82510cf1031e57980c715fa0f62195cafb0ff60cac13143d98d721dfc5658a7714750e965198911111e204c296433d89d61782195c3c70f95043e0878876864f130c39a87bc818f012c57f8afd1596031c57d8af306b20f4430c85650ee6048449c86390c6a2a94135825d043b228c10e42f1885616aa063c65f018d01c6038815c818f159406342ef8112101c1cf897480f7230403d421d8faa191a063c701018e2b2c3bf86b9159a087417882ef0972092c0028572843b2b2c3fd881f0d721dfc53b8af2818f15941e883590d722b2c3bf804b15fe105c38083bf0d562b3450d87fb15fa2a94579878f177a1ff430c883d0c6a28f421e873d106a26ec40f89330f66267455e862b04d611c42148735007a195c042821d018d0c8657f862907be0ecc24284e086233a0c7428629120615320cdc19b173d06e6193876280372e6c0dc801b165e0c82186c2c70851094612886dc86030cac19183c081b3134406c416586020592175cabd1779012e02585f083531ccc20f418f8c521b8c502416d95f638244d6412186b2283c119404b95fa012c2b0833c81d7230441640cd8c1e2104175404b80962bf4213833c80972bf419e816d04260334579816d15fa1dfc347885f00962a44324841d12a603ac3c087dd0fea0fb455387c7134e1192075cafd0c921dfc347885f0e62118a025cafd067a05b40d485b115fa063c4d78969150a0f44066877f0d1e217c5128af306b2145c025838505421acc22a89a102421cb44e982e10e6a26744b1826701d6269c3cd840a8353063c066877f0d1e217c5128a8507b21eec37f84c4834f2bb408c8ba8831f05b457e84e3031e0cf41e883590a520c443aa84510a8d063e066816d15fa0cf43808a250d1e1dfc5428595029e1ae45768119034e1a7c271868f150a0c444e1818e819b2bec0668afd067a06a420e8af315fa0c3431786fd06660e92317c1a9061a2854347877f1522259c35c8874861b2bec16e8a150d1e1dfc57e8af3035210744a9864915220f540b684e30d72102418889770fbe0c3431786fd111a19f42be8a8d13d21f1c42c462f83522a443478afb05ba28540b684e306220f543bf86b912ee0c3431786b6861b2bec2608451061918be3e189cf0c5906a657d80cd15fa0cf457d868f150a18bc16e8a150efe1d641ec82a10d7225dc08c81a916f118be1ac83d50e0218bc3fb475982da2a141ac868f0efe2bec1ea84e30e021ae41888a150c5e04640a787f7127625bc0fa46f392a62182231cafd111a1a3c548879908c51ade08c814f17ea098a2d9c1ab116d033657e80cd067908b64d588e3095105b657e816d0ac20cf20d8caa5115505b657e816d15e62a244a687c70b6505b65658afd15e605b435b822d15fa1f1c0d8416d82da172431c81b08d6f2bf457989530f1e186456586f30efe1a3c35b82e105ba2bec51287c706321e743ac46b78efe1ae435b8ad295132bf44e9833c94f3384c3ba8e60866f0cdc19c808900e90fc60ce83f1028e176c39f47db8b721f6a3cec5b90f391d6655280470eb210a207bc4910aa603dc214463d8c2e191a0fac1f50ca9144653c8e608597144416545b395e618f42d9412b82561b5a3c8c1bf08362cd2004c79100112a0e1698ba6898b259c2624875823221d225fc56912da0bc45a743e5897e146c1f2843482e313040b849c79c122bec70f831516d5129e3b78ad686ef129c1bb49ad9c261dd2207c5cb081d129e17f84a68c63124447e863086430c84404402980522c1a4b5cb9b0252006c0118b2f06dd013e027830a8fe3387c5e487f0926b1594544484985c21fec1cd46d595fe128c76c8e1f1e121aa45e487f10a0e1b522c3c62506870bfc094ce151c4e0d0a07cc24b007604a2011c0230042161a077c0ef01e226b200dc0f701f226b200cc0190036161a231ca250fea118c243841517e120be220843f18391fc65b38a6f03891f1e025833d15f905b6380893502d90cf6380833c8f5326cc552882e8c632b9c0dd428f8c4a0a3a2a3c5030b620e12253c9a90b990a3e17f89a880972bc425383d106b20eec02587a90d72151c1478afa8a8f2bc425383591072012a03dc75900f5129e5798ad10c7a1dca100c35f1239071e1ea83ab038d06ce3058ba282d32bec01d83e1053e0e6c5a88b468097012c5794165983a25f2025c9d506b2012c4b58afa819b138c2138164815f2844541404b95fa012c565896f1475012e25386f315fa284c57885cb06b2145c1e88aa515961b4c4b789c7114a228c15a8acd05c20f344ff84b900962bc456683d10a2e0d640b487f1010a02bc12580428097151c100877f0d1e16c401e884912ea03341c28a8700c20a7402581b2894f2bc42538afc898b1dfc347814f1519129e3798a1315962a94369896f1476271c41088a511460f4415a83bf0d560a3c318884f15e6228c45288210c32171c2e4846704ba129c46e826b0f8e0e241508c0e82cb)) (q (ReplayFast.packedGroup 6 0x240c46e88fb0a9a1f3219bc29f07c20cda052c0a50a7502b650a8a1b11d602b203bc4c900ed12867418e85092f0e541ce889086ef2a9437c861b11ba22121a1c27f1a86353c5e2861d0ae20d0a171c07b06be14f417142f19d063a1445085cd120a0e640dd82f0835b3ba413f89e70c6623445d08e59138e382457d8aff142a1a3c76b8d431e12353c5e2861d1c261dd47308e7707922994596872709ea16f425083450b8a2a144b78d010caa2e3c2b18edd09f23bb477e8ef9035a125424b862507be0dda27acee91e023c0c77c8efb035a3bb424b84f48adf2a144b78a388ac739644cc89e11d063a1445085cd073220dc4d44561823229f222bc6b108ad15562358a210bcd05fe57f84d102fe179428940318112155401883a28aab022434a898a800b001457989d48a8f22741c28b13019a09722a1c97d0159150603d8361144d14fe1f08385115e02144c9453d82de01ec1af8361141e264a207c3551cc21c9473b830706f2103a15cc8df057114e64cf864c8a5b0f1c2e68355178e10f20cec7dd12850146028819c836b251c32941af9e022cb4532883f036a000c0d7452987c21fda0cdc27f128e066a130cbe504c1138623c813b09c1148e044839f099513ce00185b90aee1c82270c26107322762263c35907a20e2415d8085088a282426544c592a6239c26d442b8e4e10aa235cbe30d1211ac57644c395da1b6c34185b708dd1086392883f060e29945968420897f02142fc4457907e115a25cc81d05691296239852f0cf1127670f870d14de190215cc2b904c506be7418e85032e0e741ca81ae88e3382457d88d11a862e844e383c708b61ac473087250eea0c1c70982750a62119615a801d0c1616f40cb8ab488ab18746a78e1f1a862f143f886a90a0e1152231c45b15f6382453c445b878e39dc35883a508af1c945328307081f2cb413a8f01081d115674b8e6d078e1ac4392830704ea0ad42de8f01165a299441f83a51d063a144508e7707323984228c1bb0b0d10f63928b2d08570c1c210cf01068a103e2de82b487e319ec0f988ff06ba132a1f6c629031e27f21f2cd09148d0f2673e8e90878f39ec38e43a59cf63a421b2c56f0d95002e00586ca86771b1436543278ade1b22183cf330ba50bae79986ae856b3ccc1e442a9811617ca128c25115e10a9e2638af6853b1ea457e424587da2bea0fac58b03e908de2b6849c846b10841f84229932e2bc207cc16101f107ae37c86d283c71f1457a41e186ca225a0d8c01103d5055e50a815682872a1422b41238aaa0f92079c35714e503b622d8afe8093012419d40cd8a862bf2063c70709e5024e079824480f70034076404d8ada248a025c65d0fe101262298538800b012c57f8afd018e1c04565800512f2161429f88a5056a01344bc8acb14162bec1d2804880db017c0418842809b031c0028afd0d0e0f44565870112f2012c57f8a0b046a033457d400580962bfc049806d009a13ac002814507a20b9412f8123057901b60638acb15fa06c4002825f15fa024c0a280c715961c040258aff07a20b94091806d02c61e440a188c3074601fc03d81e080db2bcc3bf86b900da29da091c993046e0d6c3f1406d81262b2c3808afd00da0ba40548aa5110501b6049800504be1a8435c877f07a22bf40a28acb0e02012c57f866900da106c3cb82a51336020c042829d053e08dc114826115f6158c2a08a1b0b4901b656580930cd2001412f8afd0e02012c57f84eb055201b43ab8afa80db2bfc35085c107a20a7c036826100be220c552406d95fe121422d812300da08dc4cd40cd8e022a940f1409395fa024c0638acb0361024e0668093000a097c0b0824b0051024e0498afb019a012c57f884915fa2bcc002870104960bac57f8acb054e2bea175c83d15fa2b2c38086b90ffa286c15885d109da17a40c285ea854f1e4411a87570ad212fc00a8326812703340258aff053e1344565870115fa1dfc11a80930d3908d620a82ea819b0a9c0028af3018e097c0258aff15fa1054271817502e22bec0668a1b0ffa1fec20786b90efe1c0441e898513d20ac423788770bea181c46f83c6819b1dfc35c823514361fec207895315961c042678b8d150229fc5178a350c0e237c066842885d71ae44c384a50eae2bec14f871f054908b6116847a854f2bcc063804b15fa0a9c21e41e395ba078a153c42b15e50a964c387970b820d6c60e423594360ae4303422f92fa0a9a0f1caff053e1704488805f0821068e236894501ee120c2f74009914216640cb85770572046423d869103c6196a002c0c715961c0457e8aa515e61e3c30c8743000a2ce44bc85850a7e0c1c38888a5056a0baa002cafd018e2bcc55287010c321e3c3a18005154a2b2c380835d11060024549883d0d7e1c4429e40058ea60a940a38a5907a22b2c0258aff000a0b943f1822f046e08d403d81a315fa031c0258aff000a0b94552870115e60a941e88acb0efe1ae450d877314ee18e456e89cd0fc609ac2388569046e08a401e866914c20e020d1c77f0d721dcc57d8a770c720a7c2e089cd183a09ac48e407b85ca13ac1e8816302ba068c0af825b010a026c4ba805b04c20a7404883dd130e133a004caa515961c041ae8883152620f438b85d0800b2bcc57e80c7009610f457e80c700122bcc4a98aa50e0218643c787430e96) (ReplayFast.packedGroup 6 0x3022049caff0a2e0e1c1c2808b14d20d6457e8aa50df6186450d85670ff6254c03c864b0f2a293c55d8a1d09f1007e00f8af30126234a00dcb9b0046006a049c10901262bcc00f8afd01d2032400288950aca08e404e8a408213007c0748093167a058457e8af30aca08fc37c8aa50b5d024e0e186fb01d2007c57e8af3012618644a981090242092c54e86dd02022a943a141218212070c37d80e90192007c579889515fa2a94520863b024104260e681cb0df62bcc00f8afd01d22224064880f02ea05dc0b08173132616c4097880f13a22bf4027889511121a3c50a85e5102a165431d8811075e161c084412f95fe0a541d58afd12a62f443ef840c82132a6c28040e981922bf4579801f000a159407486a50f0e092c09780050aca03a4352801f07aa2bf4579861912a605dc0b78173075a0eac4be810915fa2a9420f824b142a12da084c10915fd04be11c85fd025e1594579868f152228544328b0101ca17742c1825d0b2e2fe41358179079d04be57f84170219032656480c882432bf4444861912a616bc50b8787153903260648aff082e159c579801f000a03a4090856715fa007c06483d515fe2bcc30c895302de05cc1d583ad021225f2090c5fd021b16341ac89b30e5e01e2084cafd010a145c1c788f5149103a61ac88388193159c57e8af30c32007c4a980050d1e285443280c9101e22240498895009e2afc2ee810901d2042457e801f10ca2bcc064889501262a4400286fb104e0484125810c8243001400f868f0df62a44413810901922bcc57e88950126219429d8787021903a611c85db013a2dec12e858307ee03a40a381210bb22f7a090cafd0c32254c06f82630afe26ac54d867d10821f7c575859c821b18644a9892507e62a7404e811104ba160c074826282132bf400f886515e6032455f804f0126159c4a98161167a05cc08481cd0ec2175457e8aa50b55042657988950bba2bf44448a150d1e186400286a5047e2aa412789370ae606ac08c8b7b04c6041c0c486e50e6e117c28040c995fa007c4328a1515221a3c2b38af30c32254c00280c9003e001450a8a910d1e159c57e8af312a605dc0b0816f167a05cc1d588390d4a08fc56c89371166231c4b788ef17ed0326064823b047217643bd80e516022dec2ee825d0b06164c29d81a9029903261ea8a9115fa18644a986fb039620e41b383ab11de00cc064878704961612064ca9d0192215c080880a803f159400f40f5823a045c36b40df8e76229a02cc1eb15f901066a781290686010417f404f958a28d43404041900e03d402c401f86b2001400f83e115fa2bcc4a9804f0f42037c57f8517053e0784535895d082e04240e5804109a622c412584d1016209a4480404181be2bfc027841706b214a40458afd000a145c55283e112ba29ac0f0829f09121e845798619003e1bec0e5897d015a01041f98a9d04d220d42e2889d0a01042657f84170a2e12243d0835915fa186428685fd113a1cbc43c85250b8a0ec2020c1cb0df62bf42e18619019a177457f87870082169c13288b481bf007c0f58afc816b17ac3f7409d92a618ec2e485ba80ef053c15940598c621892027c35915fa2bcc00f880f07c205bc0278afd03d6007a027caff0a2e0a7c0f08417154a25f44c980ad0ed616ac3ef893314da15d200fc0050aca0d6441c86a504921e1c1dc83e115fa2bcc4a9861900ee00142b2835910721a941258249049a1e1c56682df05b20ee41bf83e102ee05bc4c981c70242021415d8aff0d1e2854542894112ee231402c80b50132028404e809f09b204341ff835101be135c4b78a2d03fa0a84415801f009e0e2a03bc489047217f4134807715fa2bcc30c80050aca0d6441c86a504961e1c56682df0b1a0f844a9868f142a2a14518808b0a5203940738267027204cc084407795fe0484535895d0a52105c55284990162022c39788790d2201dc3258a550b1104263b0807881cf022c50a868f0b0628b40fa81fd01ce190c3228405059a053c0a8851516f5039e088814904c60acc166812f09ce0b2c30240e592a6039407385c90d7604242dd45e590ca17743bc45e18aee174e44c8089070517161ca80768b87227c30945b1930e105c49345af95fa239430c80cd0bba14f444a880f15fa222430c80cd0a022ba447888ed0af60394341862b102a1a8c50c8823034a2b143ca85fe8af7244c2e144d387aa25f41e24041853e145c20b8afd0c321bec3c383e106c21754535895d0a522a942d7808b0082186c0018afd0a8a22742804041882215ec269869100810b6e27182db162116be57e86190a522a9404580cd0fde1772020c29315fa01041c38aa50116169a2d5c0f3123e1f7c2ba45a795fa046434d861b0a8a1fa43e78b1e8b4b05bc0e582388b2b24bc3c28a428b1709bc2db8b7a8b0f179c3c183fb0dbd161643285738d1e2a442d7853a8a7b1d345c543d795fa091439185a70f620f5c266453b8bba285435b434f97aa1c0c18a834e82570b0c2ee853a8237046c095453b944a2aa448d85b702d50a1e30d82870e9e20b21cbc787108e053c416419595fa05dc0becaff142a1a3c3c38aa902322a142db8a3102fa1eec3e08b7b0fd2164a0becaff142a1a3c516862d12e625c42c1817d154a284430b81f3032901de14f851711ba0e74001807687230e441cb8b0889f3))))) (q (q (q (ReplayFast.packedGroup 6 0x254c352893112561efc57e8af3000a0d6448a85bb0472065428b89350219042657e80e5113a159402c40cd8c761fca02cc00501ca024c03e8af315fa013c30c801f15f6286c3fd89530d4a033402c80e4819b2bfc20b8aa5019a12bc0a687e901be08e42d2817502ee05cc49989d106c2294c13c8755109604220a6c6f70dea2dec073c5dd0b921eaa03ecaf315fa039400f8afb012601f444a84590c76290203ec0e715fe105c00f8afb03861bec57e8af30c32039450d87fb12a6145c03e80030b8e230443683b30b721e9437982a10c420f8c498892b034a056c2a488db00be1d042bb814c82b728bc57f85170df62bf40278359021901f60728afd113a01f20a6c1470bdd043657e8619154a0e1c28087430f1a302203ec07d003e2bec07380e50126042e00287a115fe070c37d8afd15e618643fd895306b22a94066850101be12bc32383f30fd21f7c1268741028e145c20b8a1b0a0a11cc2a784e9125213b433c817b0d7617741ca89130fc22c4c4eb407d81ce2bfc28b84170386007c57d81cd03961bec5798afd01ca013c50d80930ff605d40bb81731266264c4e88361052e2a9403e8afd113e0e1c30c8afb07a2248448783850fe60b54045815b02f6169c30687410f061e143a685a3181207b458f407d932605d457e861912a60f44280864700fa2be2084cafd0c3226ac1d38501095e1e343bb40e781ca07ac57e40e5800a159457980e501ce2bfc20b8109021600142b281090d4a1e1c049801f15f6039429a8afd15e6186450d895302ea05dc2278a3508d62922085c5fd021904260738aff15fa03942b2810903861bec00f80e50242024c57d853515fa2bcc30c87fb12a605d40bb844f13a228d4524829d0f1a179a084c88d0215039e072801f02ad039657e8af30c3200142b2801f15f6286c04987fb12a60d641e880e5003e2bec57e8af30c32024c4a981cb039a0e240848aa502910396352878702f200142b286a50f0e2bf457986191436254c34780e5023209f42fe80f481cb00142b286a506b22a14518808b0d1e1e1c1e88afd15e6186450d87fb12a6064c09c814d047212242fe80e501ce2a94300872f02a2060a0c9c56f15f905e657f84170a2e24d455281790006171c460886d076616e43d282a100be15dc2f78539028e09f4300417986b200142b28afd15e6254c30c821d0df21a9400f8afb0ff605e428b878714361fec57e817502ee052446a88e1076207cc0994179847217f406f88a710f21ecc45281490fd210a43e785c90446131a0a8c7cf07e105360ba8177155216dc38741498ff6087453688a512b10426049801f15f6001467681c30df60d6457e8af30c3215943fd8953021205242b78afc82932bfc20b8079154a1e5417784070c8e07cc3ef87d50292000c2bb85050a9d05261ac8aff082e00142b28517154a07340e5838903861bec1e88acd15e6186450d87fb0fd21d040a3807d07e61e1c2828473079a24a42ee8a53108e2464131407d82ee264c4e8807d070a0e1c045890311f623741f5861a82432bec3fd88ca81272b2404940e981be285c5ef86b51225032657e8619095e2e62049c0c915fe105c04980050ace2bcc07481210ace03a40648aff01262bf4446810a824317f4086410b803e2bec00286fb082e1fec579810b0f0e2a741ac807882172bf44a988ef15f6286c30c87fb0a7a0cac2fd88d90cfa1d3c1ba88f3104e198c332869b13562a6c55587df151e2a2c236854f145e1f2424386cf04e503a657e8093000a159c00f8af302ea05dc0b0816f167a05cc1d580e915f62bf430c85670ff6254c37d89b30216297c5248ac317660f5c47888ed0b3a0faa074c6a5047e2a944468afd15e6188c3ea8afb0ff6091450d895311b22ba42c583d68193024c00f8156812700142b3801f15f61fec579835901d2052400f8afb01d21fec0a680050df6007c57d856701d20d643fd8af30126092c54e850914d201e2049ca6919da1a3c00f8afb1426001457e8af30ace03a42448619159a254c084823d0f0e024c5428265004a0484064414d94d22bfc2b3800506b22bf455284170df62bcc30c895300f20bbc0f986470c962a743ef87870a0a293c2a788470aee000c09941498bfa052457f84170e5e29a403c4149803e2bec2b380050bb2286c352878715e617f411c8afd0c32254c18d8a8501ea039453480c88267098c0a88192825f18647418e85119e233447f88a70fd2168c2e386f282431f6c28941099cda396470f801f15f60c5470480051af6187469c8d4f06760db4386850705020a443be8ba1138e0f1c0e681cb07121bec1ac8e970ff62bf42ed807918fa105c76b86b10359024e3c3868f039a072c1c486fb07a20d642b38acd15f61fec57e89530baa024c03e89eb11820e5c143851d0cb103a600f8afb000a058450d856702e62cf40bb817507a20d643fd8afd15e6254c30c80930d4a08fc0748aff082e145c55286f9158629a4527840d15762ecc256864b108e01e4427859d09f21e341c6849f05420ecc21440e995f6286c3478a85155204642db8a6901932bec3fd8afd0fd62dec2c98847029e0e5c3a8874b0fd20a2451a8a2f09aa23dc113409395f60f441ac8567159a07342ea876100fa024c5348afb0df62bf430c83590ace1fec4a980790f1a1e542818a5f12de2aec1c3864b0b3a) (q (ReplayFast.packedGroup 6 0x2bc02c811f003e197c4028a1b03262bcc083805915fa2bcc30c8aad0df609ec50d801f0cbe2014217811f129a259c16189331226044408f8af315fa007c32f880500b210bc161891306b2286c4b3893309de1a3c37d8aad0c32145c085826500a60b540b58a11046a0f8c154850101d2011429180a71805042e28b811f15e62bf400f865f129a201402c842f05860d6450d89671266186455686fb04f607340e5842502160a5c1c3818d0da204ac2ee857b05ce2a743a288dd055a07c416241118cda04444b38a1b0cda197c4a68805085e0b0c48983590c9e1a3c30c87870256227c30482a907a2206413181f501ea26f44df807c82232a740888744815f2bfc05785fd113a0482057c5171436007c32f880500b210bc57e8aad15e6186408f86fb04f60654132807b14220fd41e884af0a02244c51b80af06b20b541548263126216e408a4195839a072c28b8a1b0cbe20142178afd155a186421285d506c2000414b8387031a17742bd87f911ba0b9c1568b1e832705d40bb87f8831b0d8c2e1418380b22bfc4b38005003e01ec57e824b04822ab4579861902c2197c4a685d9153a175c37d873f00021a6448b8a1502fb04440bdcaff15fa2ab430c87470e8a1db43e9821703f62c7a099c297085a04cc0bc85dc823f007c564865e822b2bec30c894d011e132c443811f022a082c481807d0cc105e657e85c3069217dc27f82ac820f28542178afd0c32253400286a50bfa048444f889b142217740838aa882670b44149800107c22bf430c895d0a52108c04582ad0b8604cc58f412195fa18644a68120826715ec2a2412187ea244c57e8aad04361cfa085c68f00b22bf41618a1b155a2bcc00285d50d4a04ac133889f0dee264c074823880b3159402c41098b7a344c0de81ae80fb1e343ca8b0a80ef0a5c4c94059800a042409082390bb601f402c8af3112a2bf430c894d0bb21a9403b8afd154a001408486a5049a048411c825704d2097c2ed8afd15e6186402c807d1112253400f84eb0c022ae428081470fbe23d4464848108fe0f2c06e867907d226342098afb0682201450d892d0f9219cc085810716fd01de57f8a910d1e285403b8971127d048603e8059021205dc0b08b3d026601f402c8af315fa22244a6801f09d6105c09084090fbe1032090cafd154a0482099caff142a2bfc3478afd11122bcc00286a5047e2b6449b8aa50a0212bc2d9412182de05cc1d5807d15fa2bcc30c8059129a2ae43ef8109003e13ac00286a5049a0924099800502121a94124824d167a058411f807d15fa2bcc30c8059129a2ae43ef8889095e140446c8177112a007c275880514360ae4090824507521c8c344826f0dea1b7c2db825d07f606240ef873f12661e5455f855482672bec1ea82d302420f140c683ef07d219e44644121882e0f5416983c507de0fa433c847d0a3e0c5c19c84f6821b2f7c3f440778bba2bfc50a868f0f0e2aa40838b7b0b0601da05ec989036501f657e8059113a2bf45798059003e048457980050212043411c848900b2201450d8179000a0424352824b003e043450d823904d22bcc2fe848915fa1864124824d0f0e0d6402c894d09d60b4c34683e900fa09ac21881410cd62a9434886010aea03d43ef80df08e611e437b8a57062e19e424680bd15fe19545438971026501f61af80050d4a092c50d8787040215041338aff150a01f441587bb0bba2aa20bccafd154a1be4072412182f20f441ac84eb061e04820bcc1eb15fd04ce2ee87aa821b2bf45798619000a0424352824b07a20d6402c894d003e13ac0ba8177021a001459e8afd00b2007c17181eb15fd043657d8a1b02fa048428b8aa50df2000c1d884af021a201446a410d8f0e211c099410b8bb62bf430c8ab911b2037c41a87ed03d9042657980590df6043457d88050212286c57d892d15fa22244a6810a82b7001407288b082130d640ad8aff003e042402982e50ba9042657e8059113a056c57f851715fa2a940868afb003e286c02c880515e6186437d894d09d604242ed80df000616e43f68121164e023a084c05902b62bfc0e18afd154a2bcc257801f0212186437d84eb0e12051c3a087e900060f44090415b80b22bf40f5414d8c4a272c404414987be20fa074c5db15fa18644a680e881cb176c57e8619129a15d406f8a17106a1ecc3f680e482432bf420b8517154a15d428087df0a4615dc270410d83960734100801e82172a9428088d9117a22e445f8a1d0ce904260e6899302e6072c00f87e50756042402c81eb15f904264a88afe80fb28b43b287fe80b3197c00fcafd15e6254c00f83330c3210bc26d401f80fa2bf444e800500b2058400f85650bb1024e57e86190ff6254c06f88a7034a230200fc01f00b201f404980050aa2097c57e85db02c207ac57d8a1b0df62bf457986190ff6254c552810b0c8e285c3d9883510da039648a81ec80fb007c002805915fa2bcc30c856502c21764049895301ca07340e58afb15fa0e2403e40e5803e001402c856502c2176445885db0df6159457d87fb06b2142403c407d954a052202cc0e5003e2bf403e88890242159402c407d81ca007c57d8a1b0ff6042443685b90c42243c579801f15f6039457e81090b8e1fec43686f30faa286c2dc862107660a844a988c1145e01f42b2800515e605342e38afd009e) (ReplayFast.packedGroup 6 0x22c279837682572bf4552889d08e61f7c2ba8af2822339b41e3861d1a9e2bf46a18bc502da398473b83c90a5a0d544d4842b05fe2cb431283790dd61a5a053c17702ea2b2410a8aff053e05bc0b983a315fa227437c8aa50ede30744c985a10fbe15d457940a190560282034cced0502029a004c7fb1cda2bf40028e97143605d4784817302de05dc6768281000235ec25680091c1201a457f8ed70d1e055c542896f16921a140fe8e590ada2b0c1078957176a114c70f8633062a28cc1938d0106da0fe4386850701961c4c3588d391a8623445d089c7107e2994596842b0e4e12541838531068a0ad40b685bd1cc239dc27a40cb9d063a146058905035501a6000806915fa2962034c3d102de05cc1d18a1b02ee05d425687a515fa28cc03487e310aa214417283010abe155c118822513262a9404d8085088a25d433d805b0732032c02180dd04c101a650d800502ee05d400084ad1466128c7748d01062a39640048e091cda3a5c7848ced050235ec70f80690ada2d2476c812107ca18cc193836d0e1a141c69c847080d3001408886a502e605bc4cd8a1b02ee05d42568a330f4a04ac0a28069118504ae72c83151c3e002470480051af618740ba80011a02353c005836d0e1a141c50d8177095a28cc2518ee91cda3a5c7848ced050234e4148877d1742271c1e380cf18f9042670f8e591c1239b457e8d4f0c3a002c1b6870d0a0e1df45d089c7078e116c3588e610e4a05b41838bc504ea2e5c08482b4824333b41fc41159a2634540de81bb036e0e42034c1ef00d1030e043806908f2030c29941119cb20c5470f80091c1200146bd8ced050234e4148832706da1c34283821f049209340b9816f13360e8c3d78a1b02ee05d400084ad1466128c7748d0107a21e947368e971e121be4088814518fa09fc5c78115010e0a5c03484a90a5e19e413880b1070e132c045851d089a202c76c81a5157611c208ac14502e605d44c982f301360bd40fb828305090446000861d1cb20c5470f80091c1200146bd8ced050234e4148832706da1c342838a1b02ee05d42568a3309463ba46808e6d1d2e3c243be8ba1138e0f1c63e80cf9cb20a04148877d1742271c6a7827f171e350c5e2816d1cc239dc1e4856314ca0dcc1bd842a8013286c0b9816f02ee05d4067800115fa002452c40cf95fe1a3c542896f0aba20ac050caa90141027e06785768013286c57e817702ea12b404f816f02e60444245823107460f543d281150d4e002418082ab10a22a944c9809b010a111402b8975132219ec2bb839904c10026002816f02e6027c000817502ee286c05084ad022215b46808a35145e0c5424584a31dd23b646768d391cb2040c3d28f09167a35ec70f870d0a0e2bcc1fc8121028a033c6768281052231b422988d11742350c2518ee91cda2bf474b861d0256302c004412b8e261ac4392830704ea0ad42de8f01165a299441f804b14f614c430584911746012463e412199da114c140829102061df45d08454819f00e40cc80ce823f3a0c7428c0b11fe241400481910fb104560b78305074225f2088c00502de05cc1ea86a513360c1459d897c81430f545a4856d13360c1416c8380813f286c0bb8175095a027c0008afd14b1027e6768281000a34e4148821f044a0f5400081030f4a39b457e8e97143605d4784817302de05dc6bd8e5907461ebc4cd87e30d5625f40b282d905fa387c04d80850a3a38cc519844512ea1c346808ee900b602c428384a315e631f413f8b8f11a2350c5d080af1db2027c0a28091037614c402583c70d6210ac5968a65107e0e947428e7711fe3984597812918da0dba04fcee91c3e00141128e6d15fa05d47848177000235ec04c8bc50df2028404f804b11c20adc1ff83c706a21ac406d842b050a2cb409d814914c902be3c38afd0d1e2aa42e781190b6e2b8447080af0a8a1f3c233401b9c3e00146bd801a82170bb4531410781161d3c40540e992fa27e2057c7870496164c0a781a6814f06d422940598f0e092c295401f952e15ea000c0590002234c57940018002084c002800102c2007c074800115f602bc5a18182803f0014000816101d201640578aff003e001432f8967142600045798afd02c2092c30c8aad014e041c37d8b430216176c458410b95fa18644a6817c815f0d64002800102c202bc074410792262a7434c873e81d315942ec40af80022bcc02c8afd003e2ab430c83d1000a07345a181610fca058c5e6868d015e10940dc40af800a07345a1851702c21f940b18bcd0d1a109414b81c90cee0ca402f875b04690006000800503862c3400f865f14520162000c5650001029e57e889b07e9000600f80a715f601ec02c842f0cbe2bf457980af014e2bec02c842f15fa2ab45798619023e007c002865f12ce1a3c50a80e9142a1a3c02c8967003e01ec2178afd155a2bcc30c811f0cbe1bec0e581cd0baa09ec216836100020a4c0bc8a970bba15ec36889330266200421984bb02f60ab454e8b1f0f0e2374153851d070d03a635281070f0e05d40bb8933147e046440b8a971422244c5bd8609095e2722057caff015e03a42fe889d024103a600f865f00b205d451440af853e10bc57e8aad0c32197c37d81cb039a175413d8361085a00040998179152d029e2b28059023e007c32f88051436064c2178afd15e6))) (q (ReplayFast.packedGroup 6 0xf840bb817500020c04197831d1102168403289930a7e026c28c844300ae02640a283d502e62cf40b783a303620c044c984a90102027a04cc54f0132029429940b195fe25bc50a8596814f2bec426831d0c7e0192030c80d10262b8411b400782de05cc1d1817702ea001c5198061000e25e40b781730746002457d83e115fa05dc0ba829f014e0b84026880d10262b8405640a782e6002457d816f053e2bf400387dd154228cc4bc83a307c205d40bb8591140e12ac2b6817b099a2cc428e897d00461bec53387930135018657f8a150b1e11242c0402384ce2bf40008aa110e6228c57e8a3706662bca003c16f02e60e8c0048afb07c22bf459e817702ea3ba4030816f02e60e8c0048afb07c22bf40ba8177053e04ac00382e1101a204c3538ae1015a2614158846f04ce264c2cd87df0351001e37c8195130a25bc099814502e6002457d816f053e0e8c57e800708de008c47589db02f6146c058808500fe07040408af316b21f7c0cc81f6804705dc09584ed032a001c5288afd174a04cc0a2816f02e60e8c0048afb167a008c042807f038202044ba8af303ee254c23d809f088a07dc423817880473964000800915f6040c0028d7b02e605bc69c8ced05020a440ca898515fa001c0ba8d0100d223445d0849d0a0e350c090812b08de2e944b78ed9053e128c7748e1f07463a5c1f08e6d1c163c244c98bbf12fa08bc14587df15e618642e48c6d0cf61bcc29181ff037614c43f88e1308b6389c7308c7d173625ac011855280c32bfc3478a8512de28542ae865503fa165c150856d099a2cc44be80850716010c37d8a5d14ce08fc04d81ab088a2414325404399da0a0469c829115f60e8c002800112de28542cb856d166225f4042868f15fa2b0c1f0804d0b3a032c16c8a851c3e3a5c72c8e6d0206382c6bd805912fe23a46a7877d174223141c08043093a2c64229806105f6141c6a18aef1c661c4c5e28b671c2631f405341a995fa2a9431e40ad8b2e1704056419988e611dc274857701ba2712058cafb02de05cc1d18993177e25f41458ac70b922bca003c001032a25bc0bb817300122bec0b7829f07462bf40cc819512de05d4095817713a2002451a8afb053e05bc0b983a315fa00045528a4b0ede2a043738c1d02f6264c5df897d0516266c30187df0abe02c42908c09073a001a0ccc4ab02f614743db4007800e13220cac12b02e6002457d816f053e0e8c57e817502ee27fc4ad88eb02f6170437c41339cb200040048afb020600146bd8ced050234e4148877d17421274283812b09463ba474b817515fa1be404a8ed919da0a04148877d1742353c70f8e6d1c163c24680812107ca350c5e2813282f72bec1f08c1d0a8504ce3f88e1314e2116a095c00915f60a7c002816f02e60e8c1f08afd02ee05d42b68ac315762ecc02684cd16620ee42ce897d010a30744ba85f90a32146c058813314ce2e940bd89dd032a0514474807f12fe095422281930fbe04ac0c8419582f6285476c8001000a05d40048afb0ada35ec74b8ee9094633b41408d39052239640818f090efa2e8424e850702f9064e57e87710cf6302446e875d1095064625284a8831b350c3898bc503071ac43f8842082fb39b4680816a82f72bf40028177001205bc0b983a315f615b459883b912fa0a7c60e808512ea17e40998ba514ce02c428d82d907c213341e6817b028a23a403f809112fe095422288e102f214bc1a8867908020764254417b800a05d40b781730746002457d83e1009a00045d981770ada2cc44be808512ea17e46bd8e97158633b41408d3905223964081877d17421274283814e82f311cc23d87df090a242433d416b99da0a04148877d1742353c70f8e0b00d2350c5e283f90fe2384c1e3811302cb1ac40abce61085639dc59683c914c9053e2518ee919da0a0469c82910efa2e846a78d011cb239b470580691a862f143f88e1318fa0f1c05341338002292a095c4dd09d22242053c6f90b3a34e470f8e591cda2bf47848ced1a022e3c0898e611cee0f24532837b08562cb41b98ed913321a3c7428c0b0232241c46e406d8aee08b2004c06d0012286c0bb8175100a12b44288afd113a2a942ba8af280ef1c4c22b406d80022bf452c800900ee157c2ab83b7076a053c50d8177001220140ba800115921fe40a28afd113a25241e884ad146a28bc3d2821515fe09e40b9816f0df22a940958a4b0ede07dc036807f13260a5c33b838702661f7c3c180a6829f0004564880515fa22741e88e59000a05dc50d827902ea12b45178a35029233b41408d0102420f9431983151c3e39b43fc821515fe128c7748ed91e1235ec6a784fd0efa187437c8aa50e1a2e84485876f0a0e1c4c69c8d43178a012c41f83550e4a0c1c13a82b50b7a3c0459683791cee39840b68129053e1b9c17f805f022a1892053cc09180d01de0008afd14b2002403b8009014d01de0a78a1b02ee20140ba800115921fe40a28b3d15fa22740b78173074625241e884ad0f4a085457f86f9154a242c3b7806d025607bc0fb823f026601fc03b414f9cb20c5470f8ced050200140ba80011a0205dc09083e50c660c9c6bd8e0906da1c342838a1b100a12b451a8a2f15921fe410a8aff09463ba476c82791e121df45d089c71a7204420a4cc0b0d2e0fb4374895e82672bf457f83dd070e) (q (ReplayFast.packedGroup 6 0x2e84320850700de1e9c4e383c7019e31f2037c001000a15b40038239039e0754098823d0492093469c801715f62bf455287fb0e5e3a5c50d83d11af621cc00d84eb03ce2ed41e983bd0d7a2bcc530805307de103401e806f0cf2211409682a30c9902c6058800507a202cc2b4872f00fe1cd41dd88831549031645288a31006256205dc25f0d42096a059ca1b0002165c35d86b508de187c55240b189463ba47368afd00022a94433861f1db200fc45288a30bba34e4055ce09000a35ec67682810c3a353c1b2836d05221df45d086410a0e3a5c57d8a1b0002165c2b480390f4e350c4e38bc508c502961248b3281472cb47308a651cee0e9204cc3bd07a61aac1f78af3081a19e45c2409780022bf400287a71496147455284eb07a2001c0f38bb5077a0f4c0178a6115e61aac1f78619081a01dc32587df047208f40e7824d0492030406281d703a219e44a780a306fa11f423c80970a66035409d80d3017501b60368bc481072bec2518ee91cda2bf44e383c70d621c940b68e611cee0f245328b2d1e020bac2b582b50b7e21c476e899902920fb4443810e810333b4229407f837e2c3a039c72906620c941de4063828a07bc4f287df081a2bca02fc6a1176901463da88a1094213a4015857708f500e66768452803739647048ced050218746a7836506da0a443be8ba10c82141c6808f0909463ba473689c7078e033c63e401795fa000400b8ac9113a187c5524017800a001c00b825f1a720514000806102060f4457e8d7b003600e457e8aa48073187c1ae803f114a228c4b28051037e04d409f82390486157c2ab824904d6177474b8ced05020a4472c84a31dd239b42cb857d142a286c5038d011db2382c3d280690056018c0cf88d1032e2e8432085070e261ac4392830704ea0ad42de8f01165a299441f80391c6602ac1a5403996ce2c6401c8e1e80a3000430f88a3114a17741ae896500c20f444be80ad0df100e61988a8280370014003801700c20f442b68b0f0a1e0044474822111860ef41ae802f0d562bcc57e8001154a07bc525840d0c3214743ef8407027a02042a7401795fa0004552809f15fa000455286f900c20f4400380170072005c7058afd154a1be41e8856d15862aec0088af300a218644a9835d007e22944518a4d0f4e2594119804d0bba09ac2ce846f0b9231b400d85db114e0c643a887bf058e083404c87e88037387c0028d7b1a7233b42298d43178a384c7138e6d1cb20004081828105221df45d086410a0e1fc41e38afd0ada3a5c37c8d4f09463ba4003823d0f0e211c63e801b1cc239dc1e48a6506f610ac59683731db226643478a15023218a2028cafd15e6254c30c8001154a1be452580510bb6229c06f80770e2a1c4408b811d0105014657980010fae1f7c57e8a4b150a14744a98aa50c3207cc20380050ada005c7058e9700c2040c1e88e591cda001c67682811af608e469c82910efa2e84320850700a2019c0768483090a154c0408d010ca6350c1878bc51c3e1fc470983c71c4e01fa028c00504720f44000825b12fa24740e7802f13020ef40ea81d7016604c4201835109d2036c039854f025a174c3b440398c3e219c2e08add114a228c02f89650bba165c05688eb05c225f42088a07028200e43d2830b006a014204fcac9113a187a04cc7cf0de5020e5c086e08103174c2bb407f89463ba428e8a85028603b476c84c1090a1ac4784842b165a299441f83a51142144473b401795fa00043fd807f0ada004457e8af312a618643fd8a1b00022a9437c856d15862aec00b85db114e1ecc43c875100ee0d7445288a30f4e08cc0a985dd04d6167412e85c9061a0c6200bc0050ada2bf40038af312a631f43fd8a1b1d2e1be41e88239047a1e1c00b835d114a228c52687a704660c0c1dd85dd108e09ac007814100ce0f34261825d0056067c58285b70dde2aa4214826d1629005e72c80051af633b4140827f0c661df45d080010206001c69c8d43178a1aa4283823d15fa254c30c87fb154a128c7748e6d14961f5c0f98a850fbe3b6400b8001150a3b6428e8e59000a35ec676828104fe18cc3be8ba10206350c5e286a90a0e001c11c861d1a9e128c7748e6d0282019c076814308fe120c24284c10aa63c246808b8f0c4a0bfc70a868b078e1ac42158b2d14ca20fc250819709d200aa00bc25b12fa0b6c48e802f1e121fc41e386b108562cb4532883f1142065c2cc8577027623043d284788023004400b82d9133501fe55286f90c3e2b7445288a312ca256203bcafd15e6186437c8aa5114e176c52580df0e2a1c4407a406d84fe350a032cb6700ed0186150829f15fe1a3c5428492800f001c0008afd14b1015e2da86da801301fc0418056800f2bf40bb81750002001c564800915fe25bc04a8a9912b5016e44e8ac912f2199a02bc44500d90026003800900ad006670987f11c4e0f1c22d86b11cc21c945cd8307003203bc13a85990971015e0b78afd02e60e8c57d8ac9113a0a7c37c8aa50ede30744c9897d05161f7c2ba8af2800f05d40b9816f02ee001c5da856d0162001c0048afb02de05cc1d18a83176a15b41698177053e015c02d8979014d016e57d829f061e08c40b7817307462bf40d8853f1326021404d897500b60cf44d5806080af2bec14f816f02e60e8c5418bb5044a08c42b683ef05a6) (ReplayFast.packedGroup 6 0x1be43b78e591c3e33b414083e509fa1c3428386330efa2e8430e8d4f1cda0e1426686e71a72022c0f983991a86154c5e286250fe20bfc70a89a51cc2116c74b87ef15e5006e5408afd14b2396418a8e1f19da0a045d98d0102420f9427e870d0a0e18cc3be8ba11e121fec50d861d12de3b644bc8ee9130639b415885dd089e274469c8a351a8605245e287130fe220fc1aa842b165a29941bc8e971cee03347308c7f18da010200bc9c70036177430b8407002e3a5c4a481f3004a2bf437c808b0fde2bca012c94f0aa62e5c5e2816d1cc239dc1e4852d13520bfc69c8624803700146bd8ced050234041f286330efa2e840008afd14b239644e38a81062a387c27e870d0a0e3c243fd844f13a234e451a8110802f39b41e3845b0d623984215816d165a2f145328b97107e00743058196802b0dac69c8e830319002657e8001002e0054012801515fa00040318015002e099c57e800706b6021400d835b000a2bcc0e08671028a097c50d82670ff6254c49489590056228c004402595f60f54011c6f9154a133c56e80851345006e1e884a31dd239b457e80010df229645528867099e396430f8ed9134600fc44e88a30bba34e40554015802e004c006856d15921cbc0428bb500362bec2fc802300022bf400b80150026001c00680050ada27c452c835b1592006c57d8965176a3c2472c8ced050234e4148877d064e35ec5d08371093a141c74b8ee90946009450a8ed902f9009600b80150026001c0068005000215b44f88afd1af62964564835b00362bec4b28bb504ce02142fc8a4b114617744ba83d1009a3a5c72c8ced050234e4148877d064e2e841b8849d0a0e2b0c0a7401b959215b400d842f00422bca00dca1b159200142b68017002a004c003800d13e20f441ad8085009a2ed469c8e9715762b0c1338ee90946006c50d800115fa00144f88a591cb22ed4676828105221df41938d7b17420dc424e85071c3e25d438583d11cda25942fc83051e12292c45185dd0b3a0524389838109463ba41e88005077e1aac6bd8ced05020a443be8ba11d2e39b457e800115e631f430c827f015e350c76c8bc50049006e00d800115fa00fc7368a591cb233b414082910efa0c9c0028d7b17420dc424e8507138e0f1c30e8d01019e31f200dc00115fa296472c8ced05020a443be8327000a35ec5d08371093a141c5528ac91d2e001c2b6872f15762b0c53a8079150a176c76c823d0f0e006c4f689fb01060204511405f9cda3964676828105221df419380051af62e841b8849d0a0e271c1e3861d000234040678c7c804b1ac40258420802f2bf4000801700b62a84012861f111a208445288a30bba0f44519805f137609ac3828afb00c225f44b280ac80c72a8430f88a3114a1774410805b085e017e51986511376059a028c67f04c500b600888e9118600cc2cf802c800718a40018e8311420da42bc4025800215b400b8afd00b610bc579802195fa1f743b38943098a1e9c199401795fa000452c8afd0002005c564889d0c3e2a9200bc01715f6396457e80070162001400380010ada1cbc00b8afb14360f4472c8afd0ff60084135807f004a2a944f680510bb61ecc579895310f2149c03b88a50f4e2d6c58e40519c1200146bd8ced050234e4148832706da001c000856d00fe1df45d086410a0e27ec4f6826b15f61fec55d8ac31d2e286c57e823d0f0e01443d3846f0b6e2aa476c808318fa01b2028c005000215b411e87871c1235ec67682811a720a44193836d00fe1df45d086410a0e27ec4f68afd15f61fec55d8ac31d2e286c1e88a4b150a3b640408d43178a01cc041402580022bec6808f091c1200146bd8ced050234e4148832706da2bf43fd80070ada1cbc74b8a1b1cb2128c7748e6d0efa18745d086410a0e00945798c7d12a601dc3d3812f0e26033a012cd7b0ada3a5c039801a8043005c00280070ada0f4472c8afd00422c3c012873501521af41ae8062804b001c002856d0a1e1e1c12f8d39161e051457d87fb0e5e3a5c50d8afd1e12017c0128e09000a35ec676828105220c9c1b68afb062a387c3868507028a097c000856d09463ba47368007150a3b6401c88d11742271c1e386b108562cb4532883f00a207ba012c06f06ba229445183bb099a177425683cd11c2130c32b896100560af437780250852096c13680870aee12a2037cafd0002292a010c01715f61fec00380010ada1cbc50d8e5915fa2a940378735015227b44fd86bd06ba21cc28e8a8500ee001439a899b005e02a41ab835d15fa1af427d81231d2e0f440008239047a073c3c3824903aa075c0e88131056e100c1be802102160f4c2ad8af3007a19e420688450a71008670480051af633b4140861d1a9e0d941b68d3905221df45d086410a0e3b6457e8001154a128c7748e6d1066271c1e386b10e4a02cc09d812d032e265441f802114ca154c5968f0105d615ac15a85bf10e23b744cc8e771cc205b45e28d431a02194a059c4e3050a036c29980e106a101be00b8e09000a35ec67682810c3a353c1b2836d15fa000457d83150ada3a5c50d8e5909463ba47368f091a0201bc5798c7d12a609fc03b86330f4e1df470f8ba10e1a271c28383c71a72033a037c001002e34047848e09000a35ec67682810c3a353c1b2836d0ada3a5c72c84a31dd239b469c82910efa)))) (q (q (ReplayFast.packedGroup 6 0x340409040179c162bec7368afd0226398473b83c906aa1c941838275056a16f47808b2d06f20bc45e3401380022bf452c8aa5001225bc76c89791dd226144c18bb3000a001c00b800d0026099c1ad8085056217744018975004a013c2b484e505d20b5c0528bb50d1a2bcc1f783e90a020e7425e404f943613b40008afd14b23964251800519da35ec7848d01009e227474b805315fa00045528a5906b602144ba83d115062bcc30c86ab1436280457e89d1146a2144198867b07e208d448188fb120a0fac15c40539c1231f413f8b8f1a7233b41408d4f0c3a0d941b682910efa2e8432085070039013e57e8001154a286c2db8a59010a0d6c009800d0df21dbc5258c1d14fe2a042fc82a10bbe1934104821115e6186403e88ad0f661d0c38a8711034d009600080091766286c4c2801704ce200c4c185dd09da2bf40428013001a001401289e902e201cc69c889d1d2e01ba012c00115fa296472c8e1f062a00146bd8ced050201b427e870d0a0e18cc3be8ba10df225e4251896f1db23ba45d98f091a02048402785f90049013e4858062802f286c0008afd154a1be40048007002e13ac040804f0ad2048c17489f313ea0b5c5258087012e014c0a08af301ca12bc3f780c70106067a029cafd0c2e0b5c17284eb154a1be412d80530d7a08d40f98af30fde031c0414097800a001c052800115fa0b5c004897909d629641e8809702820262043c005000e013c2b480a5002e2bf416b800913ea27cc1748123010225e417284eb14360f4455286f9130a260c158826504b6050404c8af30f56039458240838e320ae2027c0811c120004004897915fa296472c84a312de3b647748bb3000a35ec784804f113a3a5c69c8082809f000457e8a4b150229fc552800917661be452c8f0919da0a046a7861d06ca00146bd80811c120db44bc801709d6286c72c84a312de3b6477489851306001c3fd806d003618cc6808a010efa04842ee8ba10c2e19042838d39003a3a5c4a486470fbe214c4228af31226170c02788190b761c5c3a1874100fa051c0cf84790a960f9a041cced0502353c30e836506da0a443be8ba10c82141c6808c7d04fe2e3c00ec61d1a9e39b457e8d43178a384c0e283c708b61ac47308725121a0c1c17f82750c4a0ad400e88fd0b7a166455a4081802e0b9448e800912f2050416984eb02e22bf40308a1b07a2001c3fd8081104222743d38b1b07860c042ab833107d211e4454872881032bf45798953000200244bc84eb14b20f4455286f913062ecc003876f003628042ee8617080e1f5c03b87df005611e4020c4850bc1006e42a8851081a2bca00bc00115fa0024002801709c627a44fa817100e6227474b8d3900dd005e18a8e1f00022bf452c8e59001233b414080051af63c24680812107ca18cc27e877d0e1a2e842838017113a018a00bc00115fa296472c83151c3e00146bd8ced050200245d98d0102420f9427e870d0a0e18cc3be8ba11e122a944bc84a312de3b6477489831cda292c00b855f0aae0104002801700022bf45258aa500122ecc37c8a590ede396418a8e1f1af633b41408d0102420f9427e870d0a0e18cc3be8ba11e120f444bc84a312de3b64774898500c2020407186171a72006c74b83b50a8e18dc5794081800a00045408afd14b2396418a8e1f1af633b41408bb31a0204841f284fd0e1a141c319877d17423c243fd8a1b12f2128c4b78ed91dd2260c73682b10bba113c4e88d39146a350c0a48bc50e261fc441f83550e4a0c1c13a82b50b7a3c045968a651d2e03345794041938e04241e38e97076a00942ee861705de34e40204073800200243fd80051a7201bc74b807305620334579407395fa0004525800715e62bf430b8aa50ff625244198a7f14361be42e1804f018e2304064878d0e2e1c643cf82b90e822a1c43b406f92f23ba42518e6d15fa296472c83151c3e33b41408d4f0c3a0d946bd8e0906da1c3428382910efa2e844e383c712de3b640368d43178a05b47308e7707920d543928bb314ca2cb478082eb04ea0ad42df88711dba158c680812080db33b422940639d2e000457e8a591cb225e4251896f1db23ba45d980051af634e400d40418c3a353c6a18bc502da398473b83c906aa1c941838275056a16f47808b2d06f22f1c74185cd022a0a3a012ce6d15fa296472c83151c3e33b414084fd0e1a141c319877d1742271c1e38a811e121fec50d844f13a234e451a8d4302922f1441f816d081d006e70f861d1a9e39b46a18bc50fe20f1c22d86b11cc21c94094830705fe09d42328624802f000457e8a4b154a00245d986f914b21dbc72c83151c3e00146bd8ced0502340409083e509fa1c3428386330efa2e8478483d10c3a353c4bc84a312de3b6477489831cda005c0008afd14962a04552800917661be452c876f1cb20c5470f80051af633b41408d0102420f9427e870d0a0e18cc3be8ba11e12286c1e8861d1a9e25e4251896f1db23ba44c289831cda018400d80e30c2e101c0128d391a862f143f883c700823a5c031808b0fde2bca031c383129e23ec1cf81bb0c4a0bfc70a89a51cc239dc1e4835508562cb41bc8af31226170c02787e10e2e1c6c38c88310e821b5c0c48310808339646a18bc50fe2387c30e8d4f1cda005422d8383129e39841cf8450804b2bf45528617080e) (q (ReplayFast.packedGroup 6 0x7f432a88a50bba2bcc01e86190055012e000800915fe2a1457e8a4a808b285411e803d127a04e42ee403d80b208f2015c5db021a229a00fc5690ada281a00bcac9031610bc51980e30d762702009caa5013d002657e80010012004c00b8a59000a001c4bc8af309d6051412f83d105ca007c4bc82e507a200140038af312a613ac0a2825f12de01ec169806111862c3c121855f0aae09240228267114a185448e822d026e04fc06e8679066e111c22583e908262ca41c9829a803f2bec00f8267017601fc0df855f0aae090c0f1802b049200f200fc7fb000a097c4c180070562177413288c304861e1c0f18325003d0116002825f000e25e4172807b1186090c1248787161e155c2af82d307a22bcc2758145130a260c15885dd0afa007c18781e3007b0cb418f833108f206442bb80dd0f11007e12f8a1b0b6e03340f186d906621a4409f8602802f005c0008afd14b1005e0028001001225e400b8afb084e3c2470f8d7b1a7233b4140829115fa01b44688ba11c162c643af849d1a86128c4b78ed91dd22ecc72c8507003e227474b8019007a14c46808120807b39b457e860b09220d1c1ef8064803f2bcc57e803d0c2a0004383895319da0a0400280070026097c69c82911af60024036875f11a22e8424e8e590a0e005c57d806112f2109c78483d51c160514251896f1db23ba44c2898317663404090801f15fa254c69c8d43028a001412f80011af614c45528a4b1a26345437588fd09221dbc0f9840715021bc40228262803f006474b891305522a94525850113461dbc00f83b5070613742748497047900f600489850afa2bcc15885c9130617740258e9712260a3401e826515fa254c003801312f2005c57d8bb300c20f540a2800504be2bf437c8aa50aea140430c876f0fbe007c07984ed118615641db8b0e809700040048bb312f23ba44b78ed9094600146bd80070026097c69c8ced05020a4457e806d11a22e8400b8e0b15f6109c7848e590ebe12742838019130a15f44c185dd13a22bcc4a9806107aa350c0a28d0102421be45528a4b0c3214c43b781f3080e2a043758bfb008b007c24f87a50d01006670f8e6d00322bf200bc013000a2bf4003801710422274022856903d202a403f81c10e690116000800917661fec50d897913062bf400b88a50bba13b44c2846f0b6e227474b8a51007e20846768281000a001c009825f1a720a446bd806d0ebe23445d0849d14b2396428383d10df2350c70f8145094625bc76c8ee91cda113c4e88d01146a195c08f81210e261ac4392830704ea0ad42de8f01165a299441f804b0a6223f42488af312a603dc21481070121005e57e800912f2004c0a28005000e005c2b481e900fe07040f7873513ca1af43ef840d15e5005e0008afd14962a940048bb30df229643b78ced0502001469c82911af601b43af88d11742127472c850707a2350c4bc84a312de3b647748985130639b47848d010242005c30b8407009e2bcc0008afd14b201845528e591496005c30b840704ce00245d98a8114fe1be43b783d10ff6286c4bc8013028a001c12f89530fae07cc3ef80f3003e1e94276868111821fa401285cb0342010400781bf026a117409f87870d221a6c0458383129e0114449404f88e2271c74b83c7129231b40f98af31226031c1548bfb129e14c4597816d1cc239dc1e483550e4a0c1c13a82b50b7a3c045968bc70b9a26a41b78c7c808303a412d402592a61fec4608a1b10ee21ac434882900fa0fac0aa874909361e8a00fc02b008208b200bc00100122bf45d98d0102423c245408a7f19da0a0400280070026097c69c82911af601b43af88d11742127428387fb1436350c4bc8145094625bc76c8ee9130639b415885dd09da113c4e88a350cae052438980170a621fc441f83550e4a0c1c13a82b50b7a3c045968a651d2e033457940178dd623f40d18a2a8027000457e8a591cb2004c57d81031c1600146bd8ced050200244bc84271e12005c69c82910efa2e843208507067e18746a784a312de3b647748bb31cda340400f889d1d2e2bcc63e827f171e350c5e28e13038a116c7308b9b06a631b417f8625017a15c200fc01315f600042138f09002e01ec57e82e51496013c57e8001154a00245d986f914b21dbc4bc801315f6109c78480171a720c3c27580611c160f4472c896f1db205045798619003e009474b86370aea140415487df0706253c1cf872a804b00040028af318da35ec676828105221df45d08c7d04fe350c5e281c51c2634045c7814102061904283833f09d618746a784a31dd239b422d8e6117361f5c1a987df05fe009423c404f897e096a012c4830299007e0008afd14b239640028d7b19da0a04004897900262bec2138f09002e34e4148877d1742382c63e827f1a862f140e28af30c32292c5408a7f02061904283830f09d60f4455286f90c3a353c251896f1db23ba44c28983176639b400382b10bba007c4c185dd1c16384c57d833f130a2ecc57e8ced1736006c2be83530d0231b44e882ff0cde15c200fce6108b63a5c489894d0aea007c3ef80df08f22c142bb8219066a022407f86ac802f39b40008afd14b239640098afb020600146bd8ced0502002403686330efa2e8424e85071a72350c5e287f1078e382c7098e1f0c3a353c4bc84a312de3b647748bb3002e) (ReplayFast.packedGroup 6 0x97c0008ac90ada34e40a28007130e0054410858100122bfc20a8afd114a228c2ee859d1cda0f441df86ab08360eec52d8a4d14ce396467680251e12128c5b08ed91c3e3a5c55d8ac31dd235ec081806111d208cc015897f013608fc12a80850a3614642228af318fa25d413f88d117421274283803302a22bf2019c03314362774705819316321f7c4668e850e261ac42158b2d14ca20fc5b3834b09d214bc23a40339a72229445185dd0ada2b245268a671e123a5c55d8ac319da23845e185610d0611bc636804911161fc41e386b108562cb4532883f1d0a18a448188fb0a9a015a017cafb1c12286c18a836d0e1a141c01e8ba108a62342016c001002a2bf445288a30bba39b472c8ced050200142b68ac9000e002457f8025064e128c20a8ed91d2e2aec5618ee9130e35ec0168007000200142b68ac900122bfc20a8e591e12128c76c8e971dd233b41408d7b020634e4148877d17421274283802f143605f2017ce59020600146bd8ced0502002457f8015104234e4148877d174212742838007082a2bf445288a309463b647748007130e177400080050ada2b242c08d011af633b41408d3905221df45d0859d1cda2bf472c8f091d2e2aec56180691a862f143f883c70d6210ac5968a65107e05240b5402d8efa2bec7048ba114360db424e8052804b0a0469c8290802b1be400a800114962bf200ac001000e002457f802700c6001c0048aff004e291453f84151e12128c20c841b1db200142b68ee9002a34e4025827d047a1e1c00080050ada2b2413e8d01091e27ac4fb8ced05020a4472c8e1f1d2e35ec57e8e6d00b2040c01680250f9e2bcc63e86890d8e1b045c78bc311a2350c68a8531174231b43548bc9069e1fc41b783c700bd00967368afd000a00042b68ac9091e070413e89f11a0227ac4fb8ced05020a4472c8e9715762b0c6bd8103005a23a402087d5172600bc5798c7d0b96177413f8b8f10ba18544688d430236101c5d085990416127451585070a62015200ac001000e2b240048aff004e291453f851d1cb2105478484a30832106c76c8e1f000a3a5c2b68ee919da0a046bd8d4f0c3a0d9400a827d13ee27ac680823d1a721e1c148877d17420dc424e85071cda009436386c11a8634545e287f1078e1ac42158b2d14ca0e9473b8e6102520bfc3128c7d171d009672c8ced05020a443be8d4f0c3a0d940028d7b17420dc424e850700022b2474b856d1cda00e457e8ac907a22aec561856d00c200ac1ad83a312fa010401986bd0b962bcc419885d0c32046c20387e9004a082c3a18045062500e64e38039078e350c3588bc5085605b4051401599da0a046a7861d06ca00040038ac900122bfc0138a4514fe147472c84151e12128c20c841b1db2001474b8abb158615b477489871af62bf4736804f0d061a2438a8d3905221df45d08371093a141c01e8061002a00ac1ad897d0d7a2bcc206861903f21d0402187b8802b39b457e800115920f4472c8e9715762b0c002856d19da35ec030802b15e631f430c827f0e86101c00a878d07062374604887b145e1bb2027ce6d15fa33b41408d4f0c3a0d9472c8f09000a00045648e9715762b0c2b68d7b00ca33b41408d4f0c3a0d94000851d1cb23c2470f800515762b0c2b68007130e35ec0b9804f07460a7c69c858115f63824148859d062a0db43be870d1a022e84283803907f2271c0884065847a34e43c3829102321b7c3be818f17420dc424e85070e261ac42158b2d14ca20fc3f88bc508a6350a031caf315fa254c03b405f9c2a26940b240599cda33b41408291064e396470f8afb1c1200e418a836d11a2350c3868ba10a0e271c1e386b108562cb4532883f074a3a0c74288a11cee0e640dd8e6102da0fe429840558e26060a029c5070079012e6768281000a0004564856d1a720a44193800700122bfc0138e590946105476c8e1f1d2e2aec5618ee9130e35ec57e8e6d00a62bf40028ac90ada0514003800915fe009c522851d07a210545b084190836261c030804f014a08e411e89f111d2093435e8af30095014e57d8e09062a0db438685070072218c01e404b83ba07bc20686190fbe101c23a843b0f4a13a405c89551301011643e807c808713c4167403d9e122bec4e387fb078e16743588149084100ae60e8232804f106c50d88eb15f61c7c25f879680131cbc50a868f159215b4025800915e6009c4108a5b15fa0f443d788a50c32228c26685dd0056080c0fc8610804f00045428a4b15f900260258a850d1e0014564856d1dd2001c4c380531042189c412808d004e0f4420d843f0882013c004402791ae28b40ed802704fa0112013c007130e00045428a2d0542235c002856d159220843138825096602341e88581142a1a3c01e805902de05cc013897f086e015421c838b05f20bcc050804280a700045428a4b15f9013e0b9899307463072025ca1515923a5c2b68ee9000e261c77d8739082a106c784804b04be013c4108627105e34e4119805e809f00045428a4b15f9012e0038a15130e1ce42208419087e2a14002856d009620843138c1d13260f44004404b80022a145258afc801308f41c2808b1279001e0048aff0002001c4b78a850df2133c57e40078ada2b241e8804b10420efc3558afd00122bfc542868f17d6076c52d80050ada001c3978a1512de))) (q (q (ReplayFast.packedGroup 6 0x455189790df20f8400885a915ba2bfc4248a070ab2005c05440118ada2b244128afd15e620840ce400b8002002c52c8afc8017005400086f90022002c57e401195fe025457e400b9cb200440028d7b0002005400380090736212400f8aa500420b0468081270ca618cc3be8ba1138e1be404a8ed900460c5470f861d1a9e002c704836d0e1a141c78484a31dd239b41e38019113a1dbc0138a1b000e092c19080f10b3200dc57980b50055009e41f83550e4a0c1c13a82b50b7a3c0459683791cee39840b68bc51a72350a00cce5907360c5470f861d1a9e0004002801f1a02002c6bd8e0906da1c342838ed91e12128c7748e9700322f1469c8d42804b001c00280271161008650d89ff0c3e1ad4062401180222bf200fc56912d9004672c80051af60a7c00384d100021be400a80951a7200241cd88490046109c68082990efa2e8409382c10ca6350c5e287f11e123b6418a8e1f02061c3428383d10076036407c84a31dd239b400883c70aae157c00f81611d063a14450819701ae0e5401a834d0fce05fa00fc83f06aa1c941838275056a16f47808b2d14ca3a5c1da890b0dce118405b8250802b001400380010ada22c42ed8af315762b0c56480090df2092c412850b10421aac57e87b7081a2a9430c8879150a1f3c02388a701be2bfc08087ed10921b7400a4009800a0004004802112f228cc37c8aa315ba009457d82e1000e286c503801f002e20ec3d78af30bb61aac3c5402585c20b7450340218002008452c8afc8043002400086f900422bfc04a8afc80430094010800100121be404a8afc80433b6401083b71d2e001472c8afb062a387c7048d7b0c3a353c00084b51a02002c1b6870d0a0e128c7848ee90012001c09382c10ca618cc3be8ba100322f1469c8d42804b001c12580210aae157c004802d053e13441f08024805b000437c809515f900ae4c1898501ce0ac2010c0010042296457e402795e6000437c8aa50c32004c485809d114e260c4c28717122e1742010c61d1a9e00140038c7d13ce0d946bd80271c120db470f8afb062a1c3472c8507143622c42ed8af300120b8400086f9024e2bf47368095154a186443c8aff008e229c010875302ba34041ef86530c661df45d089c7107e00ac74b889d02b500ae38986f9012a3b641aa8aa5081629944f4800d007e187a013c00518fa279c0048d7b05ba34e4148877d17420042012c22906120492008c0010206001c01d80051162176c57986f9049635ec57e8e6d14b2025455288791cb22bfc07c83df1746003c2058e97013e027405a82b0801f31f4636819a80131be400280070ada2bcc45885db00122bf45db8afd033a0ccc237400d9dd22bfc76c84a3087900260008ac915fa0f4400280070ada2bcc37c88b10bb621e455287b30c321cf4453826902c217645d98abb15860b84006800115922bf41e886f9154a0014003856d1162176c57986190e7a229c1348c7d13ce05842ec8bb315762b0c170824b024e35ec01d82df05ba0b6469c82910efa2e84004806b0701002657e8a591cb2176c08180610e960f447368c7d13ce3a5c6bd80091042229445183b90bba16743df869704e20d4420083ff056e0ff400882850f4a34042c886530815002637c87b700122a1457140098df21edc03c851d150a0022006cafb1436149c00a8821114a228c1df85dd079a00844f681a5001e09c4046806b06a210041ff82f703a60bcc00681ce801f0b842ce87bf04e20d4420083ff05ee074c1fe80c305e6003400781ce8043254c075401595f6286c37c8afd154a1864453874b12a61edc2068093080e07b412c8206802314cc06980bf0719002656b83a2800f0024003898700022bf45508021004a005417080110002002457e805b07a2001c4c380210cce1e9c2458afb00c2208445d81e5114a1774053402595fe16a2010c021002300040048afd002a0b840038987101a204c5708025002a2034000881315c21fec57d8afd00121f74519805b07a2001455082e1000e261c2b6804d13c627dc16480110d7a0d74031899314ea052c11c8a8500d62bfc020899b0b96260442d87d115e621fc02884c4804b206c04a802b099e1ad457f80270b2d005600a8009000e261c0008a33140e0092015c05b15422b740544025896612c44c386f915462b74412805b15f90086564856d15fa1e9c004819d15e50056004842f159215b40108af2801300040038009002a2bec3fd8afd00471be44c38095154a2bfc30f8415114a228c4ac4015800e0054258800100122bf41f086f9130e02542678023154a2bfc01387970c3e165c13284de802b0004004800715fa0f8437c8987012a004c0118aa515fe1e5c56e82df10490026000800915fa2962004c009000a2b242b683d10fc60d5c1ad8993002a01fc05d4015800a00042b68ac900120f443f1835706b6264c6768281004a0c9c7368afd0f4e396474b8ee9000e35ec6a7877d0c3a292c5d08a8506e22bfc76c84150836128c3cb80271e1224740f38a611c1231f41de864104fe1aac28380771a7208f46a180c1178a31b46488e13038a15c41e382ff0d6216b40ab40098012000457e8a588013005472c8ced05020014000856d1592001c0048aff004a0c9c25184151db2387c74b8abb15863ba44c38d7b15fa39b445288a30bba34e40178005005a) (ReplayFast.packedGroup 5 0x1c12581610486002c57d803b11d20f5407c84d100b9002e1e88003000e00140b08d3911f2340414c87fb062a000437c800915fa025476c8e6d1c3e128c774825f0496090c0df83db1e12049c6bd81ef03ba2964552802302ba396416086530ebe23443868ba10a0e002c4e383c7001a000c12f800704960584014400d832e20fc1aa8725060e09d415a85bd1e022cb45328e97113a1dbc01882ae801705143da83d104be092c0b0803b11d20a7c06c886f00160224068807501fa03ec4a5400b943e10740bf4009800a000c12f80070ada22c2001c0030012000437c8afd00162bfc5428095168215b416b400b8012001c0008afd02d2000c551897900160024003800500062bf40ac8169154625e437c856d15862aec16b88b115e6176c30c85e30e8626d41ec89b913620afc13b86ab040a2ee43df8a0d04e61b0c501400b8c3e122c16b40038002000c52c8afc8007002c0018aff03d62bf2001cafd154a000c37c800b113a1dbc004800702d2056457e8025076a0004004889d0036004c4c1880f0df2001c1258a1b089e2bcc2ee86cd0fae18dc30c80b5108a0aa401d808e8017000c00086f9001e00340008afd154a1be400180950012001c0b1800b15f61fec1e884eb04960584011801110420b5c1e083c30aae0cc45798619046a0c240c3818108d1004672c8001000e0024001800502c6002c7048d7b0c3a353c57e8aa515f605643fd802105820d941b681271a02194c319877d17421904283898300461be404a8ed91e12128c1728e9709d63ba400d844f0bba099c12d814115e634e463e87d7003a1f7c636807108f214dc2418104801f2bfc04a8afc801b0024192800d130e0c8c57e8aa5000e0b940b183d109d6092c0b0801105ae155c2af830908f205041c08af3030a003a008c001000e0024001816300162bec0ac8325001a260c4c3832315fa2a941e884eb0df2092c0b0801b0ede113c2ee82670c2e079c11a815f02821ca40c3847904d208ac21a8308801f186411a400d8002000c57e8aa50012001c0ac816300162bec3fd802080170f4437c803b05a62bf404a8aa515fe134414f80d9054a0c743018b1b094d000e72c800909d6000437c861d1a9e001400381611af615b45648e9715e631f41e888b10bb2058c4f387a7048e2ed43f185db06ca01ac0a080671a722bf47368291154a1edc30c88790efa147454288a717422bfc76c875306e2094c0ac800302ba02647848ba305a6382432085070e261ac40068a65107e07145e2800f1a850026004800b002a2bec3fd8a33000225e4008801700b62bf200bc00115461be456e80a9140d0056003803b1466)) (q (ReplayFast.packedGroup 1 0x2a1400486f9099e2bf2001c00b12f2001c001800500120f6c4248a33140d002e002800304be001c12581610486002c0b182e51185002e002800304be) (ReplayFast.packedGroup 0 0x57b8af115ea00040018aff12de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080000008000008060001000000000000080086000000810000044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080000008000008060001000000000000080086000000810000044000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000008000008060001000000000000080086000000810000044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 52, 59, 85, 86, 91, 103, 156, 173, 174, 183, 207, 235, 243] 0x8080000008000008060001000000000000080086000000810000044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
