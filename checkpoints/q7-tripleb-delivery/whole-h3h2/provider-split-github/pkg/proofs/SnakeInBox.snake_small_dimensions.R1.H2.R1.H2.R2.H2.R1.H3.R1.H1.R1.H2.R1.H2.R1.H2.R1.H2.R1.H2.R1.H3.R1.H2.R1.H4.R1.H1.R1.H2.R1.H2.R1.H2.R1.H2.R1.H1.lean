import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be35c4f897)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x110e1a432)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4e89b) (leaf 0x150870))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfadee25c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xc4d82302)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12ce52278)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd613425843) (leaf 0xeb5cf252)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb4561234)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1388c0)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4b81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105e04406)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x123896)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13a66d280)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da394668ad)) (.fork (leaf 0x14224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x109145) (leaf 0x1288a0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13683c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1005f93f0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x121812)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13466127c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12c828)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbd5732e4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x125643274)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x20238440861)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1338b6)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1428d4)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xe2dbe37a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17e2dc578a7)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x113e2026a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14620c11803)) (.fork (leaf 0x1b62744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12f82e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc8589310)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeedd63aa)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb8569236)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12163b272)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4b81f) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10960b414)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x124898)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x141852)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16626c49883) (leaf 0x148860))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe7dc8250)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1035ff260)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x122894)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13766727e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x5b036)) (.fork (leaf 0x1b22644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12d8aa)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc157b2f4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128e4a276)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2b44e88d)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10e615266)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdd5b3364)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x1438d6)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12781e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f636c5d89b)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x111e1c436)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762744d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfbdf03de)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc6d8623e)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13d8ca)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xed5d3254)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb6565234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11f637270)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1be2844f81f) (leaf 0x2b9))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x132834)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd5da4246)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x102a03) (leaf 0x13b66f280)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a228448889) (leaf 0x1478de))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe6dc6250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c668cb)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11762744c)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2744d895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1025fd260)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xce595242)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13f8ce)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x4e01c)) (.fork (leaf 0x1722644b889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf4de2258)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbf57723a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x126e46274)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023c440871)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10d613266)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdc5b1360)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x15623445883) (leaf 0x14267d284)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239464869)) (.fork (leaf 0x12223c46889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec568ab)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x114e2226a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xff5f725e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xca58d240)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x13365f27c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba56d236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12363f272)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xde1ac2784b)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10a60d418)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd95ab248)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13ee76282)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe95cb252)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xb255d2b8)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11b62f26e)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x131832)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd1d9c336)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x13866927e)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x72064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f86e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf8dea25a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc357f23c)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13c848)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d44e895)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10fe18268)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdf5b724c)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x145e84286)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe0dba24c)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x14227c4e89b)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11161b434)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11f88e)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12de54278)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12a8a4)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb5563234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11e635270)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4781f) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x106e06262)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd4da2246)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x13ae6e280)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224446889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe65c5250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x116e2626c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1308b0)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xcd593242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x134e6227c)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf3de0258)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11d80a)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x125e44274)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xea1cc32863)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10ce12266)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdbdb035e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x141e7c284)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee39c5b8a7)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11462126a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfedf625e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x120890)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x13e84c)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12b8a6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb956b236)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12263d272)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbe15c27847)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x109e0c416)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd85a9248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13de74282)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb214424809) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb155b2b4)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x103e00260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd159b244)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x6704e)) (.fork (leaf 0x1b22844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf7de825a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x11e88c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x129e4c276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3345688d)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x134838)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12689c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe25bd24e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da394568a5)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1358ba)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc758730c)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12fe5827a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee5d5254)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11b806)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x139842)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x108e0a264)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd65a5348)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x114a27)) (.fork (leaf 0x340580a012223846010) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe75c7250)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2844e895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x102dfe260)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xcf597242)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10a175) (leaf 0x136e6627e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x5602c)) (.fork (leaf 0x1422644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf5de4258)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc05792f0)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13b8c6)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023f44087d)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10de14266)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdcdb2362)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x142e7e284)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe45c1380)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11562326a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d81b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xffdf825e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xcb58f240)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x133e6027c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf1ddc256)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbc5712e0)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13a8c4)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xee1cc2b853)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12581a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13f6774ec)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea5cd252)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11c63126e)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xda19416825)) (.fork (leaf 0x14227c4d897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x105603262)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd2d9e33a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x140850)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x7506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12e82c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc3d802fe)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12be50278)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3545a895)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x110619430)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdfdb824c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x146685286)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe05b9370)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c5b897)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11161b268)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11f80e)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12d653278)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744c895) (leaf 0x14a864))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12a824)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb4d62234)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11de34270)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1be2844f88f) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x106605262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd45a1246)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x13a66d4d8)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3946686d)) (.fork (leaf 0x16224446889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe5dc4250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da394668c5)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1368bc)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x130830)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x121892)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1346614c0)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x85)) (.fork (leaf 0x16e27c4b817) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12c8a8)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbdd742e6)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x125643484)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xda1ac32863)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10c611266)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdbdb024a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14167b284)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe35bf24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c578a7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x113e2043e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfe5f525e)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x120810)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12b826)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb8d6a236)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121e3c272)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xba15426845)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x109e0c264)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd7da8248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1418d2)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe7dc838e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb0d5a2b2)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1378be)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xd0d9a244)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x5d03a)) (.fork (leaf 0x1722844c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf75e725a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12964b276)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3344e88d)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10e615428)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12681c)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x144e82286)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12789e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2d4568a5)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13583a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62744d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfc5f13e0)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc758723e)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12f65727a)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744a815) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeddd4254)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb6d66234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11fe38270)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2bb))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1328b4)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xd5da4346)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe6dc638a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2844e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1025fd3f8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xced96242)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13666527e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x4f01e)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf55e3258)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13b846)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023e440879)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10d613424)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdcdb224a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239454869)) (.fork (leaf 0x14224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec578ab)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114e22442)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xff5f73ec)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcad8e240)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13365f4bc)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbbd702de)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x101163) (leaf 0x13a844)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb215c2a853)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10ae0e264)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd9dac248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13f677282)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe9dcc252)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xb2d5e2ba)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11be3026e)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1318b2)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd259d338)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1386694d0)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x73066)) (.fork (leaf 0x13e2744d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc357f2fc)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13c8c8)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3544e895)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x110619268)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x145e84506)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2744680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe0dba372)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be36c4f89b)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x111e1c268)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfbdf025c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc658523e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13d84a)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xecdd2254)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb5d64234)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11ee36270)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f81f) (leaf 0x2b7))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x107607262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd55a3246)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e23bc738af)) (.fork (leaf 0x16228448889) (leaf 0x14785e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe65c5388)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11762726c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x101dfc260)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xcdd94242)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x134e624c2)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x87)) (.fork (leaf 0x1422644b889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf45e1258)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11d88a)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x126645274)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xde1ac33863)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ce12422)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdc5b124a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 8 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x11318f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe3dc024e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1622bc568ab)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x114621440)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d88b) (leaf 0x153876))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfedf63ea)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc9d8c240)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x132e5e27c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb9d6c236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x122e3e272)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xde19c27847)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10a60d264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd8daa248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13e675282)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 37 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1298a2)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xb1d5c2b6)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e003fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd1d9c244)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x6a054)) (.fork (leaf 0x1b22e44c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf85e925a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc2d7e23c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12a64d276)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2bc4f88f)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1348b8)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdedb624c)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x145683504)) (leaf 0x1ee3bc738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe2dbe24e)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3945a8a5)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11361f26a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x152874))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfcdf23e2)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc7d8830e)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e2644b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xee5d53a8)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb7d68236)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1398c2)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2bf))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10960b264)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x124818)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13be704de)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023c4778d1)) (.fork (leaf 0x12e25449883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe75c738c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6b8d3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x102dfe3fa)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x122814)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x136e664ca)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x5a034)) (.fork (leaf 0x1722644a889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12d82a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x128649276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023fc4087f)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10de14426)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdd5b324a)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x142e7e4fa)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x115623444)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x154878))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xffdf83ee)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xcbd9031e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e604be)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbcd722e2)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x124e42274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b23542c855)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x133836)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12589a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x15226444809) (leaf 0x142854)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xeadce252)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11a804)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x138840)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4b88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x105e04262)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x123816)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1408d0)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x79072)) (.fork (leaf 0x17627c4e89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e8ac)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc4581300)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12c651278)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2dc4f897)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdfdb836e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x146685508)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x238c1b84211871e08421b9c0e101d213620aecc8102ba320a1b4c0e101d2137a1b3c8cb03b10d9643981f906450d7660082e518050d6e0a186b10e690d66143839e86af2f6c5f6434d98620554619434b99360d2a0b1c16319490d2e0b18ca286932024403888a86670ccc43a43438d0e1a5c191887086770cec26c433f90d219ac23f84b2867723dc26d421d843a1aec43c43398bb6143a0b1cc9f02c6328219bc68708fe134a188c31110d10cd624384b0864721cc0cd81d6862b03cc0838142862312c448284ae861721a4335823e83b7076c43942ed85da21da0ebc1d710e50c06343865684df09bc43a423f90d21ec424684b0847308fc11c813881030204226887685eb0b8c16f814085e712d443442e78ec20b9a176c11d0e620b9e3b28142859b12e443442c98b62244c2d542c186820d5c43c883f05650af643883b9012a06e2159c6b510161f8a153c71b0e3a04ea152c29b053204e208ec8770e5a047439842a390d20c64150c07b01e10a3e148828f02710a7e6608cd083ef07dc5ac429d83ee2d5a149c1f716a909e60fb8b5282eb05d4536426982ea29aa130c17514d109660ba8a6684af05d4532418b8316297a12ac18b14b9090e0c58a5a8483062c52c42358316295a0d7c1af148108ce0d78a3e846306bc51e422f835e28ea116c1af147108ae0058a30845307444ec422183a2275a10fc1d113a9086e0e889d2842f02844db41b7836e269a10ac1b7134907260e4899883d307244cb41a7931207a40d3897a842707a44bb4211872214a42d7420f89e213cc445420d90f21acc40587e4840f1acc40586d8840b051c22087210869080e5b58b6d040308a443a41f7969a00045a741cd80f601d20dac9af136206ce225886e8137026c43841af946a052451b418b94a6295429b4181948622fc522417594c2053453140fd9442287c4f988b913e9028e50480fc8017002c50d8a0902e6002c0d881d11436028c4e489d913d6002c0e880a11436028c50e8a01140627cc4fa89e713ae07dc4e3417393ba22dc4ef40a3941226fc45589c08017080405181d113b606c44e681cd137a06dc4d6818102ea062c0d781b302e6002c6678ccd1279002e005894a82e705cc4ac41b38366258a0d7c1af12e1062e0c5898082eb05d44c84181836a267a051c1d1036202840db81c913de27c44ef89d91392272c4e089b9134e266410181a7030225e44bd897512d2028c4b3420393122614265420183a206c40508a05140e27cc4fa81f313d627644e581f7936e26bc45289b083e727d44f989dd1166277a0f4c1e912ca05144b341e9830225a20e8c9cf029627420d8c0a1039a26ea050c1d103d206c40d38181131626344c2897912f625d44b480a112cd07a60e4899a83a306dc4d441cd839a07240da899c839b06dc4d541c99326000c4ca41b79342051c4d141b582ea06c44c74175831605d44bf418b835e062c4b741af836606bc4b041b3836606d46668ccb127506d60058948836705cc4ab41b182ea069c4be4175831605d44b6418b835e062c4af41af835e06c46658cc9127106c60058946835f05cc4aa41a782ea06044b54175831605d44ae418b8316069c6648cc7126d069e0058944831705cc4a9418182ea256c0c0818b198a330c499418b801625020c0c173129d05d60ba8181198e331449a41818016250a0bac95102e721944a6400b90c224fa004c00911de002a0b5c00911da002a0b1c00911d6002a0aec00911d2002a0aac00911c2002a003c00911a2002a002c0051136001a0a6c0051132001a0a5c005112e001a001c005112a001a000c0011126000a0a4c0011122000a0a3c001111e000a0a2c001111a000a0a1c86710c6221a0a0c86510c2221209dc86310ce220a09cc86110ca220209bc85b001504ce42c800a825b2144005412b9066002a094c82f0015049e36b800682471b5400341218da6001a08fc6d1000d0476367800682371b2400341198d8e001a08bc6c5000d045634f800282271a6400541118a92001a087c547000d04362a28006820f150c00341038a82001a080c53d000d03fe29d800681f714e400340f988ee001a07ac475000d03ce239800681db11c400340eb88de001a074c46d000d039e235800681cb11a400340e388ce001a070c465000d033e2148006819b109c00340b5884a001a056c421000d02ae20f80068153106c00340a78832001a052c3ef0005028e1f3800281430f94001409f800e0f8c002409d800e0f840024099800e0f7c002408d800e0f74002408b800e0f6c0024089800e0f64002408780060f5c000408580060f54000408380060f4c000407d80060f44000407780060f3c0004073878a0022038c233000901be118800480db08bc002406b845a0012034c22b0009019e10a800080cb084c0004063829a0012030c14b000901660a4800480af051c0024055828a0012026c143000900fe0998000807b02ac00240398146001201ac073000100ce0388000806301b4000402f80d60002016c067000900ae01a8000805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x309413c426198460982101cb69040509665b3825884872d94121424196c209020fbcb2f03ed08be596822e84372cac10d4215964e0852214cae3084b2b34210cabd07232a9c12bca93046b0584540422d944a07a20b0c34d02c2095c11a8a47144608b20b0c16114e50d36506829f93c227da0dac97503690a764b981b484530a741148425196d08a61148cbe853b0a7c14e842519690a761148cbc82bb057463f842918ed05760ae8c8685270a4c63e842918e90a4e0ae8c8484f309e42158c2e84f30d3461c426184c210ac6164261869a30da101c26104f2080c5bb427988622e12130c42f1725096612c826104062dd2130c431170509662178b908487090c12c820316e509662188b80848710bc5c742418482090c1018b70848710c45bf4241885e2e320fbc1f704820e4459e424188662d2a117c29d045e0e4459d422f88662d2210dc29304360e4459c421b88662d1a10ac279042a0e4459b421588662d12109c21304c202dc52582428427058453b41e983d20964120822f149107a60b08a74836b086c21081b5042a07a4109844a8997148c4374345868a1f5c43c44c798f2085c63d43c78ee60f1a136cc0118060fc4136443b90e6056c0ec4435828e10ec21a422190e61a1c11044c1828e02bc0488074897b0d0443f43d5828e025403a43d3900e20241ea83d2878b21a424283c4840f001410344b9868e21fa25bc5c1031e288450f84ef09d211340978868896b12842ee820489670b6445482d289631e5c483879e895f180443744ad800e1a6a161c2c310ed000600086a289571f8c43c43cb800a1b620b5c16b079512a62588868894f12cc43444a58cb221ca24ec73310ed123e3978876885b000c21642c5858a21da163c2c710ed0b2e1658876867b055419e4483828e01d2078c0f110d111f60a28036846f001411b437186e221f223dc1490a1d06ee0dd8870837b06f443841bf837e21c223cc7e510f111de3f3887888eb1fa443c447382d62172133c26710e90026004885e88e3196c439446f8bfa21ba236c7df10f107760ee887283bf077c439446b828e10d2228c65d10e50f3632b88728463194c439421f80120f320e4c87910420fac1eb40b7846202dc5148a2b1442287c07e81c9016e28a450f8a2109d1072643481251412283c4fc81c902e7277424f89de816f114410f8a0902e6087c504846b08a202dc0e489fb13c2086c21081b5042a07a4225821312e6227c4ba446b843e2824228886913ea27e405b81c882e727cc4fc8173039102de4ee80b713bd11a6439865512361962233c247049a04e2063c0cb018e04e2232c8690cce1124179446390d2101419f44618f2a24a43cd445f954616ec552445b80120f3222cc7690ee2222a225c44b130d087e10f8a12884f109c64a4455884e324a228c21f142906d60da89b2884310844e1427b977a09ec5df444d8b92064c0a183f5800a05021c8cb3303e62cc2141cb0515d22b82136c76b111508ae34386528443126c3294217872221d20ffc7630ebe222a0f9c68b10e607fc43841d990e607941be41a590e607940ec81a3834a068c09c419586ea06540bc41d184da21d20d8c14507e906be4378605121e18020c5c5170bf90606390871f027505d617082dd1111028e5de8283177d02863cc892d0f29002e0c0844d02ea062c0db8a51035e088410b800b014206c40e88a31143e28cc4ee81f30146277c4ee8a21143e26bc4d880d5094a21a2051c9b71396028c4ef8a21138212f2051c9d9138e275c4f68a010146285a10bc21713ce08ac07e89fc844308ac07e8221140228640058a32889b058453d4181951e2a34226818114fd11360db8a4d04aa09a4119c16114f106de119844d043e28640db822114051136517821f142628245168a211176287a10fc1b713fe27f40f981c9834e278a0dbc1a7042e27a20d3c21f089a11440db81c90896069a228c1b51369113621089c488972614209898288672cfc0038b4088632de40028b7a885f2e1c1278b888857309c1998c28885310a443c8c73104631c2214cc7106f631ca213c87f19220e946474425996205ac65942299972002465d4221842e27b411484210362272210bc221084a06d410b44258842271a0dac9af10de26c40da808110d105865378a7102c221f20dcc1b910e1108e28f85fc884326fc04d89c087f30fe4258441f8dba1ec41fd8700883b180c437441b8a6e026c0dc441988f611f409d441790f21f9449287e6882b1cac43b440b8bf621ba203c195111103fe2d380ff0b550fce047814087e33004601835d0ee621da0e0c1c110e10e961d283eb10f10e7e1cf887e87df126c1f6c68709a501b6167806d05a9040e0ad838102f103ee07d81030b510fae420886e87d3135c1ed83e789c6050a1f2c4b710d10f8e05c80bd02710f861aa835302710f7e1ba837f11110f7638887170285093e43e824f10e90f6e26b80e309a50f66396887687af1f8443c43d589fa13fc44543d3901a2024403880b028613dc27c888a87a331744078c5e879f1dbc3ba814287931e74484879e878f1dbc3b587750286170c445437b86f621f21e2c43f09610f0e36d813a877f325c1e08c9886d321a42708369096d09ae1358874876f2aa455f43af90e6154432e43ad868e21f21d5c73510ed0e9e1a3887c86fb0764439437790fa)) (q (ReplayFast.packedGroup 6 0x50a210c8770bde123a14ec47f08a108e62638a9110d217644fa8421076e183411c4253853a094c2e78bcb17b22f142d044fb853a164a218c25309f50d362638430842b173410a42438b9a090a0dac4c7036a0d3458b42598b9a0962267c5cd099d084e2638212836f131c0db4161836a131c0b040b7898e02da19cc4c7036a0ce2315c1b5098e1082314c1b5098e0d345884627898e06d411c4235898e06d411a422d898e06d411640fd898e06d407e4257898e06d412b8aea8897002c225442b853a10aa0aec29d02b90a4e14e829289ff173c27f44fd8b9e13f2130c25304c109e61298c1b04f118962e78c3e890b1214244813a843b1ae410e8876805b05dc016817c845708ac439416d82da05bc09c462385062b245694621811a103c1f4461f8c6a18cc0a1461d83ca056c0bb45f18f5a17c2040c08110dd186e51084e9143d07a643b8be106ba07a230cc87302ce185e0fc81de84ef0e040ad88e706e109d613a8277111118565d4887517922f2c309c27b176218465ca8b9c8453058c217834b045110ce19982668017131c219800b15220632005c2130015173e43e83451875131e52184c71486291409a44c790f2132c522429d898e21f20dac1b50bb221a4204829c8b9b17342e7887684a7307c60e82530f7a21a2114ccaf0451126624c84110a79183e43480bd03ca0104078460d88be29fa305c1590bf5182643b84470eea1052029c053007611f2189c31306362222303c3330f8a0b620d8c499082206c2302c6a50c071afc00041259442049450f460186120bf22ffc495093204ea2fec05b0bf7010423e44d989b202a4269452b90f2050c29586b302461c222fac86909c610042bf85f391f2129a273c4e509ce222a2bfc57f10d117c622483d88bdf23ec1d5437b90460dec43c45e7881211f40ac410788de041c2574101820216a22d0cbd717d62fe42d045e584fa050226ac0e501e613522d9c5b30285178e04d81b88bc31a9c00040e181d2038426a41e997ca069e5fa8c0481fb069c07e81e88bb30a7402581b48baf2e745d8418d9546063455245af98020bc460141118a52200c08885ae8bab2a8c2e48aa48ba7080416c43cf98020f3c60140ed875603b41ec4197832e066409c45d19546170455245cf96b608745ae4253983a094c60f45cd96b61ae45ae45bb95ea18cc57b45a189f2142427d8c1509fa09842d045b98a3a20342364131888204ea097ca21143e04bc09881408b6b2fa42d8cbf9181116b602e8518864707ec19145a18a0230fc2c9859d9892166e62a8c608b2710ac1498163085e08cc1a582548b172b4c5744589888e1cda067c86908021c0c20e80cf11f20f922c3c43d08d5160e1eb810d08e9077643981d7118607721fbc3f70361160626e890109ad0d6e35b80b58e0202d438442ed90ee0bb4173844706b515fe20084e307c915f6270845709b115ee43b86b7107e0f622bac40510421c022b9c45d08d515c643487b7080a21a42248671095115be20785ab019a135a1d4c843075221da298c877088e14c220ec0cf016a129a075c46f01d610722b6c86909c2110c179456b90f210d429545678cca0eba2b1c3b910e1156e05d80bf027115560dd88c10379153e09d85430361153633285510cbd152e10b83708a9305e445e817e8a8f20fc437454587f606c22a1c55f0aba04ea0abc1570271150604d809709a514fe2ac8557027512b607a80f9095914f61fe81b08a7721dc220883f0a6114e624d88690cce138422187b105e5142e063850a8a6b039407984d88a6721e441f86b7095514c643b86b70a0d14b6434844509c20bca295c87908ea11dc35985278a3a050a08fc477023e0f5a291c7d30faa04ea290c6ad000110d6405880d028507062278434836706cc43441bf90e206fc45681c08a33010405f815108f9144e0d0819f0271143e33f8661094906160c2818905e914360c281890281142e19482fc87d707e40f2814f03c10ea61f583a910f10c76249846a84a70c743dc887684a3094412981388a133024605835d17ea2f7c5f2450790ee1ea41ec450597322eb2120cb991765085610a82408a072bec588444d95f62c5a214cacf15c9109e5678aea847308e455f416182c22a6a212ca83153510860b08a9487232a0c54a434d867210a457e433984ae1094573425784ae1084568425784720e445604239846a095c555423582c208d454b41cd828e004c14781cc82c308b40b08a84806f003c006814500b608e401b4075828e02e403d819900e90a7e2e0818f089909a62ae87d5029214bc28b8338834f069c13441e9834e283c0f4834d144d08b60d3822d053e28420aec15d084d10ae21584268a03316463244ff9882313227ecc41189513ee60c827889f32ffc60744f797fa303a279cbff181913c65fe8c0c89db2f6c5f744eb97ba2fb226fcbb91799136e5dd8bce899f080c5d241f7963a07da266cb1f03ed11565798b0888972b1c56d400b80162ada219c00b156909a6507822c834f09a40d389e484d327844fd4229995208a212acca7045108ce6538cac816f02dc54f4213816e2a72005c0b700162a820dbc213150d02de219823304d2095405b81b7149d10ce1098a8a8863084c5444229995608a20b1cc9d02c5109e6468426885f322c22a415d98de0572215cc6d02b90a4e635829284f3) (ReplayFast.packedGroup 6 0x8d207ec17301f90ede3ca83b684af1e540b9825688971e54225400b8f2a002c5638adc82c70efc0b1434b877e0d2a3ecc6d117ad1f5e3ca8ac48fa31e5456147cf8da22f623e6c7b7081212a23e5c7b70af51f0e027847c8f7f11fc1f384ba8f7b047418a47b58a5220343824469833a066c2344037808a00da114c3bf02ba08a23d9c7290acd1eae00388888a9b1ca42a6444d889a086a10fc32f043d0efe1df88708f4f2bbc14147a3862a1e7a32fc5430d0e197a3cfc2f311e60b32237c1c710e10c562378315095d1e5655c819d1575188e5708aed0c451c465de8711177d1cae395887e8f27089409c47918cae31523c6c34110fd1e1e43c880b08e9055e0af81568513140c10a4075812a0a2403a478190e607ec34781dc8ed304e41f182a507a91d8624587b10dba1e623acc879101618ca16bc2d7115a0b62091c119024618ea3a4caf5038a2bda39ec1c715922bdc569867e816707ec0ad81e50166078239dc11b024e18ea39cc37b06e11cd609d8245000108b60b98a090c3608d2092c173045a04922efcad515d21b620cec19d0bbe21ca1acc3b906b11cce3d4818109611cc634c8bb48e5f21dc3db844908291cb604a82ce8e5723941cf47298bb6177409d471b90ee1054496848e8e2b1c2c43e422d845a186a389c34110f91c3e43b87a90755126636e84988e1b19dc19386f08e17056c384c38106e11366173873d0e8e1362372c6e50dce12a2382c801124e200a2c9c0410b250156175876f00a91c06439866708d10b4604b82d08df7187c37cc21b15fe2c52168c2cf11b60b4227fc12102ed13363d684490e6d086e27f821a842b13fc10a422f89fe08ba263c4ff099907de27f81f6851712043d887a0832714741f34055898e0502026c055009a05f2023c047032619720b5c3a302d506e6145872310ed00ce018803303711bd60188035059d1bc6182828505f91676124838f06ed13ae5ce8bb70dc6136c5ec84eb17d213c45fc84311812140434f859d09f51b8e5db86148dbf11fc333865e868b0d1443e4545882215122ddc5bb10dd1b665808ac9085117fe3fd89310ff917963e285fe81472ef45df80a30bc91b5e1a3887c8bff17fc09d86dd0f39015e43881fb037a015c0dc46d5977a0f745df44ff964607bc59040b789fe02dc3698a98816f02dc55846d395462a944648a908da32f4c5e8828b0e4621da2a2c4890a890816243820489eb21e428f86b708db11b449883d689df13bc27a814286070bf4187830311110a8643481390ab60a82367c6dd07ed1b360af85fc8d9721e4255892308ed177e2ef886e8927124c24b813a8d9310fc23546c794fe10945568aaf031a2a441c8436790e603040f281db90e60d9c0ed4669830219a2362c2870d0a19a443b4323864621ca35ec6ab0302000235dc02502711ae6434844509c20f92312c87306fa22d40ef445588aa2bb457045cd894e03a425444fd941205cc07e427990f20d2444588370955096613c8258848709e427e421b8436090a109c213156113fe05b8ab284b3189427f420384b217341018ba68d4b09645d1469984b22e82130cc1704c119de06886988b870d7443b83cf0b8e170c13641ef90de19dc0f7886889230944248469781161a5a344c6bf0d11154e3db86a4853b21cc343829c8933154c24c4621811618822fec0b10bf909de13b887c8acf159c439450f8a1e21ca305c5dd08820c72159c2b310f1073600681cc892b1c9c24a4297817a182a0ccc19901a20a5c1ea46a98bba113c21c831c874b0e941cf4425869a1092337c34907a619bc17946a7818a120a352c4490d411a8e20087068d431adc41f87368923093c3d4879c81871e741e481db0922030c434469f982a098234bc69710f105960b2869d80ba11f234dc38302d51a6606981388d2f10d428e84aa8d2b145c23d4693907a11ca348c32d05f91a3e06280c9027110c621884fc8d1b09fc14088888b6f08d431383b7031a2a422aac55510e116ce2db85b28d17008400f812f10d2186a140cbbd05022efa344c5230d52000213fcbbf177a09fc43a4281850221d2342c723050e21da341c6e3177d1a063768b948a4314841e1c6dd07850ea61d4886e8cff2ba457f412590d227d4092467985261676312859c8be317c443b42458e4a1c9c09d404382de003412280430cf119f643a81d111aa09aa33dc8690ce219ca33cc13907c611f2339c8690f62101425346698f5a1e5a180c30110e5187e57a861f15ed19760f281788cb7024c24140af815e02c409c46599812318460a8c5504c2195e3128c488cab025c16546538cd2207c239464b81360b2a31bc6370869191e25184a1027512ce10084b285970b5446a82d2858b21dc16588a30589174e36185d28c6718cc43c463d8402089c31dc80512261ffa31cc09705a906ce33384490951020604081b28c630e04318463780060502319c4ab121a11d2318c04902ed18be3b781428c5b1b0c0004573871e21d2290c48d0f621e5a265c6db0a410c2e4348405061504d60bd8121826a132c43c40b58e1202d40908142892b12542b9419d833a21c22f7c28501820c9c300418f95462a940c78193028117661988097059d0f9e27083e68a9b1a1c2a645cf868221fa2d0c0450b2705640bb412581fa08b40928a08839321e435681c88603126c18044c7829a))) (q (q (ReplayFast.packedGroup 6 0xd4c1a283810f521adc43a886f107e1f2c4178693008a21a4224883f0f521adc36d86eb0dda049c1eb85170831011624085b70f3a0ccc14388710772066c16b82cb04ba025409c804504b60adc1ac4205972a08cc43787cb105e239c1a0836b10ca313c6218aef05060f4441686990fce0d041a2883f0d6e1a4c434882f0f9621cc3d486dd0db621d443d8287090217d4438819b07720b2c04d809507c21ae437483d710da15ac10285e90a591f9e3f38bf1050e22041a9835510e61a3c42388709103149c240879d066621d45d48bb509b621c416b825d177a2f2427687c310222e745d88c8904a5179e2f381388c730ee431c47e790d216da35cc869089221cc0ad86b90622050c0f782c10fce0df243dc8690f52214424085f490db04ec291851707ad17fe29485fe8d5f128c25086470a461abc316447b8a2211ea435c13b028a0f8212ac0d101a60f820b1c16304a9219e20985fa90cb2b24569486384c2214a2dfc3b90e5916d65da8431179216d442944a98f6a1f14382808d0afa10d2080c4a9020113be51084ef143d16f62de85bf1115218643487b707f606ca3f5c86f0bb6199c3f5485f8cce0a7242ec0fd072120965e487d681230244241461790e6053c30b418b90de176c0c547d98d421f3e04d82e505951cf65ca85048e1f0a1c0ba82d48db32fec604419195460644552450584821f645d48504893b1ea438788fd093912a6570887109521cf436c46bd904a2a8a344caa30b822a92263c6db010e1af2042c083010a1a22021c011001e010a101c4c7040507de0fb8202899f131c267423383ee133a0b1c163046513b63e784ec90871f3c5f547d78f9e2fa2109c2130fad02de05b87d6845f2c6c11747d1955e1f421e0c3c110e11e8e3d1886888331064434470d84761c323b4c1970ed120f616588748fcb0f8443f47cd907a21ca358c6b110ed08ae11588728917122c43440b3833602ca385c7cd10d10d661ac887e8d2f1c2c43e45458abe15122cec59d10f91a4e04c86968ceb19d434947cb8f9621da0acc79f10d100de0ac8036842b210c10a440d881e135a1fbc40d07ed04be5108a1f0fca04ba42dc8690f6e06cc1fd8728900721a41e98435088a1e7a0c5c18b10dd18a631482148fbb2ed45e446638cda198c1a447bb8862302440146938f761a4a3edcaff08991f0e57085de84370b9c21a87db0285023604687dc836b06d410d41b3836621a21f4c3e70f860fa242cc4f117f210c4604869f10a7313c43c8c4307a2166a428c7b5109f0b9c2a9484d876e109a425c83f0999211e43981fb03360772421cac90c5119be33788688b4f10442d347db8d821ad41e545b58f9e16d434f41a7834e09823d5c41b0b4d09b63ed87ab04d921060be889d02f51b1e36387d08fb32f1c3ec483d88fe08aa419c50d026910661f3841907c920be3e588df0aa51cf61db80050e7a063a3fdc3b70ff62a92139ca21143e09cc09740938662024a358c6b10ede1c3a01bc0c9006d1cae43f82950e5505360a680a28ff729fc41747e5800a13ba2a4c54902fe04841eb41c595ea2bdc0e287e48a4f27cc4348a7f1412186c0b945038a4e105a254cae115fe1b64254861e87eb085428181c795ea2bdc30f81c7038a0fd20c3c1870ff51fe6193823b0ff1078e0f181e09063066c1ac44a98baa0eda056c0ad0951076643983e303b10ba617482ef111113f627e81250bfa27ca417c3b702e612dc551482d963208ba1dfcc89077d20ae55687d081270a6c0494825853e2a92396c29b0e59208e5e287d88cbb012432e4273829a13ba01ec20f086900e601c803d059508de13982368127024c167481b81ea1cda27dcbc909e21f3c2188be90a022fe427d4819876e2b5240bc3b7085116be17a83f280ab300460185af00a91dd65cf8bb080ab1dd402a4815978a1f645f2427d977a09f45df4813886a200232ccaa3154a063c0a585c089f7196427d42298cae322411443f385b20b5411183f290232c5410d4057812e015a401c69f0a02195c114cc5518c20a4c114433d89d20cf22cdc5010cae166c27d47ff88021c0a3fec51f08ed1fee0f581788ff30a5418680c105f91b3e20686ce8c171174305422b8d0e08ac48f83cc8fef09ec5ca46058d5618b208ec60502620472211c86f107e108a237caf508de2bda2f0c6bf0bc11fd643987290e011fc635b84148d8b0a54362412790f220fc35a812709991f2654887c88fdb103c2d340ad815a0bca3f5c449031720fc0c547e98f5a12a23e4c62b0f911f2e22487ca8fcf009427f47e588de0502093c12708e9036e06e80da85d730041758c028f930edc306817280131f2400440db81b605da3f1c14b0a191f8643c86b50f0d1f7e35783d88b93103c0a145c18b8217240a147dd87ce188420787c392021372087c7c50f41040657a8afe81f703ec205810f0201077e0ef8872807700ec3e141df83c607c40ef45e78bce12a23edcc0105d2300a245c48b07f612a23cac11b10011b4620481348be317240bc442f8d5e17c21a5c42f069516de3d6871909d712043e2879c877f1b441df84ea82e71e540b985b684a71b441df8252847305cc3ca823889f70efc27d41b582e61e540da44ed8da213b21abc6d106ad05860b98160867305cc3ca83388c5705cc315462982e61e54314462782e61e54313423582e6) (ReplayFast.packedGroup 6 0x222a0f4cbf10a1207a412e420d90f221a4410820d0ce6146c1f343ed8bd617a40ac43cd8822125c1f64231879a247c11842f38cce129c1798401088610d2163c2e3058d0e561c0865c837b21bc1d48395081618d40de489b80f6130244cc15306e1005e00b8011054a0ee416743dd8112022c1ee489790e611fc38048959056117c363489382b6158443945e5810601dc03e85e48c5b1ab4316489190d21ec42fa488f91062042303c2df0446181a401c4671005223603880690c0d221e1ad8142844321cc2a182208bb30ee42ec488590d211243d682f2910704941a68a9910561f0a431c29310c5220620288210aed21ee2ee846a85d3026c04b83ee81f71dac174877301f509b61368c0086eb0dd41b841318a2e04c2432c4e7094d206e1278706888b21a4222881b05e518a65708628878b21a43db83c490c705741a5816290c3114c235453b90ee1c8429d450b850a142a22dc2f505890eee437887f06820ed61dd887885170f0c145432b8f520f0c258410f8e32043a135c32b076a116a035c26b00d6099a428c20104cd20f6058847c901321e435a8758900f0d5c278430d864e0a5418648038d9a04e23fdc7190e8d1eee38c87c50e5913d612787a907910eee41f83ba8847112421143bb90f2208427a421f8776087a371c4d707b600f227ccb9d0dc62edc3eb84db17f213b427c87ba8fcf1c64042479580720502186c55b061a0bf23a3c7c5093611823a1cc6905251cfe10681428943128c25085e68a3721e428d880d08f115d61e1857483a301a403781d0807b201c404803c87670ecc10f470982a61c22397c83f10d91cb63d486ed87861e72375cad30cfe2042367c42508be20aa35cc32705f91ac657f822e8d5f21a420084e3094d1226434848910c11aae1d4839e85df21a43db82ee8d23199c4fa4217842e21f232dc92b0e5d17fe5e484ec8b8f139c19d45a1824216821bcc1ef03ca0de424542ef89160602136cc0305de09b20a5c0a302961b5208ac115027516a6158860883ff0b9c2e381fe8b4f28243fd43bf8d56141a1bcc44910d10dbe003834110f1041e083886e84c30a5413043658d320efa194c3fb0a450ae657081b4835f199c0d7428384021d1416c4261865218e20f5c0ed016a0eaa046c08b0119001e43e8007071e21d208ecc0504c102fe439867706c9011640e880708e9001e43a887d008a001c46c811d051a0c9c30080bf01760f8208ec87d11b20e2c1c2886f0bfe01144388007050609a441f87a90d6e085c24e853b0a620f0c08e87a9050609a429d83c3107e085c15c86af0a8604ec36782ed068a1ed208ec3b9052a0c9c1a2835306aa0d041b7836b0d26156c17e830f09361a1c3588145008217ec08e813b0bce104c2e985a903d60ba21b3c4b50bcd0aae34385a6850721cc0ad8366800f21d4437883f10e201143d486b710fa0e141c5828306a60d541b7836b0d7209a432d83b9050e1a44143835306aa1ae41a083450f520f0c1e484b10f821f1c42a837905620aac17082dd06b2162444481a1000e07ac1f08349008216d21bcc3b90596181c04a820106f20f822dac4ff0d950de60a285e6850721f402288710bfe21bc56488d907160e1463487a9042e15ec04082830a7620fc3d48217068a0d4c1aa836f0f6a0bb41bc86b885070dbc1b586eb0f520d4c1aa86b90a7609a41e183c9066620fc29883450d6e0d0434986d517e229fc0db80b715ae2a4454c87cb13ea04941c887d115a62bbc141849d17be002c22a8c111412126c34387fb17521f0c117820309be0d5c35881450082179c08e8143081e16a46448c4303d607b40f282e91616300440884f10d4a16d2375c6cd0dd606841f046eb86aa0d4c36680af04091ac61aa834507720f8415280950e5a0b2c10086b10996179c0a185430d9d16a60bb81790242170429987f30b511ae6439819b03b11a4622084b50f9e1cda32dc7a90c161f141e183c886f309a41e182b90d5e0de2302c6a5176905360a686d48bff21f41c488748983068426041078892199c083458983da05aa102c35507c20666152865a810b1d942c440458f521adc43e821710d20114246808510de20fc3e58553105e218423281b3051a03d420088710fd606641c48874833310d40cc855310a2081425a852283330ee40cc811b0bce12d404d883c8333050c29481988bcf148c265813a83330d141a086930331158e063869086f3150c367813a84bb090c431410d86f60e041bc847507ae043405a40fb800e222a042c869008a12343d4887d04ba0f2443787cb0aa620bc224866710c211940d9840110e221d407a883f042e09a404282b90e7e158a042c28707720b2c04d8687098612d407d813b010a050a2b1c4b502751066434866310050ae63e9860484bb21a4022848d0f5221f410b86dd0db621d41c4886f0f96154c4178269036604ec20084b50136081414382cb0ac5081617387430e8e17fa0ccc7950285049e3eb8858808b21f40228127071221d2093c12711b221d2093c86910de1f2c146882f10fa21cc0ad87a9042e12042fa834506a60d54428887510e619dc4348449064e0bf415c887105ae076c0cc826303de179a022c87d008a236443a404598222c3453f81b7016e002c5488a9913e604941c887d115b2115443e886918d21ea410b820510fa21a4439834106aa)) (q (ReplayFast.packedGroup 6 0x10440dc84ab024200b443b871b026221ba1e0cc8918862e5434c8bb5179213b4278843110a61a7c6048bf90fae2f8427f886e8373045c08d887f077221a443c83a9073e0d640dc8877109621ba061c87f10e20d541a9868f07c621a424f86870c42056443c84350cee0d1401281d503a6073c0e580c286d708dc20b8876818721a443c830b104208dc43b843f082e1454061433790fe21e427f851d10ee1b2c14386aa822b2a8c55285c50b96222a061c7b10786151408a80c2857b21e429d8834850b1a1c3d5833684a70c9416e82d683870a1432e4067883e148a031c4490975009643e8025017a02e41f0887e804b21d40318b95041a21a443f887d06a60d5433b8347068a1444343849f0c42056443c81cf03a600d421a806303aa072c10b836b100221c429b852f0a52106c15e814308220f84359802500ce199c437406780ce21a43d8818101861cb434083c480cf21dc1ac83a90c6616d2031c49f039e074c0ac803317e20d14288887910fa21a443f834706a60d5433b86870c4231a401a8435175221d430d89f31412018c10b838f10022a443e485290836050c2c28aa501fa0d3405b800b13e621a430d8161112a2b6422a8623099e1c4426f8ae10bbe08bc34c8bb5179213b46088c4f10f20f446218c8904a62ec45ce889d14fe019c4388879104208da033c877101220fc43740638a22073c0e981d502b200cc43e887f006a21d40e58063047a0dc41c04063893e21a443c806310de09a40be406390fa0d1c1a28687093e21a43108879086a18ec1e088750061013642a8472806321e421a887d06a60d541a2849f10de13fc43b8287073e21c41d486cb113204841b8802d00ce018c0268031038508362b9887c806b21a424f84e1006a21ba074c8690cce21e428f830b1042083421e86ad01d204ea27fc8690f5a21e43338539089217d441f84350e161b2c44c84fe8a4b149443e41e997f207a20dfc063009a06fa23cc3e7006903a643487b110f20c2c29f866b08c6145407484790d5e1cfa2b9c23d0e2914961c7823d0b11144643e80c9018a0f8443f44d3847a1a5a11bc87906b221bc1d487fc84330bd410c8236883721c41ed84d3086a106c1e0863a89d70d1c43f420990ee21bc43485110411103621a803d0819081e04d83cc83631b740d8417d8cce1ec42a8851f080a0c2c44085cd087a16cc359857482471b0439d8123040d018e030806302f900d6333803488f714a415544798a4a11ea210c13b078610821fdc5a50b3e1c12019c03310dd0fa63a5863a806700cc43e428b88ea243c23c408d8f3224bc3cb4033806621fc2ee85db0c9a127c1aa83530cee0f8c43487c5011904a628f8576811b1ec441c4033806621a405e80b910fa0f8443f4033893e199c44d86350066193c04687250cbd02363278746806721f443f835506a61a3c31a83e3068e226c275834502b221e40ea849f011a1ec4019408d8d2a023414587c50c8615f442b885510fa199c43c8779048a1e1409482170ae60aaa094c3710d2e0dec06783fb086a226425387030e0a20dc09484e6851721e414587b10bc90a2e09d86c30995023643c86950c6a1f141458761048900ce31a803302b209a443c4033922621f429b835506a60f8c333849f0d1e15b41a3834502b221e401986c30d8204ec34387b507d100ce019808d086900ce1a3834502b221e40e78805078200cc1f08145048a179a046c68701190fa620883e8913b2b2415c489b81a6034443f83e110f922661bd856a832721e441f87e10326105a3f1c45d0b0d13ae43e81590fc613aa226c61f089913ae12788790f6213ac134854504891f8e124887480cf019c01581388d9f1d24097415990fa0d0443f403588860562016c02d02ee0bd40128139006a00c41654635887a12520dac173159210a409286cf0f8621bc22681b508de187c002818e8a932a945518af515ee11bc31a829e858f100420481430fc6152203fc87700fe0b1a427c23d10e913e643b8be106ba13e241cc3c30f311c1e30f887100061d240a0407780ee0f0c29e426b83fa0e2c13540d7833621c206ac0d701aa0b0a336c19b10e1156616f82d2891f11d41bd8898884309143de42a7854e213a1c6c9230e0d0e1e1c3838d111103c62478421010203c229ec5590a79037e4fa80df13e516861f085a1095514463f5818088e71edc41c881f0cda11ca104c87710d212343d6866708921444232405f8412017c0c1488f8b0e04ea235c439089e11aa441c19f0342119a436c09d013213ba430c4810f8a0cea42fc13b0822153a428c1ef0cce0df2109c213154602dc0db8a7f118e2a920dec39903790c3611d830c906b21b443c41b58c4e06d23cfc79f10d1189e31388828fa7189c44743798f520de23dec7d30c591c761aa887c89eb092427a470990be21ca2c4c70910f90c6e18d8588808b011443c45b98b7221e2118c23110e50a46148889a8b5b0ccc428424b849616b2366c24d0d99182e38e860a898f020c26346cf8d9e1b1a324c8730336077a31fc01d0032063a00fc023003e063a26ac3db09aa18fc32484ae8a37025428d84828da3000c43c8869061614e43d88667086a0c440c486d10d95197617a82d6893b127443b45e990fa092443a451b855e0b5221bc43710c1144605687bc892f144436541e9988607a212ec8351072) (q (ReplayFast.packedGroup 6 0x104034849b14fe0514006805107360e641ce803f068a0674585887d10220d040af887904d221c45648ad3035a02d443c82690936149c002806d066601fc0c080b106de12441b840b5820a03941c0837b00b609cc0b989f50cce225c3d88101107e060405886b7089213342dc84af0efe02d2080c877058a0b8c383810081b3036416140f98b4e0edc4fa857d0d1102d607c80b481cb0dc453f800710ee0b1418d82e305c20b740c783b707220394548410585f621d2072c187070d001e0c08006816321e441f8687141229fc1bd86b705161a4c11c84ef01ca0dcc0b98691095d01fe011801d08b621da02dc8790d66202c145404f80de016c0648873016221f41a0887910d20414084849f002200fc063814507360e740ce87b110de09a444b804f09a21f143bd82cf0b0e0bda027c04f048a18d4376404f80de016c05889f3024a1b1c084810507360e74036806f0022013a02dc06900de016c0a8887d02be11f42fd88690f6210240c4849b00de05441a2887d02be00ec02d85fb10d21ec423e840913e6049436381830d0e0d041698a7f06d201fc10b882710520dc41bd817115460edc1c88a910b1e068c271842d0e2e19f20d1c86910f221bc2b58667106e20ec432418990d2126c26484a70cce21ba0c1c869098a129c333886e80ff21f41a0887913e6049436388690f620d1c24d868706d201fc2fa886e80ff0e6c1ce834510de06cc43b8871020201fc0e2405b80b621d20a8c06f001a00fc43a846710f904064388ae103362b2458586ea81270404408407f886a00140a185290f6a200416f84b280df0be41a9887c80cb0804049887480a300fc032805110fa0d0443c818310fa0144127815f00de13f443a406f80a21b1c169806900de2c2c408807f008201bc363887d02be0d041278345033a21bc5648ad3031229fc43a805d15220e440a841898bf620f424f8687141221e443e824f043a29fc43a815107222a441c7837103a20dec145880b101a09cc0b989f50e021c241f3877f0b2e135a0c1c139034621bc0a3887304d20f0a0a8c3b70a922bfc5748ae080ff0874037887d06820d140ce886f10d2199c43c826900fe0f0c37481ae80ff21a43d8848d10f21c04145885510ae01c61e982f280df066c438406990e619b2028c051033621c2028c0650312282407e86c705f20b4c53f807f043a0e6c1ce887316162044038805100d201bc43a82fb00ba09c41c7887c80a3282407e86c710e22b24569815115c206ac5748aff15ea11bc3a481a90a1a0504028818310fa0e3c43a407195220e441db85a715462a9431f801f13ea09bc23f8687004201c414f888d0af909be32c818f10ea21cc0a2834510fa0d0443c826f033a1b0443782690c6a1cd2137c87107360e742d783f310de21dc17882690302212a0c4c065007e21c40d0818910e20194289807f00d201bc43a82fb00b609ba0c4c04f0d8e04944f9887d100621d2027c87103362c2c4088ac910de144c5708ad315d206ac0808aff15ea11bc3a481a90282013c53f82d907222a440a88189030621f41c78874866f0bec43a42d9824a27cc43a86cd10f901c6034807105b10bee126887c85f3144c43842f78402179a03fc07f01fa28241988874850b2a6441541ab90e22b840d5834280ff1b1c16982fb007e01944378337050a0e7403f887d068221e413488770272051419981810f520f242ad82f905ee1ae443a42fb8a4e0cc443a423994122034405843509de188411c426586da05da11cc9f502e506be21e823e80ff08e40d7803f00ca21bc3638ac915a60cdc09c82d3050a0e6c1cc839d068a0d7c43e837b068e055c43a846700fd08e643c834110f9036e416866d161501fe43e8269008205141998a7f06e2099414b85fb107a2c2c17d8a09102221c40d6807f042e00141d588750f6a09141c784ef07921ec411c407f80fe0e44548838f10e901fe1db85a70cb2063c4fa80df01b601fc0908547056506b60d68ae106872bd433f426584ca21d20d7c03f00ca21bc363833702720b4c142821d068a067443e84bd10f2055c14583af10162034437833314fe242442b8855035e093443a41af868602bc504868709de05cc206853513ea0dcc0d743af897a21e401f8a7f075e200c43a43af90162034504849b09de05cc438869108d10eae034855886870ccc2fd841310ea17f41a186e285170a2c43c4337834221c2169c7c3102221c40cd8b0a850b21cc336405780ae21c210cc345068e18ea078c87707561ee407841bf8046007410c41b985b20b4c199854110e1039607280f3067504c63f48868823307c40fe8888822f11b443c40c390e61a1c1d7403595da2c0a014c02904cd00b62f184dc804b21f443f835506a60f8c01a887f06aa0d4c34783e310d2127c343862102b221e41a281d503a6072c21a88710772030c0128143066e21ba012c87f06aa0d4c3478a0901fa0d3405b800b07c621a430d89f302c2225456c84550c462b8406185270bbe08bc101803310e20d1c24f86870c42056443c843518d219dc6088345004a2fc40ea81d30396046c35f81170232300c5df8ba909be0f041c0802d0a8606e40a385a0805b21fc1aa83530d1e0f8c43480c3004a21d408b86bf023600cc43883b9093e1a1c310815910f210d41a281d503a6073c0e583810a4a08340df8217050a) (ReplayFast.packedGroup 6 0x194a03bc07d00ed095612a887c850b21fc1dc81a105360e7a085c1f30136042c26e4183830621a2058c317016106fe11181be84fb18d42104273848a1d1a138c175059509be2a885b30251099e36d87250f7900c622a803081f3079407c41f7905a07da018c03103ed099607e834c84bb026c274886084731ec4246808c81cb0e040724237881e0b22112c6e70de60f22105c83f0fe107d63e283c883db126c06141eb868e21fa0eac471121211420e9c5bb0d9d074620886870b01073e2c181ea83971a1443f41c590fe0a541cf41af801e004c1f0887e81b3082c06c41ad863e07b434d41ab8aba1b7a088c1110ade050a0d4c4fd0d8d009e0af802704c9068e35983cb0ede0b9443b41978d5a04ea0c9c80d092d062601286b8830f21a4221830a830717cc1f24171833a1c244374159849221d20a8c8790a2e14ca095c74d07d1049e600876b180502460cb809082132ea443a807f09be1fdc34c40098d0e215c4248008820b0e141ba400990520022080c87706de08741ec40ff8dba151206fc875044a037a07cc15b03b503960ab837081bf091c13340d59522117c14240318c4620b2015c1f503c500a63e48428804b21fc06a887f10fa0d4c1aa80290f5a00ac41383e3004a1f043e3834502b221e40ea81cb093e013407280df10f21adc319803108c5037e27f886e81ab21a405e80b907c221f2018c4e504b900a606f8a910426002c43f887d06a60d541f189f3024a0d343478a090c36058444a8ad908aa1f2456a87a70cee2ea46088c69191200a40198bf102b22f843e1822f040603540ac803310fe21f41a9835507c600ac10b887903aa074c0e581cf093e09ec437826910e205f401840d581f2137c5ca83570d321f7406a40f990fa00ac10b823d0d2d03a65f08ba901f100ae06f8a910426002c43f887d06a60d541f189f3024a0d343478a090c36058444a8ad908aa1f2456a87a7004a19dc5d48687182231a46448345005200cc5f88159093e00ac327864110aa1ddc3bd80ff004a21fc43e835306aa00ac3bb88550c82037c1f1868f14120d140ac849f01d221bc3e087c70c3627cc548887908922214056866f0326040457081b481d321fc43e835306aa0094015877f0c9a037c54883e313e604941a6868f1412186c0b088950f920d14199803302b2127c43b87c30a8a21bc43880e914fe042431f801f01ad03fe08287c10f8e21e4296886f08922214056866f0986064c16480ff0256050c27386b50eda212a082cbe10f8608bc10180f98d4a01fc5da83570c2a0352015c7b110de127c0e98159068a037c43f887d06a60d541f1868f141200943e387c1006621e44f9861b0f9204941a68161112a1f0c07c802b020a21dc5488333024e199c2b68879112210d2093c1270c7e007c06b8870824f042453f851f06d621c2084cac90571041643c87ad10de199c33a8449110a19bc0c9402b81be2a44109800b10fe21f41a9835507c627cc092834d0d1e282430d8161112a2b6422a87c915aa1e9c019815910f200a433b87c3045e080c5d48c1118d232241a28bf10d4a01fc5da861509da0354015883f10dd03e606f8a910426002c43f887d06a60d541f189f3024a0d343478a090c36058444a8ad908aa1f2456a87a7093e00cc0ac8879005219dc3e1822f04062ea46088c6919120d141e88c4f18862fc40ea81cb01f221f406f8a9110fe0d4c1aa83e313e604941a6868f1412186c0b088950f92127c019815910f21f0c0128345066607540e58109104229fc08284ff10dd041643b81050c7e007c06b887081f32e54410869900fe049c5ca8699176a29fc4f980f909fe21ba093c4f909fe21ba07ccc8917c20d5c06a8bc9177a2efc388827d07ba196443780f90899042606f8a910426002c43f887d06a60d541f189f3024a0d343478a090c36058444a8ad908aa1f2456a87a70f8608bc10186a500fe09ec43f887d06a60d5433b868f1752037c548821307c627cc092834d1412186c0b0889515b21f2456a87a7093e00cc0ac887900521f0c11786a5176a2f246088c6919120d145f881d5039613b441080d509fe21ba06acc4301a9041630d889c82031a1c53f85650ad2154416484c3067d03e6564833881cb21a420c86630d5d037e43f80df006621c40ac81d503a6072c0e7887d071e0d4c1aa83e310de00c643f83b9093e14e4448803081bf21fc438834502b221e40e9849f10fa0d4c1aa83bb10420f8c43b8869046e19ac406880b07ce19ca06bc3b901ad03661c983b281af0a1c2d740d590ee2f841ae81268057056443c86b708ea1f84012849f07c621a401587c10f8e198a015c86910f21edc35b852d0d5e160c0a14029804a0ccc019822706c20d8c37a887f00560d44014402b869e21fa014c333027200ac01440b5802e144a058c1e7070605aa03fc4db17522ed2037c2870d0a1f2a00bc331012e089400b4069824a0e42028c69909be2ed41ab84fa809f21dc0c087ca807f01bc0288399073a0d1453f819d009e282407e86c705a601a4293868709360104437803f01ae1f1443e83470682057c43c833700fe282407e8a7f042e21d41c78a910722169c1db89f5154a12a42bc870880ff0dc41bd805b10ea02c407c839115221a7406a8a1f02e627d406f80d8807f00fc0cd8870807f21bc037804f141203f436382d30a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc1248062858f30441a283550d260b1c29886090e461c7c165809507c2119c0a2873905790b1e1e78c430daa31a42928b9500a1094638c838f0f8a0b1427a838280c70d14031848f012a10d430482ca81bf21d41dc838f0f52104c143835904d2104415882b7030204ec1e185e701be0f24055c3330ba5029e05580a704a2149437f42518a4a206c39c4151881e21c412883b910ee0a1c1ca878d031a054460880ef13ea21a443a834506a60d542128a0906b621d4434815307d62c2c3c68bf107a227d417d8c89159231a42928b95058d0d6e092882b14fe05844108393084613ba163c337016e11541198ae11752310c43b835d17c2313c3118ad300a220b4574842884a3103c0778345087e05ee24d826908220fec122813b0e5211ac21a41298cca208409440bb849202ec35c40df90ea092419386b9035e037c2ad415190d221dc146887504920e3c1848413064e1ae406f871d0ab503be275887c81bb20fc35b85830f521c641ad80850a5500d601a834710f9029601a834710f900d6246803510e101ae0c0839a80c70f841288518809b21e43ea8150806b21d401a87b70892199c209887d0776054c1c7817b009a0c9c124859d0e7201ac43c834500b61adc41f86930f7e0b1c06e80ef0d720a5443f404d809a02942a2404d806a0f142c687b700c6168c20f8879009a20fc35b86670bb6177439483c30302148c2f086690aa61a4c022814310ae0fe220fc87f10ea21f40a9817b07d6168c333859708a10fe6256845887d707e40f28025033607821e2c2c510fd05ee01a87b708ca122443a887d071e018c22486670a5a130c25f84b510fe0b1443c86b7107e10d4291848f02a20bbc27a4035806a21fa03cc3090ab6092435c4067909a0cfa01ac0790bba21dc0ce887110fa1e3414383b9073e21d4292835506a60d140a983a9071e176c1e18035064e092439c842300ce14e42ad8600806b01e42ee8877033a21c443e878d050e0ee41cf88750a4a1ec443c85db0786107c564844b02a605ec53f81b7016e11545ca8c6906aa0d141e883a918860e3c6448ae117520d745f08c4f1822104439483c50d5a2fc434980350e72119c04a83f90596188c56982af099e2ba42418083105a10a4028403590ea1ec403c8877033a21c43c688790bb617741e1841f1592112c0db80b708aa2e541aa8353068a3224570805b00ce187c29c8035084a133c50480fd15a62ba435880e90df22c2c04183ea885303a438886fa80f3123443888750b46199c03c80250b2e114203cc87510fa168c33380790b2e114220fc429124610b20bdc667083d01e643b82870f620e3c0a9834110f20ee4333819b068a0e541f586af0ada113421a837b1042248c39c84ab0d260d54233812102860f540028079005e1434204817a83872a640e1444d80b61e8c221856a878302741e0443f8db61c94316442d81561a8a033c8790f6210a40a186b300ce016a214c0ab0ffd00ce0cd803307d5109e42a88570f62123403844258522200a211c08b013215aa20fc58d0b2e0fa21e9cae107a501461ba81f7105a01421fcc0fd024a282414889f287eb20641fc42a7902e0fd2083c7eb020e0a9a0d9c6fd0365106e43c86b70e5d0b9e17383450d250fe65708ae907f208ba1afc60506bd0ede5ce83b687a720641e944199032213220bc69305cd0ede1a683b687f32b2440b43f3868221f2054c1cb0f3a0a5443f40638152029c031432f865e16ba142c87f050a0f821f4c51f11010e0e1a2848e81072c340128b0a80fb01f4041838287cb0d8c1ccca91141221a44f9861b0c560e621eec341068e204c43c43d98bd617b4283435f904a184c1af43d395d20cfa1e5c7490145018e3338062878b04ec12286c309950f0623c8868805f21a4040802f10a20c42182c3050a1507a65f08bf1048214141af81e8877b0c7c40b868b0d790e6640c8aa51546282425b83988147028c43a42d1875e0d3a06ac12501aa29fa113c227077a0cc4168436395220d8a1dbc35f075f2ea45d843ab868221fa1cdc3c30bc204ea1bec1ef0cca0df20ebc1f30d0e075a16ac3b9052a0b520b7c16f00a50e6640c860d062d0496092882b0fa21b4c034433f95920cfc5708816872b0ea41cf439390f21acc3ac43919412186c31541c39056063200ec327003a088c0e143878f821e943d04385902e063202cc39500b218c211cc3c3047107fe3b185bd03fd0aae2af82aa8707121433583f886eb0ce4311437390e6157c115436b890e1b221b4c269009d03f607e882b0fa21b4c42e40bb81760f821b1c26515321f4406a8a7f10b90d8643b86b7107e196c3e54031889600c20fbc3370672115431181f682c309940b0435f97961f5a1a8cbcb10850d3e5e584ec80ff1a9403f434d8d4a2eda1a1c69900fd08be580822e867f2c04408421384262b62005c213001502de05b8ad6867302dc56c4337816e002a0b9c173084d0c7e0b98428862f05cc56a4125824a109217dc125069903f607e842482fb05f443442f385e621a217bc6271139038607084d481cb039443e41ab8bb606aa048c00d01210bc63d9887285c3124c42f42b98c4e0ae216fc42310dd082e105887683db07b443942d9849217ba169c24910f9064e3ea8192820b041443e4171833605c2162c34110f90b0e269887c80cb1b0c032429f9076) (ReplayFast.packedGroup 6 0x1adc41f8249071e054c39c83d70a2e182c29283c301b900ce1a0887e805b21fc1a9800506aa21dc146807910e9001643e800304d2099c43f864710e200cc002837304e50016001826704d2191c43f805f10ae001416283470f8a1a1c01683ef0dc611741e1854f068a04ac0fa802f844a1bdc145402d800621d4438826704d2191c43f86cd06a60d541f08425028e1eec43b400590fe00d403140038072000c43e887f10e207e40b3819b06a60d541f181e103c9000e43e8005005e00e4016887d10fe0d0443c8005068a00e402e887103360ee4143839500ee0d64434848d000621d2017c3bb10ed00b60128874800721f41a08879007221c40cd83b9050e0e5428f866703f2059c02e835306aa0d1411e8821011e047c23b880d101e0f9c0df800310e207e402b813d0d0e00b2001c1410006014c21a8139088602540de400590fe21c401c887d093621a433383b903360d0443c8355068a1ec403788910a720e54042843511321b2c28e8143000a21d4434887d0072059c1c78025011e0dc42868467026a0f54204802e80ef21a42468077104210140c3867b0ad6155c0668128810b21dc0a8888480c3139c0c14039893621fc01c8085076a21dc14388710772199403081ec810b12f443e406190f2208428f8665033a176c2ee839f07860ea408b86ad0e5214fc29e83fd0b1a15da01cc87d10fe0d1c01c88750a4900e601c887480bf215414f403990fa036c43f803910ee067c1438c8910e20ee4047805f141202146088b0b14fe06dc07e8375105a2b845ca88791886313c030408590fe036c042887c814b0dfc18d405f87720a1c32a8017030a017a042c28704960c2405d405f871e054c02f842480c30f4443b835d17e22f845858a7f036e0cdc56480b708aa08cc1a1835709e210c428080fd15a62ba45d4873118d2218c6308c550cae1a7c6048bf9076e20941e586f880bf04fc02f403990ea00e4292405d814a0212028c3450d2500e643a887f10e20ee43d4819f10f21adc41f887d02a60e3c01c824f0db61b7439c841b057a110439084b5050e1f6201cc87d071e21fc43887a9033e21e435b883f02a6036c0d4835500ba067c43c86b7107e21f4438887f07720d1434980db0f5206a4608835518d22e541e88c43189e29fc0db815319122c2c5f8824d11060db423382a5050a02541658555056200e45ef86090daa018417582230bb22824028406190f21434420812100c218dc299405d83421ce408b851703821ea424d814500ba06043ce86a90bce080421941c1854a21fc1dc83e1050a02542d482ca80a32ea407e805083530a54193887d071e21e435b883f02a6092c12480bb03420f841848609012a0b520d0c8790d6e20fc39c82c70b72221a0cfc87d068221fa0cbc879107e1f8421a850282f71ad420a40db81b621d203ec2df00fa1ca20a8c86910ee11243d8887902f6082c07a843481b721a443e80db091a12f443c826902fa149206dc869191221fc43e838f091a27cc17d83370cce2c2c53f818d02a6049419c8455032e149405282c5172a21e4213823304d205ec143887115c20dd41dc882d011e2b241a186870c3603fc4488539029a036c434887f032e199c246887d071e054c1628879084e14e44488871077205ec14383310c72089c04b85d9030a08041a2805f0a6e04f440081510b3205c414e83a50d9622642f586d081b7282411680db07a62e741a682d1033e21a4246866708920bbc41782cb0372026c1008366833f2f8441283ad06ba2fc42788c6903d20bd41448c110c3e0924163419790d221fc246870110e20ee42ee85db033a199c1e186c5073e0ea40cb8869091a1c040ce887d10fe21c41dc85db0bba0f0c362839f07521ec40a986670682023c43c819f060203fc44885390a86148c21a86ad0d96226434985eb07ce08fc00284091065067e43c85dd10d20fb4179818306521b2a0cbc8770892216c17783be80ef21a4246830b0f6201dc21e81970ae905ee43c886910ee1f2c224804d05dd0266434847f01320f02093cbf1024d05a6193823b0de1049e28480a317f103a65f884f709e22fe41ae8bdf076d036e11a838481470ebc1a8409f87e2049c2de85c2811f023c17182ca8043008c01080a2813b022404586d48037027404f86d48033006400d80a2810b21fc031c87d00c621c40d0808502d20f82042c87d10e2018c43a8883071e067c0d0819d10d20ddc39c8345073a0d4c1f0808510ee01e42078c1100c621c40ce819b01b619940f640db80c621c40cd8b0b13ea0bec19b8ac9016e115443a8525172a08cc0d0887d10d2220c0ce838f06ee1ce41d3834507c2021464481a90c46036c074843f02f502160a2838f082620fc12586b7010a15ac08b849b0a2e06040e085e70b5a1cb217acc4317e20d7442c42c78e720ddc1a2805a81d32fc4634803f058a03a2120cb950e7a09041a8429f8f5e0a7a128c453087221ea0a8c28705ea0b2a077c69f1912166a06fc2bb000d029e03a80430fc9018e43e815100c621d4042c38f02a61adc3d480a680c721c40a880ef189e21a420988751752018c43a81510f521adc41f8719010a10d4128406380c60a1c1dc887501be0d6425a82b10c95018e1e28c8917be0ee45f888690776054c1f58b0b13ea29fc092838f0f521adc41f83d105f60b1c1dc838f052a)) (q (ReplayFast.packedGroup 6 0x1204448861b14122c345ca89f305f621dc5ef83b50d6e20fc53f8125045a00cc19c87a7027e133c416834306ae01441a28693079e03bc43a809d161a06341e9409d95221f4c00f814b104a2ea4398405190f221dc41f86b717be0f445f88c43172a0edc0778051079d023643c886f10d221cc43e815b00021e2c14a87cb10e217a40ea83b9035e0d4c0a9867703ba07f443a8087820a079c35c40638512152410a405780ce117c2a48a7f00ad014e621811d10f100060008874809b2fc41ae81a680030004437804d091221a40298063010e21c41dc872a810f000443c86b710de20fc029804d091221a433387b7089208fc246834504d2100438086930bba021c43484890e3e1fd2043c44500d6050a031c48d0e021fd42ee808680a71c4c000886f009a018c000887910de0134244886900a621c2031c869091211243db8667091a02b411f88790d6e20fc134866903020d1437484450ad5014e1dc8295038a0b4c0c482b706d10136026886900021edc43784490e321204448871310f220fc35b82e70d410136439871310f2000443487b710fa21c40ad848110de013436b83d1189e30444f982fb161a15c453f812503ee2e541ba882d06861adc41f81df188631a4570834506aa0d4c3498781141208b430d889117521cc40298b0d13e60bec1ba882d0e6207dc1a1818d0c2e0f4c0f781270a5a1b5407440539522014c1ac83a1074606d409380e904fe0a04346811907160eca029cba9172a2f7c1ab81b501390136434887310fa056c240871310f20ee43db85e9038a0a540d78353112219dc0ed88510d720de429682b7086a0134027400190fa034443b887d10e207ac627886900021ec46088be110de2e544f982fb07a2018c586848100a62fc4143878d07722b24621808f06aa0d4c05b81930f0208cc0db87a7175220b41a1873106ae034c63481610d0602340a640d390ee014c14388710772023c434887d00c60d541a98781000212043d887990c0e063c5f08b0d172a27cc17d8ac9032608cc05b81b70f4e20b41a183570f1a310c0f5835d17e20f446278c1101a621dc43e887103d60004031887302b62f845868b9513e60bec0298ac9032608cc05b835506a61e040db87a7105a0d0c1ab8ba90e620a1c1dc81530f1a310c0ea8bf103be0f446278c1101b21a34634816081a72a440b98067076e31a407740d18f1a21e2046c4e10305014e4348871000221f4031848110ee07ac3d8808d0dba1c4c14383b9068a0e541aa83530f021f1423082450ea21d3c029833b02460f9a031c87710fa21c443487b110de199c2468269050e1e341dc8395068a018c36e86db07861ca421e81bd015a1b943d186e90f0d018e4f9886f10d20004246887710fa21c40f5826902fa29fc09280d315922b4c6088bf1050e1e3462183b900062a4403482fb0672188c5ca813f099e2b845748be1189e0f44634835d01a200941ac86670f621e6406783330a361f9403180d7038e007c358881703310346585882d15c20d0c574835701a203ba069c26910d2123433387b10472177421e872710f610dc05684610eaa1d4c21a821881a30edc03385490df1033e0678868812304140e040398492098400b81af06b20aa4285400190e221f41248877051a0754000887304d6056c0ef810500720bfc19082fd01a2034c1f0403991120f7c0b5400190ee21f4146887103aa0924000826b02b6009408283b90312054c0f3400190de21a4048809910fa21dc24686670b9e21e4438828d04921f3444b83730bba1ca429186ad000221e421040018f620c9c1dc81bf0bea0e541bd84350d261b2c01c81430bd61afc18881290dd21bbc2c8800103461df417482d483cf0bfc0e041e384ce091421087290fc507561d083b1073d070608c81e3111105ae18381e702d506fe43487b1077217d41ca856a819f1004067841d071906f6434843d0669021e043871f0a4106961ae86d882bb0d74279411d8b6204740d2409d81d202745ef887717e203a41db815c836f21a430d8a0913e62b4c01683e4835716dc370821a8353085c3da41a5848600820cfc8730d1e0c8a0ccc7db06c9017604d805c80332fd400c881482c321dc5f0835d02c1064e05b813e830f0fdc0a1418588ae0cea0b9c9f3072221a2093c5ff05a209ec3084021989e049a00dc0210036196204fc09f154905be40b860d063d035617d80d482cb084c311414f800a21cc0a7887d02de01040b2887482df0d4c1aa887307c606920b2c0bd049a05920aec01900aa03ba02bc0570df1054e1d1839e824f1e441e8815c81d318145ce80e9176210c44118501024e054a0aec50102b900160028879017621f20b3cbf5013a2052016c18d005905862788825086216c4280869f045103be27885b1086203ba0aec13d18c205740b14153827a1a7c0a9816282bb0a4c09a41538cf204d20a8cbf909ed05065fc8c0a827f0cdc22a400b8016115209ecc89085504e6644815c826b32241a54129868a0f7207ec66504dd0036006819881bb1d7c0ff40db8716087a05dc34110fd008e33883e8803b008c00e40918d0e06aa042c0c5012101de019825680df07544394063849a05ba02ec72106d5015e019817280a7064c43c40399126152a01ac35f10e900ce0928316800b001443e402d82c220aa002c003005a00cc1a2800510ea) (ReplayFast.packedGroup 6 0xe2c0ad823d020a066c437838110d20d541a08353068a0d1c627864904f60ee4428825518220e7c00e8bdf016205d41d082bb0195033e09880ad0a5a1bf40cb401d90d221bc43c883f07a2310c22487ad17e22094042809d003a1adc2d88693079d032e15b82750596096c04a86ba8017084c00540998132084a064c4e30599031e20c833e818b00940b440c390ee20fc0bd40bf89c20612051c0170f01008608a87710d11000e17d80030672188c570823500420fd42a486b080bb0d7402e409d8d3e0964280808702c61e44047813480cf1944033409986c609940e1409198c204e2047cc610e8502365cf834c810f31a409e40858bfe0542041c35702a101761a784f2806700cc3d3405390321e9a009c38903510036009800c802b0054042405190ee20fc3ef404f90ee20fc38f842e8077000443487b7036500b65518aa50322101a001c02d01a9000643a887f058a013c001886f00761224434866708921edc000819d10f21234056883f020d013e43f82c5007621bc434866700020674246887f000611243db80ad091221e441f8871119a1e8c104818b050e06042a982e502360b2c02e85e6807700044398871033621fa00ec869090215fa001c87d10fe0d04041800310d221cc246886f10f2013a001c87f00020d04001824d048e0be2001c87f10de020c439800310d2199c000848d0dae313c43b835d17e22f845858b9513e60bec06a8339027e08cc1438623105a0d0c1ab84f1010e2a44634887918860f44134805102fa29fc01f8069173a0edc02980ef17ea30445f2850510e22b8446680b5003a023c564815f019600ec0c782a6810f000443f8083033a21bc439800310d2199c23f80c3007e2e545f08b0b13e60bec06a833907321e9c41683b710ee04fc119834306ae05741628a7f06ba31a436b886910de2e544f982fb0006035419c83990f4e20b41db8b9d0c3628245488bf100a62fd45f2850515c2018c5648056810721fc000819b10e101c65f8835d0b61019e343864f0221015e4f988691412186c18f4039836a175417b4001800221fa00dc2fb024a0ce401987a7105a0edc412801b0fa500860198ae8800300041a0887c800321bc00088790a3a0084406805700720d14365403987520d64438400180020d0443e4001807221e4437802110d20004484804e80a321a43d8840100a2033a01cc875172a27cc17d886f0042000c06a8339027e000401c887910fa0d1c02b82870c46133c1ae8a91121209a40be8a7f00d20f446278bf1188631a4608887107720d640ea808f07462b241aa8ad300e2176404b865504460ac415782dd031e2f841fa834306ae03bc1db80671616020c0fd815b0d4e036c233809080e32e544f982fb0006035419c813f099e2a440348c1110d2282430d80990daa1af415c83f5173a0d0c1a682d1175203a202bc86910ee12241b4403990fa0d0443a887910de0084438887d000221a401c8361051a09a41248071065a1ec4246835506a6158c063885510ae1e2c1338057068a0ee41ac809705520ad416d82050c7a05143ae8729111d013e134804e80e30084434886f0072000443e848d10e2026443c886906c20a3425c87b1068a17d40df81430266207409188490eba1d5c42285c6809f03fc0f1403990ea21e44378021000221f4438829510d209a4124848d064e1ec41dc8667073e0d14038887d10e20d141dc8295073e21e443780210006000443486d704d22e544f982fb01aa0ce409f8375099e09242468a9117e2193c44985510abe31a45858a7f105a01a41a1804f06ba00740478039031e282456483d30c3602640df8629173a1ce439e834d05a2028c278805317ea2f9406f8be080e301c404c86870bea06fc0a189230f1e1e2c07f86030e5204ec228843d063a062404d82a905a901c643488790f161f2a02bc07110d1013e434804f10f101460de83c2804321f4010887310e2211c06480c507c10086389887910d221bc028836118861204448861b141221f45868873172a27cc17d8347050e21c40ea83b9068a0d541a983a502a62b2405b8193036e08cc3d3882d0686015c5868b9513e60bec43c886910de01441b0887d10e22b240c98233016e06dc3d3882d06860a1c1dc83a510e60d4c1aa8347068a310c24088910f62056c0c68619017e07bc608856d086a15ac63486cb1042147453f81ab0daa08b45f0806706ae0edc5ce815d0862008434f81a517ca208c5d48bb080af2a4443a817300ae2e741a682d118d20234143815b02b209ac33b8086811b30440468be1076e057421880210d3e06945f2850515c205bc14485490c3e18a41c98a7e811b21e438c86b7082e154a028c8690c36282443e8b0d10de27cc0468c1118d20d1c6278051050e21c41dc8359159206dc04e8b0d172a27cc17d805110fa21c45648193046602dc0db87a7105a0d0c14383b9074a21a44378879068e0d141e88c4f18d202346088c43090222443d8818d0c3207bc2b684350ad61b2c410851d14fe1b541168067173a0d341688ba901d10276548817300ae21d40478b9513e60bec0c98233016e06dc3d3882d06860d7443c83d117e2310c43484810c3628245ce834d05a203bc1db824117c20ed41588a7f059618a404d86bd031e1384303833a80a321e4434886f10fa0d1c1e88c4f18d202346088bf11886))) (q (q (ReplayFast.packedGroup 6 0x4c00783ab10f214ec1e18268801f21fc438819b0022004c43b87a9001e00541d5887900be14ec41f86b710ea00940f2815b03c207cc3fd849b096202840e5871f07721f1c2a1834506a60d54349804504d206040a284110fca1da4164809501020b2c1e3820a80230044438402397be0edc2eb8bdf10ee16c40a08167079d004e009802310f9004e43c887d002621c40134013802621e43c6887c8027004c43f401d8c7e007c016832501ad004e00a8a9110e221f40598a0901320d8c052815b03ca1e346218287068a0ee40cd83d100ea0d745f8800f172a30440f587e5003a0e7c3118c4f028a02f424d86870742078457080130a3e07242a6401394fe004c0f881fd10fa056c43a824d052e0414209817502320c4c0dc82cb064a097c19e810a802727d40098be1056e0afc307401386c62b242c58a910016133c014822f00261f6c0e980388077014c019801f0ba204ba014ca9110ba00a443683bc803b03e405e87e4801f21fc007803b10ee1c643d4801d10e221f429d815b0336179402dc421029209a41a981d880af1f140a381cd040e1082027c60b0f75010613480ff04f900ee00e887110fa003c013c87f01661f1443a819b02b601d43f2835306aa051412681d9052e09a4209842108ba0fba007c01d001e00ec007801d10e2147443e880d004e21fa01dc87710fe1adc41f8056804f066c1dc878d050e0e541a286ca801f007401d887110fa003c01388770f5220fc29884470ef61e24105887f01ce03d4059833a804f21d443e887f077221dc35b87a9107e14ec00a82c500222154321864f10ae09a4013834506a60d541f080450ed20a9404a8081059615ec1058181078e10441644027878621dc3d4815b03ca0514020824d068a01ac0c08297039e050c209837b0be20b22008c87d01f202e405e87e4801f00ec43e8871003a01d40ad81e5002a21fc0cd80b3077220c43c680a5050e1f941ca83a1028a003c00880bd00820d140eb81d9009e0784320890910aa193c42b81fd03e2009c13489090d661ab409d80610112113c35484390ef60c5419d402780b603ac090861d02fe009c1bd83df052e11d40aa841306921714164405b8082056c0f2801500b60dec2c9817902421b2c40584350b8208da02dc05b00c3050c20782c9019a065443a810b04e1015e16283450d25013e0ce864d087500ee438803b009e21fc1a0887c809f0074027887f033621f428f883100ea0d4c1aa83a902da0f8c1be80eb0c9a03e2027c877076901361228251084100ee438801d10fa00ec43b83b510fe0d0443e403b90fe066c410851f10621e341a2835306aa0ea42b5811f07c6100c07e843a806f1ea42208736805720fc3d486b70fcd008e1a0887e803b21e405d887c80270d0c0094015829e21fa000c87f10fa0d040004013900e0edc00e400190e2066c43e835506a621d443c802310de000c000886902b6004c0cf802b006e09a41f0828f028e005404087b109161082009c875000221f4161834510f2000c0098869090221bc3e280bf007621a4240889110dd00ee21a81430d82086442488450f62016c37e881d103e0182015c1ef0cce1892011c87f10fa008c1a08878804721a4001836110dd000e43f80010006149443a401d8b620272001c87d0076007400188730aa221a4438817110e2000c00e887300560a1c1dc887d10d221bc25e851f0aa20e541a2830b08861b2c40585b3004500ee1a08878805721bc434867110ee013c3d6844900f9007643e803b10fa21c400e878d033621bc1dc8287072a0d14001851f10d200ac221804d10d21204448404d886a1b2a01dc34110f100ae0018869090221f4438801d0f1a066c43783b9050e0e541a2851f0ce200ac01d84350d9500ee2058869090203cc3cf402b90d20ffc064401d800621f41a0886f10ee0ed2001c87500021b5c627886f10e2007443b887d047a0d745f08ac913e60354570858b152229fc03482fb016e188c5f8804d0076000443e8875047a007443b8871077200940ad819b01620834082838b00060cc404b802a800721bc01d887510fa0eac43c83d10002007443b80c51822310c434861b0dae313c1ae8be115c229fc4f982fb159202dc06a86231522064c5f88a09000600e4101807f100e02742d88ba9006901365858031105a024c25e807f10f2310c40383d1009a005c0518c11086214040438163026a023c3c8869f0b622ea401a404d97e20d744f980d505f62b2405b80310c4620b403f880710d2186c000827b14fe2a444378a0900ae018c046882500e2090c280808702c604d40478791009a20545d48774814721f400081af060900ae015870e8077000443e887504f6007443b835d17c22b244f980d515c2162c4388a9114fe01a417d80b70c4621bc5f8886910e62c341a3878d006220b40498c4f10f2310c03f83d1100e00ec439819b06aa028a01dca0900ae186c031808d06a60d54412870d00e2304404e401d803a21bc43e8341068a21a43d6848d0892199c056852d0076065a00ec87510d221bc22487ad10fa0004439801d050e1c8c3898879107e0404106401d93e603545488a7f00d221bc5648ae10b162c3404982fb016e188c416803100fe000443a887d10e621a44388481033611243d6834506aa0d040518a0900ae186c031808d019e21f44398001041a) (ReplayFast.packedGroup 6 0x7441e681b101c600f4005800f10e6001c2ed88790bba21dc0ce8421028a00341a9835507c2156c02b400b868a04ac017879c800f0d04007887310f2001400688750026005c13480070a760f0c5ef83d107722fc441f86b700be310c3d48a9114121a1c24d856714fe21741b1800b01322c2c008800f10e621e40068875002609a4003853b07860ee441f86b700be1ea4343849b04920c9c0d78295068a0d4c022830d0ab61ae4187801910ae1e0c3c5849d0a0e03b4206802700de15842af8543020a06842f3838b00390046608802510ae0d141a98355068e01143498c4f0062072c14d80a9072e0a9424e80ed0f96055c2338ba90f82051408689f506e20414035803b0716008400a84ef105a080c19f8011021200d45ca8083035a10c4136801a806321e435b883f0d260114439849b04d214ec1e1802510ae017c3d4868700621dec38f81810a860fdc1e6841100de026c07086e305920b2c0a18027078e030a018c8790d6e20fc349804510e6126c134853b0786009442b805f0f521a1c24e850701da1cb4199802d0abe0fdc0378435004d00b6035813b0bce050c10085d3081e0b3c3b9809b041e1372012c3730e65007607d85d2803321e441f86b7008a21cc134853b0786017c3d4849b0d0e0dcc28784a50442060402883870f4217dc3e38278800f005c143800f10e621e40068875002609a41dc883f0d6e1ea4343849b0ace0d1c1a2835306aa01e400e8857003e0064003866110f220fc35b804504d2017c3d4849b00321cb419987c10692222c013873705ca0a0c096863a800f1cb41e1806f066615842af85430bce08042e985bf05ca0ab423386a1000e111c07281a0803f0a1c1dc877b030205141e6851301360d6415882ca803b21cc24d83730e6606041e18019896a1f3c01b4017802621e435b800f10e6017c002800d0d0e126c43a860b0e320024020826904ce00a402782210a86104403782c90cc2037400b849c80270d040078873000a0034343849b0ace21dc0528be11522282453f885d10ea02641b18b0b10f2310c1dc828706ba00645f883d1068e313c5648623006220b41a9835500f230445d48109100e10c4280808702c604d404787910d3e01c401a803f018e004c31f801f065e007200cc00f10e621e402f800d0d0e126c3e2834704d200241a280250052013424a845d081a0fbc013806f0b2a0062013c5f90bee1b2a012c687079a10443ae875b0dc6086200bc35506a61f1400788730f1e09242ad8017028e11741f0815710ce0fba00bc309001e21cc343854302760b840378145009607bc150400d858a21d4016800f10e60034366855d0abe0ee443c80250302005c29d85430bce01941f0402590ea1b3443b829107c1005e05a8287004900361a08017001a0a6c14c887506aa200a00bc043001e21cc43c8269007214ec1dc80270462128c32381810bce21d403286cd07c10036021800f10e600b401c887904d2242443a86cd016a005c29d83c3107e1adc3d483b90bb219541a2835507c208043048693015e003426380810276082c1fb862e807300e443a404390ee21d401cc2910d9a0f82019c8790a3e159c178819d03920e7a016c02d068221e2016c02d10ee1c6435b849d0e821d1404b83b90ece1ea42bd80810a76003c4398269005221d425083c3028a0cc405481af09821e4c16d402d852221d436683e0805309a421040238c0a00d40114027801e21cc34340238b621a7c3c8808f026a058c0488501086201743098084803716c4011401181322fc45ef8033105a0d0c398801b010610c4280808702c604d404787910d3e00442d8809f0fa500462eb8bf10021009643f809707720b2c158839e804721fc36b8c4f0a02021c0b18135011e1e4434f8c11035e0c3200cc5910e090056548868909de01da007c00f10fa030400a8871003221fc0cd81e502b607840f881fd10ea0924389810510f209a4011802510ee0c9c14a83b9068a14ec0138303038a01cc16b82cb04020254263886a804f21dc3058879107e09a4133849b0e321ea4015805b0786150c0d083f7042e11ec176402585b2003a011c87f10ea1fe4007401990e2003c43e80c101f1004e0ea887e8023008c0458018801f21fc43e80130022003c43a8025005209a4438819b016202cc0ad80271062029c1d0802c804f009443e831903ca012401387c5028a010c209803907dd009e1f0807b039a009c151403988ba1082016c287033621f411e81e5041a04140f0826304a60462014c87910fe0d0443e4013801e21f4009884f04ed004e0078013042e083443a4013802a004443e887110fe00b405986870936003c1c0804902b607940bb812110ee00a441f834506820d4c1aa82c107c621d410680130e321f1400487b506de087408b84ab01e21d9426c840d00ce04dc3cd4013802a004443e8029001e00b4024838102b6079402c810310e221fc059887702ee04841608875041a09a4343849b107e066c1dc8013002221dc01482690c9e157c0c0853b0655004e01c84470f5204040e58181028a0aac20883e10a6e0b241ed80950376011c1998012807317042d582110b9100b643e887707560ed2014c87d075621e2008c01110f9009e12e80f680332fc45ef88770b62050400c8054802701b43ca401190fe21c407c80b9017a0f82007c87d0022)) (q (ReplayFast.packedGroup 4 0x1914020400790d21c242ee800310d203fc014400590e221f43c6800f10e600140068875000e002400583b910f220fc35b85db0bba0f0c24d86870022003c4398005001a21d4003800900160ee43d488790bb617741e1819d09360a1c1ac82b106a60d541658079012a00941f0801f028a1e7439480ab0bcd004600883b910f220fc35b887300be17742ed849b0d0e0a541938345008a1a4c00988570f061e2c29883d9081a14ca009c83f0d6e1ea4439805f0786126c343837303021e84298849d0f8e00b2008c0250c8a0d141aa86930022072c152853107b2051415985330bce050c3f787f30fd9004643c86b7107e1a4c022864510ae1ea402f85dd0bb6126c34380110ef606041e6841101361b8c16482cb0a660f1c2f5820a802321e435b883f0d2601143d483c30f3a14c424e83d9066600b415981868017176c2ee83c309361ea4087864510ae1f1443c802b0e32017c3438421081a074420882c90226037435085eb068a14ca004c00f10e62b84002800d14120d8c43b80091592162c143835d07722fc45f08c4310f22c2c5488165105a09940fb887503d6313c1a2835306aa0f4403c8c11001621cc24d8687093200ca005ca7f10ba2ea408480930045002600687c5001e21cc43c805f000e176c2ee83c3093607ac00484210abe) (q (ReplayFast.packedGroup 1 0x21fc1f988790abe21a4246800704ce1fd2004c001000e21a4246822a800f002c004800680170004439400990fe21f41a08878800f00040018869000e) (ReplayFast.packedGroup 0 0x87f10de0014001800110e5000e00480010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4048008006000004080008000000004000008008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4048008006000004080008000000004000008008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4048008006000004080008000000004000008008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 99, 122, 159, 175, 182, 205, 206, 219, 231, 234, 242] 0x4048008006000004080008000000004000008008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
