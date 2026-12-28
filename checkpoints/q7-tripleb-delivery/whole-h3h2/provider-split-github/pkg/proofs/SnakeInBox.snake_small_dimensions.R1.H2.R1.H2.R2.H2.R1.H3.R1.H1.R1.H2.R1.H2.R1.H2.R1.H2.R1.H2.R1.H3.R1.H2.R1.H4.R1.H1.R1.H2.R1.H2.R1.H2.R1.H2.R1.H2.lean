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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ec21a441f8bb6143a20dc84d0835107664f825f1941106e2998612880f101c434441990e6066c0eb441790420d0443c441582ba06b4117440b8b4e245c2d444078962241425743ff90d219ac11f43f983b621ca1f7c3ef10ed075e0eb887284df09bc43a423f90d21ec424684b0847308fc11c821a81030204226887687e70b8c16f822c87e312d443443ed8ec20fb21f7c2030e620fb63b2822e87d712e4434407d80fa17f21eec443088e0f7443b43e98b62244c2d543e786820d5c43c883f07cb1ad440587e287c71c6c38e822a87c30a6c14c821a840721dc39682030e610f7e434831901e301ec07843dd90d20c6404080f0851f0a44147821a87b733046684335866a2d621ecc33516ad0f5e19a8b5487ab0cd45a9427784ee29b21e9c27714d50f4613b8a68879f09dc53343c784ee2992149c29314bd0f161498a5c87870a4c52d43c1852629621dfc29314ad0a7e14f8a40875b0a7c51f43ab853e28f21d3c29f14750e5614f8a3886fb002c518437785e627621b9c2f313ad0da617989d486cf0bcc4e94365854226da15ec2bd134d0d3615e89a4857f0afc4cc42f5857e265a14ec98905ea0a744bd434b85ea25da10fc861043d04de4308136813b219404e43498a5216ba1a1c4f109e6222a19fc8790d66202c3f2433d8d66202c36c433b846611043908434866f2dac5b68229845221d219acb4d00022d3a18ac6210c461894313822f0e261c5444542c180f601d215ac9af13620a9e225886e853f28d411a8a368527294c52a853684f3290c45f8a4484ef29841208a6281fb288450f89f3117227d207cca0901f9002e0058a1b141209d400582c905e6286c07c89c913b227ac00582f30542286c07c8a1d1402280c4f989f513ce275c18a89c684eb277445b89de81f328244df88ab1381002e19a80f905e6276c16489cd058226f415e89ad04f209dc149829f054e09d40058ccf199a24f2005c00b129509d613a8958854f0a9c4b1429f853e25c2149c293130109de13b899084f30ad44cf40f985e60b2415082bd057e27bc4f889df13b227244e589c11372269c4cc8337053a09e44bc897b12ea25a407c8966866f26244c284ca866b0bcc16482a1140a281c4f989f5062627ac4ec89cb062b26dc4d788a513610c4e4fa89f313ba22cc4ef42f585ea2594118896685eb09e44b442f3939e08dc4e842c985420b044dd42a185920bcc150829d04f2262c4c6898512f225ec4ba896901d6259a179c2bf13350b2615e89a885830b0415f82b513390b0615e89aa857f264c0018994857b268411989a2856b09dc150898e84ef0a4c13b897e85270a7c149896e853f0a9c14f8960854f0a9c15a8ccd199624ea15ac00b12910a9e13a8956854309dc14e897c84ef0a4c13b896c85270a7c149895e853f0a7c1508ccb199224e2150c00b128d0a7e13a8954853b09dc13c896a84ef0a4c13b895c85270a4c14e8cc9198e24da14ec00b12890a4e13a895284f309dc4ad82790526331466189328527002c4a0427984ea253a13bc27704f2331c662893484f3002c4a1427792a209d6432894c8017218449f4009801223bc0054273801223b4005425f801223ac0054259801223a40054257801223840054007801223440054005800a226c0034241800a22640034237800a225c0034003800a225400340018002224c00142358002224400142338002223c001423180022234001422f90ce218c443422d90ca2184442422b90c6219c441421b90c22194440421990a2002a10bc83300150856417800a84271f3c00542118dae001a107c6d5000d08363698006840f1b4400342038d9e001a0ffc6cd000d07a63658006838f1b2400341c58d8e001a0e0c6c5000d06fe34f8002837b152c00341bb8a92001a0dcc547000d06be2a28006835b150c00341ab8a7e001a0d4c53b000d0676286800282eb141c001417388ee001a0b5c475000d05762398006829b11c4003414b88de001a0a4c46d000d051e2358006828b11a4003414388ce001a0a0c465000d04ce2188002825b10ac003412b8852001a094c427000d049e21280068247108c003411d8842001a08dc41f000d046620e8006822f106c00341158832001a089c3f3000504361f88002820f0fbc001410387da000a07dc3e9000503e61f3800281d70f9400140e9800e0f8c00240e7800e0f8400240e5800e0f7c00240e3800e0f7400240e1800e0f6c00240cf800e0f6400240ab80060f5c00040a980060f5400040a780060f4c00040a580060f4400040a380060f3c00040a1878a002204dc3c30011026619d8008811708d4002408784660012042c2310009020e117800480e708b4002407184560012037c215000101b6109800080d708440044069841e0022033c14d000901960a5800480c705240024061828a001202cc1430009015e099800080ab02a4002404d814a0012023c0a1000900fe0398000807b01bc000403980da000201ac06b000100ce0338004806300d4000402f80660002016c031000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd9e2b58b46869b0f541a6857b166d0d362b58b4486970d2c1e880b714960f0a1a5c16114ed0bd617a83cf07820e9c52442f582c229d215ac3670a8a0ad41a682f5069615b2291c52310dd0d161a287d710f11a6663c839118f512ae3b984aa8ae7300460185350ae510ee439815b094910d6119843b08691a5e43986870add024611980af012201d2349c34110fd11be11a846e899708cc04a80748973201c40484cb09711a46119807b051201d2210c2330841069e0cd81a6867b001419e468b8b82063c5108a1f09de13a42c1812f10d119f625085dd067519e6023805505a518163cb89070f3d180e437860511fa180a056c23701591806300886e8bff17fc43746738c0a21ba32ec0070d350b0e16188768cb7000435146598fc621e212fc25f10a5195e00286d8879709cc1e544b1896221a2259c4b310d1195632c887288f308dc23c46538e6621da328c72f10ed0276231809c885b000c21642c5858a21da163c2c710ed0b2e16588768a9b09042a6464b846601d207ac0f510d103ce07988688c8f08c401b437186e221f2287c2350a1d09a613488748c571f9443c46178fce21e2308c7e910f1183e139885c84cf099c43a40098012217a306c65b10e517f62fe886e8bf71f7c43c41dd83ba21ca0efc1df10e5076e0ed88728beb08cc21a45cd8cba21ca1e6c65710e50eae329887286d300241e642bf90f2208428484ce816f0eac05b8a291456288450f80fd057e02dc5148a1f144213a215fc869024a282450789f9057e09d64ee849f13bd02de2e68369141209d41b48a090bea173405b82bf13f627841b38545056a0d3417a856d069625cc44f89748beb0da450485cd10d227d44fc80b7057d09d64f989f904ea0afa05bc9dd016e277a2f9c8730caa246c32c45ef848e093410d40c78196031c10d45ed90d2199c22483f0885721a4202842a8bcf1e54494879a8b772a8c2dd8aa48bcb00241e643498b660d222efc3e9035216dc11745d18ed21dc4445456d8ada261a1b4c3691425152e2a58c948b9f152c64945cd86d2285215ac2b5136515162a289c28b6b21dc35b87b90e5916b643784470b5721bc312860084f72ef413d8bbe8b432bd43148af68b3b30043b38c028b372bd43158af68b131c1c204804b10d1161e12782490f2d1616343840f0b61160e2e48193045e0014116457b96661a54598457596062bd457b88ce8ae71dac44545718d0e194a2b7c49b0ca50e461c88874897b1d8c3af888a894b21cc0f2847083b321cc0f281d907eb06940d1821a86fb1184269437386ea06540bc43658a66169a189c11d02561bfa136c26d10e90bce11883f4853f21f41b8802d053d0b264378605121e1802150c5170bf90a7e02b806f04350a4e390871f045509e617082dd111109de5de8283177d03e63cc892d0f29002e13c856f04ee0a4c15e8a51053e0dcc1b2800b05420b241798a31143e28cc4ee831301f2277c4ee8a21143e26bc4d880d5094a21a207cc9b7139603e44ef8a21138212f207cc9d9138e275c4f68a0101f2285a1b2c36513ce0df407e89fc86e70df407e8373140228640058a328adf058453d4279951e2a342b7827914fd15be15e8a4d078a0f4c1d6c16114f10af61d6856f06d2286415e8373140515be5178369142628245168a211176287a1b4c2bd13fe27f418982bf853a278a15ec29d06ca27a214ec3690ade15c415e82bf0ada0a722b8c2b5136915be2a289c48adb261420989828ad72cfc0038b408ad32de40028b7a8acb2e1c1278b888ab7309c1998c288aab155443c8c73104631c22aacc7106f631ca2a5c87f19220e946474549996209cc65943779972002465d437386ca27b41bb8545059227221b2c3730a920ad41b245498a8a271a15ac9af10de26c415a808110d105865378a7102c221f22a3c5330d06186a2a2c9bf08c62702280ca1f1442140427d822e8a871b743d883fb0e0115063d884050db61c0223ec60310dd11ee23d847d045514fe43c87e5124a1f9a29ec72b10ed14ee2fd886e8a73065444441a98b4e06a42d54537811e08b229acc01180611943b98876874b0e942848878873f0e7c43f45218936143634384d281070b3c04182d48a17056c1c081788a132104437450789ae13cc282c4e3045d12de25b88688a0702e405e821a89ff0d541a9821a89fb0dd41bf888889f31c4438b822e849f21f4127887489ef21dc39889250e6513ce26b814309a513c63968876899f1f8443c44cb89fa13fc44544b9901a2024403880b045e13dc27c888a896b31744078c5e895f1dbc3ba822e895b1e74484879e89571dbc3b58775045e170c445437b86f621f2254c5e30bc2129e36d822a893b16bc47b85ac86af0d5c43e446990d2138423484b684d709ac43a448f95522afa242c8730aa2197223bc34710f911d639a887688e70d1c43e447183b221ca237c5150a1d11b643e88e306e111ae0a0814909b109666408259190511a60a0814909bd119e46581d888cb30041728c0288a308bc3588734889b0a1c1cf4417882e21f2225cbdb17d910ce6188257186510c664d8430883b10746524431883a328a217c809100e222a199c33310e9109621284d8885721a4335847f096510a60e081c50dfd109647b84da834f069c213886e843b087421244278c461872212c6bb10f1108e0a5822e8843) (ReplayFast.packedGroup 6 0xdee411837b10f107fe38181ff0e0113b6204864702b106b62fe81ad0c010226022864680ef022403b41e983d21fea275c4ed09d6222a447c87303ca056c1fc488d97ae20c65f58bf91061221e13e822c89ab05140ae84d4910b16cc11746a78d4e196a0a0c14902821352316caf50c5a2bda441cbe505eb2fd4602429d88b6184a07ec29d01fa0bd2440c3d900960ad243dcb9d176121c662e881b18bd0636551818d15490bc660082f1180506ee2948803037616ba08cc3650a660462436caa30b922a92435cacb15a5219e11482d890cb149c30d81b90b5d218e0a2822e8c5f2bd43178af6895f30042578c02829b11d40a684f0832f065c0cc821a90c307d41fc485f90e607940a783f890bb2a8c2e08aa490b72d6c10e8b5c84a730741298c1e90b32d6c35c8b5c823304642d748318d9e1c2c3688c150da60f4441848438c42210a429c51d101a17ea3d5c6230f5504c6220822a825f288450f812f026208b2428c50f045521160d7847c9087189c445484197d220f65fc8c088b6304b408d85b080ef01dc325483390e608040b381d68e37017438d441983f61062418c6d7187e2094417cc49105b315463048258ab60f5c20e8565075a10c41e948158c4a08ba409c62508f1153e2a78553045520465698ae8901f111c39b412b90d2100438187cd025623e425b47f9887a17d23f5c4cf035e18420eec87303ae230c0ee43f787ee0bca3f4c5270c46186a0d5c1bd0356186a3f3c4dd1202135a228c6b7024f1c04093870887df21dc1f783ed088e11423f2c40109c612da3f1c4e108ae13623f0c8770d6e20fc27847df880a208438047dd88ba17d23ebc8690f6e101443484490ce212c23e8c53308c2213430947cf8cd61e7a1d4c843075221da39fc877088e1cfa3e6c12b024e12ca0a5c5fd029611f23e5c86909c2110c1f847bf90f21cac39c47698ed20b3a2dac877107e16d23ddc66509091ed605d80bf04351e9e3d387b5085d1ee6115877105e51eae295861a8f47118c04984d28f3f154432f479b87220dc23cac179117a05fa3c9c83f10dd1e4622a84e109bd1e061fd82f28ee3157c2ae822a82af055c10d476988c6025c26945578ab2155c115476182d605cc32e43fd87fa0bca3acc877088220fc39f4757893621a433384e108861ec41f84747828a057426c474390f220fc35b865888df155c237473f90ee1adc37c473d90d2111427083f0884f14ac213473990f2184430b86b30e6b147411742078c2e081c26747338f4a1ebc21745ff8a3a17fa398c7d30faa08aa397c6ad0cb51cb622a86250c33187448a86188e57202c406822e886b113c21a42a7854e21a20fbc1f70416222238dc041017e0544323467f8342067c10d41898cfe198432a4185830a06241f94715830a06241164713819a0ca417e450983f207940a781e0875314241d48878863b124c2fa4253863a1ee443b425184a2094c10d470b9812302c23286fb97ea2f7c5f246f990ee1ea427846f590e61544332860c8de321a407a88a301e51b965f18bf28db32f045ea458397322eb21e0cb9917650d361a683c08ad72bec588455595f62c5a2a5c3c715c915265678ae48a8b2b3c57543bf877e2afa0b0c161153514be5418a9a8867058454a441f95062a521edc3c70aaa2b9a1e3c3c70a922b421e3c3bf0a8a2b021dfc2c1078e2aaa160c161077e2a5a11cc23300260a3c1604161872a05845424037801e0034118805b047200da03ac233017201ec0cc8074879317040c78582867315743ea82350a5e145c20f42218672088204fc339013d04e61e48138853b0a742b542f5853a283c17a8433144d0e5614e839507b6284212cc2590a95156e2ad854a8daf316463246d598823132369cc4118951b4660c83d48d9f2ffc60746cd97fa303a365cbff18191b265fe8c0c8d8f2f6c5f746c597ba2fb235ecbb917991aee5dd8bcc8d472eec5e746a1866e2e9219acb1d06691a7e58f83348d3b2bcc583469b95e22c1a2e7caf3161115ee5638ada8017002c55b456d80162ad22b5ca0f07290a762b5829d13c915ae4f089fa86ef32a41bb43d3994e0dda1e2cca919590eb66538cac816f02dc54f434b816e2a72005c0b700162a8215ec34b150d02de2b583ad07a60f1405b82bd149d15ae1a58a8a8ad30d2c544437799560dda20ecc9d0839152e646854a8acb322c2e7425998de09622adcc6d04b10f5e63583d687ab30941ea43d198460f4219bcb69066d0f3e5b383ce87872d941e143c196c20f0219acb2f06690e9e59683a686cf2cac1b3434d964e0d322aacacd0a932af42a2caa7078f2a4c1dfc16115010e5651282f482c310cc0b083c7077e291c511839482c305845394433941a0f6e4f089f6856b25d415a43d992e60ad21bbc3d906ee152465b437786ee32fa1ecc3db07b2152465a43d986ee32f212cc25918fe155463b425984b2321a1ebc3d718fa155463a43d784b232121eac3d50ab630ba1eac43318710f461e8855b18590f462198c36866f0f441ea833716ed0f562b48b8487a315945c943cf879e0f4419b8b7487a315a45c143cf8aca2e421e1c3c3079e0cdc5b943cf8ad22e021e1c565171d0f061e083c3066e2dc21e1c56916fd0f062b28b8c866b0cd41e0857b16790f062b58b4a874f0f641d3857b16750e9e2b58b4886cf0f5c1b3857b1671))) (q (ReplayFast.packedGroup 6 0x1a1423f84d88dcb3014603859d17e21b92185c30b111122d645a8868919f1a3c1b248b5888a138425b485990e611c445a81de8d3b20dc12f45cf8d3a173c57a8af715da233c56f47698966052425846d5941209d407e46d390f210bc44588370cb10f561dc8768879f0f541e743c387aa1b4a1b3c36707850af615e8ab08d7302dc55943cf8d721b5219bc3cf10b20cdc5d3497b879e2e8a4b7c3cf17410f4660b83d092c303444b0467788ca21dc25785c70b8615ca0f7c86f0cee07bc434449184a212424afc0e112bd1aa635f86a88aa71edc4b743d990e61a1c1ec44998aa6126231ac0e10c69229e05888a691a7234c43e4893912621ba4bcc66710e619dc0ac83f891731eec4394189831221ca18ec5dd08820c721f2c3e510f108e60068238892b1c9c24a48b1916221ca14bc0bd117106660cc80d1052e132a4bbc5dd089e10e418e43a5874a0e7a297c5690a5d25d621784b90cde0fc24b9c0c50c9525c627f887e92df11244b5496d88021c1a4b5c6b7107e1cda248c24f0f521e72061c79d095a0fe424880c310d125a660a83d092bf257c43c416582ca259e02e864692cb0e0c1e549638a5a17544ae496181a6086a4afc72b0a3a19624aec5170a1d1ffe40586c10ffd256e0f4822e92b30714117453b90de14ec2fe432d865a0bf24abc0c50192086a350c6a10da50a0613f82811111255616088f5091e0634548421f843a087a4a9c7a90b0d23c643483f111e212da442c5b7110925462f185e10455253e010801f025e21a4471494d843a18aa140cbbd05022efa354c7310d52196a13fcbbf177a09fc43a4281850221d24a5c723050e21da371c6e3177d24763768b948e5f1cbc253c6dd094d0ea61d4886e824b049424889df01fa282447180b313e60e52092c86913ea127c4ef81248c63121c21e85d70c6105560aa8159043514ee48e853a92932b7c2d0894795d22bfa4a2c86913ea04924a1c3d7105f1ae441742ed85da21da4a0c7250e4e08aa318c72708be17d22cdcaf515ee166c318888a8b6305bc0068245008618ba2bacb050aea2b7c57441ff8e0607fc2d8822e9163077c45881d6927f1cac401493d8f8a179a46ac87504da2354135493b8192191a317c21b0a06191a316c62d0c5e08ba49cc8690f62101425949378f5a1e5a49ac0c5125518ce57a863315ed24ce0f281789257024c3254929815e02c410d49258d723122490c0970595246e334881f0c1d246623182ca9147128c250822a85970b5446a82d2858b21dc16588a30589219e36188669217242c43c4917900a244c3ff4911812e0b52486c667054f1124258408181020a9a482c3811209242e32c890d0c21241e00182eb04592416024817691ff1dbc11748fb8d86196a3eec38f10e91cbe24687b10f2d1bd636d872e8a47148c43943ff90d210141ff45238d061bd209ac1350a4621e2106c709024e08341174495892a1f7247cc8730182223a0c9c28501820c9c455418f95462a940c78193045922361988097059d14162708504910305dc031817889b7135c47f84da90b702543484831868221fa241c86909060fc234cc15902ed049607e8395024a282215fc8790d5a0afa219c241045d0f6623f85cc877f1a645488869110227d4219848f11760efa129c3d904a6216c5e58bd9178a2232412c3d904a6216c41846d187b22092350c2530da115a634c8568869b21641a643c390b20f0a1e7c859079d0d2e42c86a0857b1a641a542b58d320af20b0c2b50d32058205bc699016d152e34c82b50a950f6e34c82b507b523de15a8699086523d634c82b5077d0b0634c82b505810e5634c82b5072903f634c82b501f90f1e34c82b5078e2baa2bdc00b0af5156e1ec855a84b30f6412c43d787b20f5a36ac85b0da91b4e42d86d287a3094c1e843d584a6306c1ea46b990b630fa10ec6b9043a21da019c177006605f20b1c16302ca086a2b8c57110e523be0ad887c91db05b40b7821a91d72b24569463581c6103c28346338c6a18cc11748e990de174c31282c8912b07940ad817685cf0b9c043822c85db1eb444a42e785ce0bb44444081810221ba471ca2109d2287a441c87717c2119444148e190e6059c46bc1f903bd206662e881918bd234e1c0815b11ce0dc2468cba910ea2f245e588cb84f62ec4462cb951739230e5e28bc704f62e542c148c1883a159421888c08bb3185448e8612853b1a142f1829c8adb1764437400b8d3215b40058a910319002e1a5800a90b721f41a28c3a8d33290c34c8a43148a04d234cc8790a4629121ecc69910f90ad615a888110d210241ec485990b2216c43b4253983e307412987bd8f7a21a2460ccaf06ed22fe24a845b0be9217e43980b30402217a45ec0b302b2229a24cc49908220ff245dc5bb14fd22e60ac88a4916f21dc22388b38eea14f2029c0530076191a40dcba91761206640d8819045d22be19987c505b10bce24c841105e51a9635286bf0cb504965108125143d07a60f4880291570c2417e48a9892a126411548a780b6229602086469143136408b84d28e7321e411787390d66083c384489f90d2138c20087e5113723e4259489989ca139c44547e58fca21a244bc4e108aa137244ac44909e1224e41188f90bfd2246270845509b1014601d80510c8d108622d84208bff21bc31185fe904721bc311851d08f9) (q (ReplayFast.packedGroup 6 0x230c50e4a57881e16a252ac72b100124965518aa5031e08dc2e0482d924a3224416453785b20b54111853686cf2c541b34a53891e2b54574495b844a0b3a460c9690dae2494416cc5518c20f5c46041bb8376256a368c6d7124a20b43684a5184520b3a4fcc4010e05185e28f86168dcb2f9c5fa86e513f23012527c1eb02f12936298895c8087010c01b4a4b852a0c3406082fc949310344cc4a4788ba0c72522c6870ae2247c1e64a4384f62e52355c6ab11f5080e2ea85d7045504c6352813104051a2657a862915ed01a60eb806908e1002634480088d4f1afc3534a418a662672296c52d0a1d177e1a4822f081e177a51fc873019a20ca51ec873139626f251dc6b70a7928e628f853a90cb21e441f86b510ca1ae2519ca911465047608e83f0946f1124150c83f054128ce47b8a32942711245094a35804e2612432c2110c21036e06e80da85d730041758c0290c721942a381e910c6184a519c48f117609d2461cba910ea2e7c5d888c28f931f240044a318fc608ba06dc0db02ed241e11b8714887f300460182f1120e12ba210c43f084127a643c86b513d128be2a4818f091d22ce22288b2945b1abc27845c18b82172411749018a0a18d420788f1920213720f9c8f1096e10240bb41df83e621ca027c1df10e500ee01d804e83bf078c0f881de945713b42584a2998020ba4601448b89160fec2584a2788b6109a512c1c7100107ce0f181f303bd288e2eb842093ff17240bc42ed8d5e0bb2430c87303c621824fcc46517bd182630586090ff5159608a81230b5110c62b2843093bf1eb438c895589021f143ce46c593f2277a145c28b13fe1b1213ac9f904ea255219ac28b13fe0cd2129c28b13fe094a1dfc27513f20efa412c9ff10491b464ff86d08db30a2c36c46c785161b1a225c28b0895058613a81608a9709d44fc854a87b709d44fc83da91ef09d447b48f584ea27e447a42c184ea0b0207ec27501f9123e4fc848e878f27e413a83c68af727e42bd400b93f2002c5638adc883b27fc20e443193fe10c250ec28b17ad286e4fc8ac4943327e45614a1785162f6250ac7b7081212c2509c7b70fc1013e0278646942311fc28284ba941f080c20a4a0d8a5220343e84a0b8ada066c2f948158c462052503c045006d032e02280cb006d23064ff8259118128160038888940715242aac55506cd0da6197836894031adc4e249ff992e213c64c49fd95de15d24fdc443108b10541f545fd8ee21a1c32f43eb87e223cc1f541bd837a211220ac5fd082a18024e8c8770d6227424fccab90ada2aea4fbcbbd0e222efa4f8c6bf04552396472887e93df089410d49ed924a31524f5c34110fd27a643c880b0c21055e0af815693cf1eb439b42898ad60d3203ac095051201d24f2c87303f6255c0ee49e38436140c1f084ca93c3122c3d886dd0f3122b643c880b1215083e16b88ad05b107160e2820f122d277e13a818f129e25524a3cad3128d27760fd815b03ca02cc0f049db838e084448b49d986f60dc24ebc22b1282196a4a2c2751412238c160439584ea0e544a2493195aa2ba4498444d877211324eac7a9052618124e9c96f1769274643b87b7089214f24e7c689105200224e6c095059d2396472839e85530aa416c49cb8bb61774115465190ee14f449686509393270443e4395872a238a4e3c34110f9271643b87a908e9126636e84989387258419382849383056c493c38106e118de0f7863710b11f46400892710050c2e34787d086030c04185469980821a62030c2eb0ede01824dfc04b00921c1a4dec8730cce17ca4ddc09711b526361b38aff1629236e16788db05a1261609a81768d731eb435c45ab8b56261235cc4490e6d0e9e172873686cf1ae41b343358d72173c577833516060d2c58c86bd074e112c4b786c9176a1a845e486d717b22634368434d8d720d324dcc6b9074d1a7e35c869e936f1ae419a49b5879216a24d9c4810f621e824d8c51d0a0910ce04682d680c310cc116405980c201640be418b87420e8c0c543cb87460f2a4d7c68f0a6611542ec44a98dba12a24d6c039007e0b3a026c2d9009a0b3a142c305050a0bf2417c249071e11b2362cb9d176e26ac3518bd90d8a2fa43648bf90d42302436b8969105e1b424d5cbb711a126a623f86670cbd21ae58185750b4221aa4d3c34510f91e06208878092632c0456485488f771fec49887fc8a47174c43986830a4624243dd48a98f8a22a24d2c68f0a66187a13bcbbd177e09dc44349a3868e21f2454c8a904561b743ce49a1977a13e45df45198a32188c2d9854c8d732c8c0f78b20816f1ae405b88c9153102de05b8ab091932a8c55288c915210a2e5e98bd105161c8c43b478189121e024cfc487067517ee43c851f0d6e13d62fd8931099d022e43a822305b2022c13744ef89de13d4117413382660674115499d87220e24401499b85fa0c3c181888881e321a410d87b501e1266636e83f6932f057c4534995925208e24c9c8790cb2248c30b499188c608a43ad8331059d124e24984970455062e0c581871111263e21f85f4931b2fa46308bf918aa30244b48924931729fc2978aad155e0634548841e931321cc06081e508cf21cc23383f8926f0a4c49b49879096002220cc41910e526160d6822e9307213c1db87fa93031aac149865a92ff0a1c13c82d692fb) (ReplayFast.packedGroup 6 0x257c541896f14c62e544b78341134e20fc35b895f10d220942f088730f521b7436d887517522ed435189c517e20a1c5878a4f0902227c582819b07720b2c231809509fe28d437484cf16121efc4cf85e90e792c165d486db0dba20fc35b84b518862c1c45f8bbf0dc22c22531cb1117e20a1c531835311ce0d545888b95161a2bbc2ba8a8312de30444398957155225241b38b9d176e1a8c5874a63949e120444f879d066621d45d48bb50d462c141dc820f05aa0974111808f177a063c5e48a630d8e237c1b38b9d176232241294b05975221d41438b05160e213c5de825d115d28ae515821a96272c14299884f05b20e7c114856d10021cb4395491187722442588c86913bd28d6434844910e6056c45a8407045e07bc1f38a3508e12c3e5d484b50682310c627835506a62c34439895715922aa456f89490b420d9c5ce88d117621b1c644834c938b21a43d48ab30902227a19dc3310a660cec23182cb05ae213c4e24b0984561cc428b84ce960f313c5868adf129216841b3897b176a2f243638c891592094c2a48bb105122e7a582c9af13b608ba4c1c35506a6269c439815b12ae05644308aa909fe0fd455088590a66079c19880930b6a260c4bf4b0187ea07940f046038ba620543014afd8a8a237a57dca29109a14cc3a987ba95f3128c25088a30e621abc47d46078ba62054303450f8a22143a152c2a505560b52431c11910c52bd608c86c30ee12bce29981e887a7034406984fe875b0eb41e94af188262292575cac915a52b9e43985d30d061732572c6c10f752b8e1e88ab495c30ee44e64841976a1a845e4884115692b7650687c50fa224043f1872a91e31f144784adb8c3a240c3f445bf92920d9a277ca2109de287a2dec5bd0b7e222a568c8690f6e0fec4864a3790de176c3338a36959f0e544fa8acd8cce0f6254bc1e5029e2a5a55dc0fd083d2abe5e48a1891af21cc0a788d6953f21bc2ed82a0953b174c4d44a5f90de2b242d08a5e94ef25ac50bc46305ca0b2a378cb9511f916d6143827905a903d607a80f30de202042da49c584521eea4cacbfb1811206e40d8a7483232a8c0c88aa491fb0f0450e8ba90b05194e3d489c511fa194a4c0ca771545076e0aa81da8d532a8c2e08aa4802b004c00a89948d3f1b6c05589808153029c05486a88b63004400785b0866f1a7c19b49b7936e0cda1a5c69f069510764db834a878b10741e243ad883a0eb2363ca170d8d286e50b8bea9433285c5f442bd857a286a05bc0b7143526e658d89b893c72abc50c41f383e621a2422c84510d111ee23d8868938708ec4e14197832e278a546c4ff10fd2a0655d8872949b2a744394a45950221ca358c6b110ed15be2b7887286b3269c1ac4a23948a21ca245c48b10d127760cd89dc942b2854434444d889a21fa4e0c9c110f91e062af8780905f20bc43e495f81ca257a509ca9f10e522fe39088be940f1f545264637887a288a021c0b10085178650988768a6315b431b43eb87d621a2291c52310e511be2f087d50a6211ba09bc135026d1b96372888282670434099415982b2281a22fc3090b69106e2f1845f0d06106a206c40f09ad0fde20683f6825f288450f8a8d025d2b1e43484b90e5611141f542a1854221ba562cbb51791198e3368663085d23063508c0911812b0e58583669583254420d4a29909a1a0c5144abf8d062af62e9865e801321240044abb8d06174c1d54ab995fe1552480c0e312012436486886891e31184426889109b2228439587d1100a14ac36085048a0f14144788506956f1b245fc86a1181225a455acc4f10f2310c25a86d095672834558c3ed0aa52ab62478544955720fc35c4aa990e607ec0cd81dc92eb25d44344aa78822169a550c84d08c21a3c514c5330bb1210650b884112d10bd617a83d0940b28a45028572913b05f444e817a9317262c50c4a1d978e287254fc47f0d0a2a0254ec47f1489237e2d08afe9187051c39b447b8a0a11ec25b48259426237c2a9434d91a2285c43a8bf1104a094c50e89f704fa0d344614a85891e2a145524a719442287c538812e904b2fc44124a9b866229aa358c6b10ede2712503c0c9140d2a5e10081e0863b116c18e4a5194a2200254ac72d0f5608ba472c87f052a2392549c129022e16a2547c24104ed2a1653f8a84951b001427747958f2a05fc09a84ce916321cc45881db017a0fd24c1c2291305293e4f9886914fe282447182748e6b1cd429f456f8d0a15ba0c3c187149d292e193823b149515ae0f181e0869b0d344928a610ad529ee0cd844c949b175452646c593e629fc53d848f000a1b12545c0fb0961047608e84b0894b21cc28184a4951321cc06084a4950f0ba417788888dab1b541ca88a713e52a1624782750d162a8a541cb1913712a062e986670ca929f65568a1894f727cc4348a7f091e09d442e850094d70a6c5354a7987e60b6253bc3c91549273614d89cc917f110445f4a75978a2872539c049126529c612084ee94df0d0c3954a6d883e123a1acc06f06b122fe2eb88be8677175c19d4a6b81260b3a534c16b0e6d299e295880d0a3a188c2a649479596251a532c48f15a9298e50488e3078d298624785488a6f0fcc29b40619802300c17880608eeb2e7c5d840618eea018252fc549051129765d88bf514b72f1450e8be484fb2ef413e8bbe94b3)))) (q (q (ReplayFast.packedGroup 6 0xd5430a87590672129c2568333107e1cfc4d386b70682257c4d08bf114fe0ad405b8ad715222a642f089f5072a107c4f18ad315de15d43298bdf0016173c6088a0909361a1c54285451752237c4dc83370d7a112c39d823100822714098822f081e1bac6448c4303d607b40f28a87161630041b386c912f621023f9c9970fe6068427f47f386aa0d4c4cb892912551cee1aa89a7077213fc1f08095139a0b2c11486b10dea2714117877114911bae0bb8179026a17043a186798fe616a230ac8730336129222fc4410cfa285c39b43a78f52291c3e284a709590cee19c84a70d562be4473425b92f62ed20dcca8f134106b643e838910e902460d0809081ff112433381ac800306643d486b710fa0e44437883f01fe06e434185d3000221f41c48874800314cc19c87fd04b60a54000839104b61adc3d4883f0ba61a0c29987fd10ea0ca405a82950722236419688ab08be02041b7875906721a0c45389a7068213fc495895f01260e6c16582cf0d6208a411789c50abe0462000c31d0b561cc411589c500021b6c054822910ea2364193833b064e1a0c211849b0a661ea414a883f0d6e0d541a087b512be0bf4117830d1526049c20784dd103a207c2d4846309560b5a19dc653115602fc05d84fe84b714cc4268a290eb61eea128c1ed079506ee293862315b506e607f886f107e06643d486b710fa21cc47c815b0d2a2a242b685330ffa2a8443a82950a6606940d18251018207940ad8391032617841b5839b09fe010432380f502f2104c1318679136903fe43785a115be29fc15a80b715922b5c5768b0300161a6c41f8a9115321ea435b887d0722304439d8c4f096a14cc634880f0d06174c19c8c890ffa261c5f881bb10fa21bc39d880f033203fc43a83910f52261c46c836f06760cc435b87a9107e14cc34185d30ffa0ce445383a7134e13fc1cd82330126236c114865b100227144518771133d03fe3d4886f0e76203c64483391822168456f8a7f056a02dc5648ad715da2c0c005869b03322a4454c887d07222f7c2f087e113ea0e5420f89e315a625244dc833701fe096c57c81b881ff168456f887511b20dbc5d4887517e231a425a8615114e230c05981e50102078442880fe8c2b2c2c1b3897b176a1a8c468844b14322fe4367834118861a8437541bb9412108c2d5831d01fa1cc4115841f0db602a44f184ad0c0a2ea43548ad30f82215424789490a9226e42aa833712f62ed435188d10d8e06ec327863b1616208c144834113422e7c30a41bb8a66046443188470375267e1fb872a874f0d4c1aa84ff1252024c11c433b850e0ce441f87a90d6e1b7436d88a3045611041d3833a930f096c57d84ac92570d5427f890387c224aa461c1a509fd214614d8934901f1cec43e8c1110de2b240cc8a910eca21bc2d08adf14fe0ad405b8ac915ae2bb45818b0d15062a4454c85e113ea0e5420f89e315a625241b3897b17be002c34d83370e7631a425a8c111752271c5da8c430d4623442258a1915422fc45fc86cf0d42322437547fd888e1894461861c8ecb168456f8a7f056a02dc56b8aed1606002c34d8b0d15060cdc63484b5189e2a6443a8ba911b2271c621876514122a8407e841f13c62b4c4a4836712f62ed435188d10d8e1ff41c08b95173a2ec4644834c8ffb0a1c46c887303ca056c1a983550a0612940ec839b0082191c029888104ca098c53c476590e6056c45380b306a6076207fc0b303ca056c27f80410c8e03fc07a473b90fa0e2443a46159762310c129460b8eca203a269c21309a516ae341855f08220d9227bc77110a1108e42b87c7130d06e634185330f52096c42685ab095a1eec2af83f70ea61b0439d85af0c2a13dc0dc84228b571a0c29987a904b6213425686ab0f761d4c5604211920618720ccc8690f520664246886f121a10042a98ad10cce112441f887d0722174c2d58601038e08444cf853310021ff4398860b0cf9271639886f50455267e1c488748953269c1a0895f0951260e063832c91cf1dc4524822a86f30f0c57141af86f60e041bc8611099e06bc10648d38ada0e7a432c0071115096e36e825a90c714cc08c85af0b7a08ba412c8690cc62b1a376cbb106991aae3e986aa8dd7310c6278ba9069a2ad45d88969173e302414482f105d628ba254ca25045d11ee50c8ab68627118c16b42b990d2100418984b684b7106c39886db083612a43418533109a1dc4431419990fa096c0cc838910e906660cc88d910e90666434886f0bc20a344128553107e21f4439815b0f521adc1c88481113e269c1a983550682257c559868f10ea21cc4b0889f10d2112419382fd056e0ae4589820f08ce066413181ef1455096e43e825b11b221d212dcc11161a29fc15a80b700162a4454c89f3072a107c4f18ad90b9e21f44348c690f521adc1c888e714fe0ad405b800b15222a644f98395083e278c56c85cf161a21f4434887315d62bbc2ba8a83136e234c25a834118860d541a989a70702304463487a90d6e0e4443a8ba9070a0e2c13d86bd10de20fc2f0882512be096c4348449107e1ea435b86db0dd61bb443284cf0a2e11ea12dc983149e12044ef879d17e20ccc1438b070772066c10782cb04ba025410d804504b60adc22648e7972a1074437883f0bc2154c41289a711ce0d041b58aeb189e310c5778575096a) (q (ReplayFast.packedGroup 6 0x2f2436341e98512168443741ab90de152c2d08288833b27cc1ca4113925a2a2c14940998132044c2e9886e82670dec1c0812d8d6e1c02089c68f03d2044c04c882b06ca104414985d510dd044e3478099071207a443f825d14fe0ad45488a9910fa24b438f813310fe067414980fb0486282407e841f13c62b7c05b8ad915da21ac00585cf161a2a0c19b8c890e3221cc0ad856d189e12d4089887504f6271c1a9835518861294527893117520d9c35e897b176a23443638ba910d221f4439815b161a31a456f886f15921ff42d08449173e12c45d881ef069a11c41e98c10822720ac29981030b5203ec089887f10fa21cc0ad856d0d6e1c1c09689a7138e0d4c1aa84a5035621ba12ec9c710f1090e439815b10de21cc2b688590a6207941538868835721a4439856d021a112442c848b112e17a4092c72b0e8502660f4882b013221bc43f89c710f20ce414985aa81331a3c415809906ca21bc0f4887f138e21e45038293082104360f781e50c2a122a065c6130356186a04cc87d01321a3a04dc48b05250266644886f10e621fc0f4872311de0e2441585330e3224b4086877d0f1a02641e989a706820d4c1aa8879107e032c39688751496270c43484490c6a224c395822f10020704121409998d22fc443785a115be29fc15a80b715922b5c5768b0300161a6c5868a83066e21cc415853315222a645ca896f01362c3443785a115be29fc15a80b715922b5c5768b0315062e544b78c6900161a6c19b887311de20ac2998a9115320ca4066886110ea0e2c1c289c704920cb443c883f0d6e02644278ba904c22ed4351812504920e5436a89f306a611d2092c41f13c62b4c4a48367173a23445d886c7024a269c4af412598862e545f889a114ea286c5fc86cf0e160f0c55a83d10dca1b642c187fd091e2a8c552886d079212bc0468c05054a1bea04dca090e5a03f420f89e315a625241b38b9d13562edc35186c710ea0e2c1c289c7064e092443c8c43107e1adc04d884f175209744e388790492123c3628a8510da1aa40c989f50e56214204dcc4310f22c3443785a115be29fc15a80b715922b5c5768b03150625bc5488a99141203f420f89e315a625241b38b9d1356002c34d8337176e1a8c363872d17e221cc29986130f561eec23189a104520b5c167809b17522ec453a8a1b17f21b3c38583c3156a0f4437286d90b061ff424786c5032203044cd410d83d21c64644886f0b422b7c53f82b5016e2b2456b8aed1606002c34d8b0d15060cdc43f838915222a64608830103d21c8438f8719125a21cc43f872311de0e240928875138e056443c835306aa13fc1fa8935094a216404081ef054208ac0868a8a8603282439680fd083e0c0443a827b10de271c43c883f071212d42d08adf14fe0ad405b8ac915ae2bb4581800b0d362c34541833715222a6450480fd083e278c569894906ce25ec35d8c4318d207a438c8bf1105614cc62786b717522ed446886c704a62ec45cf87fd091e1b14542886d0d521d944fa872b10a10c065868c69172a271c43c8c430dd9090e0e3853c81970d541a9824310e60ca4389886110ea0e2c1c280cb06020fd410d83af073e024c05082d484c31894223861d08c6051c152853c84bb1ff447e858314362fe4367870b07862ad41e886e50db22ef44d0825d0482098204cc873138e21e430987bb08c608a44c882d70136026444481e707362162428c4a913a104966088c69191221bc2d08adf14fe0ad405b8ac915ae2bb4581800b0d362c34541833710e62a4454c8b9510ea271c46c887918861bb420f8395024a1b544f9835303b11bb625a886f0b422b7c5768b03150625bc5648c4f13c62b4c4a48367173a26ac5db86a30d8e2ea437641ab828a06aa420cc0305de281211bc277046e26821c4c875071221f2130cbbd04ee0984026480f837e08aa2e3cad3129112f61f685c7097907a643e857510fd06ae40181e9035608ba3fecadf14bd1fce5ce8a5c8e77115430e43c594122a121bbc3c506ed02fe1fa80be8dd721cc333848d15cd1aae56788728c2b1124434457580020d0443c40ff81fe21ba0ddc6830ba606ea23ac87307ea2a2222fc5550b410e9e4dc833686df199c16442ab84521d1416c41eb95261caa0d6c14d041a11d20ccc0e11201000643e8001071e21d2098cc0507a102fe0598a96800f20744038610800321d443e8199000e2364000828d064e22ac05f80bb09fd000643e88d907160e1443781ad0332000400382ab067220fc3d486b70722194c3ac873f094e04c43d482ab06721d64253883f07221aac57c8771045629241f789a7141904c61dc8295064e269c1a9835506820dbc1b5895f0f6a0bf4187849b0d0e1cec1188041114a04c411589c50826219c37581eb150d02d605a832c86771a1c55342ab90e6056c4c4400790ea21bc41f800103321ea435b887d070a0e2c19d835306aa0dbc1b5861506720e9c1dc828708be0a1c1a983550c2a0d044d387a9094e12b430287c10f8e21542ba82b105560b8416e844d04a222240d0800703d613fc21780410fe515d61dc82cb115e0254114857509fd1fce4c289928aeb08c44e2433b90fa066400081ad10de2b2446c838b070a31a43d483910fc202042ba8759107e1ea41c889a706a60d541b78a0d07de0cec30a457586de0dac3f987a906a6) (ReplayFast.packedGroup 6 0x1f8c42b885510fa199c43c877912821e1410a825d0fba0cea10ac37113820dec09583fb0e561e5425987030fa220dc10a88988bcb21e42f287b11151179611586c30de9141e43c895d06561f142f289e1128106661958199007e0ce443c4199922621f41aa83530a06199c24f89570f960d1c4d3803f10f2066436186c104561a1c5068506833326c40cc872a93630d1c4d3832c83331a1c0cc45078822141a4aacac908bd241e06980d110fe13fc43e479586f61efa29fc879107e27a44d8853e8c6711743fc443390fa00fc21987948aab18cc2aa4795849e21e43d8895506721e044a04433849221d2037c06f0062086a01fc87d068221fa019c44307d5009e019817707e6009c10d803f00720b2a195c43d09290b1e224848285071004204822f120e1e52134c331045209a4141832b07e610ca03fc87700fe0b1a52fc9230e05153e2a7852c94bb0e3c1b846cf90ee2f8423286ce848b129c3cc408982be09140444a518c3605143094a4792be14121fec0a3094e0ff251cc40f0b6e0fa2135c1fd071609aa23cc56d03360c2a06bc44708f1035606b80d50585205e23087c50d0a126c26c45c783360b7e4378ac90b8d097e41f86270eda205c12f42d385be0b4a4e6c61106f627321fcc6950d060fe2512c84f0a661762507c86f15921f6a501c94111e51f6e56f85a114050f8e1f18ab088fb1f6c23e438d800a1c521c3c387071a2222450c86f088623a22accc6911422ad2096c7a9025902d612480b487fb15641fe40df93ea037c4f94839946e0a4a3ddc84f076e1eea336c7b71072207c336860e91430d1c43e40b5851a02d2303c87710d212343d68667089222842f642098412017c0c143cd879a1c221d7c3af0c0d17d621c844f0be928160cf81a10bdd280607380e509dd265e24087c5084924c611584110f71231e0f7866708e10af615e8aa3016e0ad453f88c7154912a61a384a888bf117c437430d84760c3247acb0910f1237e47a88de82c700440b1491f91ea24c2086c7a902190ca607483288c07180c43748f38fa6261a3e7c7cf10f91a361aa887c8bf709242fd43b588fe0ed22d4cacd10e50c6e2d4887c84a30c6c12844238d1a108a003c00710f1214e4298878801320a400448ad8d0a2a7238eca0110ed0eae1d5887285230a44512471b849e2812056c07f01591a7e14d81a5017201da108c2110c35192619988ac8497092c38d463f849a265a279c71d148d029e053869e891312244c544d5803a00640c7401f8046007c0c743f189e6135431f86490c0107ce1f881ef03e5194e3298876886f21f4124887484df10dc13748a1823a283a288c51113250de66218378906b20d441c888a9107228411746bb8fa229421bccbf10e16220c1bc450d90f221a4410833f12721aec28244978822125c2864705913e08ba1e6c8f30e090eae1e6891f075528d633384b307e21004221872a858f0b8c1634a2f80f624d2515c38114e5289603d8090940b08a413349df847a21d24e8c8430ba618624e6c15306e1005e00b801107c20ee416744f9819e038427c49b390e611fc4de49ab94fa16ec4c5499f82b615844394989868211bc43c48a9814e028c05288a8930f1ab447d497d90d21ec444f493191be0d9a496c21d0ca122be16f8223115d249e32d8770900b17bc4024915810e01c445740ed81da03bc0bc490188a208ba00ac093002923f609a851f02f9224e43986610cf6195234bc8730ee21a5a0dec14b037a08ba446c3b911190c56449870d0629076e0f781e509610156439850303ba06940ed404780aa011c16a416382c6259a435cad315de21aa0edc87303ca076a046c01f003202341f982d4855321bc3388a38854721a422487ad07e1048615182a8815b0b8c04681210159159e09a81ef0096159c0bb48df872a15a454c8a7d15aa0f1c46f886e91f310144108576816b0c2405a48ef8bba17d2473c463012e148246dc89912f921963b58a870ee62192420c841180123661ba83709187226425947bd849e1c1a222c869088a29a41f841438286186222fc3db08bd09be22985f484d321d413488d904dd1d6643b87210eb10c4618887bc91830fcc16248b590de21fc1a083bb877621e2449c8430e1e0c52443c49b11251f3e0b383708bcb129c4d943b58d0e1f3a195c283110d09ae19583b50bc901ce135807304cd22b61148266915702c432348938d0a2af2431c8790d6a22b2348c7a30d21214622586c8861b0c9c14a830c9057054c38a8182900b265c10d47fd8e321bb212ac25511a91f7e421861a815302a411547658e321f1429845fb849e1ea425643bb907e21e441085fa86d30eec1b4471389ae13cc2f446cf973a26ac5db8a190d462fe436386cf11811bee38c860a861b1ed418682fc8ddb1f1424d85e68dcb129c10646d998d20f5a362c33f045d128625184a113891aee43c851b101a18aa30ac4a70fbd09b6038808504d9181e1d988888bd3201c4048a6e8bab0ecc1b445a982a6249a2a5c83f161114c63d4848b894e1e72244c52f0b7629f223ac68506f90f4619382fc87232b245698afd10dd0e2657f89b8869b1dc4540432d900a2454400432981c214743034301977e268437788b4854f21a420084e309650a96434848915a1026e43487b70135098633389f484bb0e4443e4099813221f41c788748487))) (q (ReplayFast.packedGroup 6 0x21dc046818f14fa2a6454885970b32145419685e90e56137c09386090fb211f22d7c87307ea21d431f887c8a4f0b3c17cc22913890bde402887481b7036c07e8a09066221d2088ca9914f9036e4c585190b5e262c564805700da21bc569852702220e7406d887d068221e419c8877043608c419982930f5212b43da82f905ee0f4443a45af949e0cc443a436f94122034405872b09de18d41b743e586da05da1b7c9f504e90d7e21e823e85f721a443788770526178206dc2fb06de015c036886f13162b24569852704361464088839b07320e744d3835f10fa0dec1a3815710ea17bc06d42fb90f20d0443e42d3950626e42e38b0a81b721f419c804104620ccc53f83710b5e0a5c45288ab16160bec5048367129206d406d825d000a0b4c43a8a0d12820e3c27784ad0f620efa06dc0db083e2a441c7887481b7123c1e28925031e27d406f80db00fe04d43c983e48b5f099443a436f80ae01b4437898b15922b4c293821b0a320444199821d134e15b443e869310f2055c28385b910162034437833314fe242442b885506de093443a436f8b5e24a4504868709de09d4206874713ea11ac1b745b98b7221e441d86690f5e183a2dcc5b9139e212a2dcc69310f2015c1998a7f0b72201443a45b9901620342b68a090d0e126c2778275081a1cb41308a0a85a701c416945af866622942098875114e1a3c38945078a0e21e2293c1a503422524561451990de2b241c883670fb6066c585411180ae21cc58683670b8e262c07e8395141227cc08880548a1b269c1a3891689eb1a0c3cf44b180f6192a0aec723052a18120a2c14502ba1092242c1f103fa2222214c4f510f1108612e89c0876b21cc343848486fb2bb458141f38a4e1462061c68f06f9028e015826680b321f443f835506a6140c286887f06a60d54281886912ae127c343863500b200fc43c87b101461544202866b10420ed421485fc814721d443f835506a6255c50480fd0ad202dc281886911c627cc0b089ab15b2293c56a89fd12c21ec4210884b108e213c24f86870c6a00fc43c872b0016173c60889a700b206640ea81d3039e072c0518869109e1a1c31a88790e5621fc258822f10de155c28e887713260a1c1d240a3972a0d2c0f988690cda030c2f180a283e721dc143839f10de009c1d4833906d6264c3df80c3026a207c40e843d113207ca258c1c110de21a43d8887f10f2199c2ab833910ee030c143843d073e12c41d486fd0c210ed643a805910fe0d541a989570a0621a421088470fee212c01f887908de0ed40ea823d14ba0e021dac5510a661a1c2d585af0bbe16e435f895104560ed422d885511b510864d3887f068e14cc1a983550a0621a44ab849f0d0e18d401f88790e56200c12e887508422e5440b44218cbe269c43f83470a660d4c1aa850310d2255c24f86870c6a00fc43c872b1006097443a8a0901fa15a405b800b11c627cc0b089ab15b2173c4b08c1100b206640ea81d3039e072c33680c30466116c14e85e30bde14841b885a506f628cc56a89fd0696028c43b8617004d028e0518293084119b643c833910dd197e43f81cf0a660d4c1aa850310d200fc43c896100b207540e583b9053a030c19c886e81871ec42538781101e030a25dc8790eb223d2107c32505ba083a0e1c67b0cbd01be2a1873080cb112425d405990fa016405e80b909fe21fa02cc87500b22e5440b886910fe21f41a389a70fba1a1c24f8635007e21e412e879680b3127c01f89a70fba21e443e886910fe0d1c343863500b209743cb40598fba073c0e981d5007e066443e887f06a60d544b0850d10ea072c02c823d06e20e0202cc49f10d221e4608805910de0ce40be405990fa0d1c4d38687093e21a431a88790e56245c4278875141203f42b480b7001627cc471816113562b642e78a4f15aa27f41a58026807321543364027991221e4395887d068e313c1a9835518d212d44d38bf11886127c43783910aae26e443b8be112de1194143828b073e283c1d489930f2a04d41b8802700de019402c80390385205e41c887c8a1b21a424f84e1006621ba0a4c8690cce21e428f83ff1042143421e86ad029208aa362c84f1529155e43487ad10f2199c3ab8449113e20fc3958a1513261e544c24515902e21f2287c5050065052643487b110f20ffc2ab866b085614540a4850f054e1b1241cc23d1391205e1c7823d06351f7643e80c9018a13fc43f479791221d2e395832c8c2f21e4226886f0752185a381c34710fd181e43b886f10d220e4303440d8e5617a420642f38e4210820e2c6dd05e505f633387b10aa2147c20283ff11f21da421e88850d661852033c6c113b6071419e406580ca019c0be40338cce00ca292c4610d0a149230fc667114114a6117881508b2187a292c8170f8a0574441433b8a520cea287c5250a1d1bd611584a7140517f6442822f0a3623e22f2c5a50b3e1f420ccc19910dd15de3a589168333066443e45078c22243c31544338f3224bc3cb4199833221fc2ee85db0c9a127c1aa835312c2140c43487c50429091628f8576842b1ec41224199833221a405e80b910fa13fc43f4199893e199c483832b0332193c10a87250bf9085632786ec833321f443f835506a6255c1958503068e241c21989a7007e21e40ea849f042a1ec40cc421592ba141c2f287c50c86) (q (ReplayFast.packedGroup 6 0x5444378339113e199c486840710ee10f4253822b00ba1afc361822f048209a20a8c49b007600f44d3887d02be011445288690f62191c20489f3072a262c07686870682146453f8469010a0974413882906e20dec0b88aa3091e107c548858f02a2138c216871711a90546434887910de1efc33388371076230a080c873005a0a5c0ce898a81e721a424d84c90966199c43740ed90d21314259866710dd021643e834110f221a43d8834709361a1c2348085113e21ba042c9a70e560cb202eca5f0b11011602d8874806f057c022803710e900f601d800d00ae21d42f7887c807703cc080839513e627d407e8a0910de0174012839b07320e744d38a7f056a15b423f866710fa0d1c1a0835309fe21e41fa867f007608cc01a803d11422b9c18585610ee201b40428a7d15322a44044832d0e5621d428a82cb014e1ec4356840110ee0b0c380818506f603b2080c873034a13fc43e40f3931600ec1a9887c811308a454d8874810b21b4354872b0d7e0cb2036c5990afe2a44552811080bb21bc43e834106a613fc43c83f5046621cc19c84a6804b015c036802510fa0d0443c810110fa0094127815f00ba1b5443a405d804a262c28c802d0112010410e808510fa057c1a08879049e269c2b6886f0672054419c8a7f0ada1b6c25388751146016c02e8a91083e03ca0a8c8a51156127c3438a0910f221f4127821d14fe129c43a80f3083e2a441c7837104da0dec283880b101a29c413a89f5137a16a4282877f0b2e135a080c21b07ea21bc11988730672129a079c3c513ea26f43c2863681130874042887d0682269c2b6886f10d2199c43c83390111036e4a48ac915a5022604484a70dd20d7a044c8690f62123443c89bd0a0e215442b8087897228d2042c87d068221e4437833903a6057c0e6824f010a21f40af824f14fe010414b887d068221e41a3886f03a6066c0e483f9001a093c1cd839d134e15b423c872d10ea058c548841f091e21b4354872b000a141c044837b04ca0a7a042c869149e25e443a805b127610241af84a680e30f74474402d90e62c342e38366804b00941a3887c804b036c036821d07360e7402b89a714fe15b40128a0901fa262c28c8a4f0076003402080710336055423c81e50a0621bc34780870e5a00b414b887d0682022c548841f0112123a038c06d004a282407e898b0076146453f80db043a0e6c1ce887316160d9c079810100e2021443a852700ba09c41c7887c8203282407e898b020206d4437815110e6293c020839b073a269c2b681b30362060c43a8461109a149c4b389a5093e188c3e284750a4a1694579418382a228241188a7f059e0b54114818310e608744d3894f05c609d443b89f50b52157414985ae83071c5443e8183071e21d20c1c18300ba21d2080c2f710dd03ce548841f091e0f145518aa513ea03cc23f86870042021c1e489150fc503ce492818f10e608c41cd839d134e15b443e834110f2202c079856d0d8221bc19c832b13ad03ce026822910de0cb42bf85a88117259c43a408990f221b40c7872b009a141c114837b065a097414f403b87ea0b9c561402581b601b41cd839d00ae15b40ca808b033606941fa81550b8e0d9c58681c9004a021c185402580da255c10e802d06161a0c43789a710fa0d0443c802507020dec283872d09361cac093897d0f661ec402088a5020203ca012c86f067200ec1188089008a0104012886909da1ec417d848d0cce1c1c3b4808d06e21f34395822d04ba0cb412089588117065428c80db16160d9c045421f934e29fc494886913e621f41ca8341083e21e454885a91016164c2cc88008273149c43a40898c8e016c43a402d80da00a4016827302ee22041ae8137027604e4110835b043e02241ac408780e2021c16c408b80da0b9c118800d10e608741cd839d00ae269c2b6887500b6149c04581b3036206d4437887d068220140ab887910d21b5419c86eb079a0a4c43b894114fe020c046818f091e107c548838f10550f3631b85af0ee208a447d888c811721f402d830b10e6022c036849b15be0034341821d134e29fc1a0880502ae21e443486d5079a108c26f822908fa0cb426887c1100e198c2f988550b3627444a3447d90d221cc3418a7f065a202c492848f083e2a4423e840f0b2e18b437589468b5f18dc4934527849a21f226fc08b04ce01341c7818f152229b21e6ca7f04ba23541b8838106f60f3427c87110c5a249457f848f15d2107c5698a9115961664375447d90d20cb4405880d0a0a21cc24d879109be1cac3048af715fe2ba4569897d15950bde4a48ac915a50b9e33f82de84e70db443e419581b6262c1ca89f513e611f40ca827300da015c1ca89f3034a0bdc43e427390ea01b4437839b073a015c2b685a9136621f42af855d0682201443c8233007a1f143bd8526832b262c268806d00ae0e544f989290d1e14cc1cd839d14fe0ad42b6887310be2aa402a84791522186430981f50216081443782d515321884313884b14fa2a8c55284d5003e06542e582e704e61f04445447d80da262c1ca89f30b5e21f44c5839513e6036c23e863f10e911f61a0887913160e544fa847f00da015c347821d07360e744d38a7f056a15b410d83f50cfe21bc119803d13661aac396830b0cce0ce4041855f0ee229ac11488750cb61de4149885710aa) (ReplayFast.packedGroup 6 0x1124151811d12ea130c29f83e90352085c11788990d6a1db4555410997c20e444dc8337020325ec0458bb50896234406c40a38f6221bc333849f007e00c44d380ed10fe21f41a983550a06255c50489f311c628cc1ca856902c226ac1c8810101462a443e581090cce1f2c43c897d0e55042628381090d5207041964109820a29fc2a888ac820b2b2422f40a381da2a4415e800b10fe21f41a983550a0627cc1ca856912ae2824471816113562b642e78a3315aa27f40cc803f10f200c44b0839113720cdc5d48c1118d232244d38bf112f6022c5da88d10d8e0364051883f10dd04060768a91057a002c43f887d06a60d5428189f3072a15a44ab8a0911c605844d58ad90b9e28cc56a89fd093e066401f8879006225841c889b9066e2ea46088c691912269c25a8c4f18862fc40ea81cb020221f41bd80ed152221fc1a983550a0627cc1ca856912ae28244718161135628cc01f8879072201643e087c7134e075411e83710212208440e881f14fe04145518aa50b8a10bc4458847148104065ca882112de022c09c8b9512de2ed453f89f30202155c43741398d9e155c437410199122f8422580d917922ef45df89f704fa13e4492886f02021552084c0ed15220af4005887f10fa0d4c1aa850313e60e542b489571412238c0b089ab15b2173c5198ad513fa0e444dc833712f6022c13d887f10fa0d4c1aa896112ae2ea40768a91057a140c4f983950ad22824471816113562b645198ad513fa127c0cc803f10f200c41c889b912f62ed45e48c1118d232244d38bf103aa072c363882101b2155c43740d998860362082c8e312a9040656483da81db03b443740f390d2209433182a681db03b453f82b5016e21fc43e835306aa140c4f9839513162b644ab8a4f15aa27f400585cf12c230441c78c89134e00fc43c8031096a313c621819917e207540e981cb039e127c2ab887717c211941c889b9066e31a428a8b9512de0a2c0138a0e81db21f401f887908de21fc4d38059093e0d4c1aa850310d219ac49c84c307fa21bc2e98148804f21fc1dc849f0eae25f401340db8772036a06fc3930ba9036e143853681b321dc5f0846508f5028e01f88790d6e18444f48059093e140c43480a30f821f1c33140a390d221e43db86b70e7a0a9c3f5822e806301641998199044e0d841b189ad10fe028c1a8803081470d3c43f40318666086c01880a281ab005c33f40c783ce0e0c1e540b1850e086c1fa8a2e81171a8c5d48bb480db210c036888a810b2b244354083909a2b94294405d87e60cc402e406d908e151a02ec533122201b423182d500ba0b5a036c619144a189404683c880bb08a43dd40578f822742022c2871296178201ec21b07c2256a00bc331012e089400b403b872a107a01bc667089220fc194402d891a2912015ca7f056a262c03686aa804b23ac19a401d90ee0a4c2f04003807600941cc839d134e29fc2b68003141203f44c58519005a293c343849b008221bc00e84790f8a21f41a3834102be21e409c802b141203f453f825d10ea0e3c548841f078a123c4fa8aa515ba15e42d4402b86e20dec0178875006e021420f8a9112ce035450f827513ea037c058401d90de000c50480fd131600b43438519007600941cc839d0ada00740cd81d30e5a00ac008800d02aa21f41b68a4f0082282407e89a714fe0d041bd802f0d52123c20f808b152100ae0228a4f002200340aa80411266282407e823114fe0a5c0c08a91083e123c354800510fa0d0443c833900790076437803b0006282407e898b0a32293c020802d093629fc118800d004a0e6c1cc839d00ae269c2b68b0b10fa0d9c1a0815f10f20ce406381b5005621e419c849b149e00140418333003a0a4c01b857509220dc2015c045007a0dac1bf838106ea0dec017892514e2123c13a841f13ea2a4433389b30f6200ac41f8293006e1adc22486b910a618043bf805c8057057c0208877058a0b8c17082dd03ee06cc415802b0115031e50480fd1316036a058c0d9058502161e2848f13ea1f8c354405d82e6083201ec37114fe000443b82c504a20b8c17082dd031e123c20f803d152101162938874807b061c1c340018526000201bc879107e1a1c5048a7f06f61adc283895f06de13bc0a2846b04ea0984300401d804600744608876805f21e4359880b0a0d000e01d8037019221cc058887d068221e443481050212127c0088057018e08c41cd839d0ada1ec443783391366000c26887c50ef60b3c3fc82f88007000c4a0832b0915000e01d8037016221a40228401019221cc4f983951316146443e834110f200bc0848105068e000c43787570e5615b433383390f6200c4008839b073a015c16782d5010608a401e843d0eb2120c04683f3031e0904247821f0a0900f61a08879068e00ec11889a704561ab4196803d0a0d011601d8037019202c443988690f6203cc437803b006e03244398687093e02c443487b101da11a44d3887d068221e40088057018e00bc01882310672227c333872b080e10f4253822b0f3a1ab40df8507007a0212001c9f3072a21a4439839b073a269c53f856d00061354247841f152221bc3ab85a90e5616642c986ba807b0dec3cd4037807600f40228101073a00ec022803d04621a1c24d887d0682057c43c80370c8e229443487b1081221d407680f308d2))))) (q (q (q (ReplayFast.packedGroup 6 0x129c13443638ec616f425e436190e6157c51142a98d6e1ea4384428f890e263a02ec6830c2501664378449107e0aa2015cae90711007602c887f10ea21f41b08a9106c629fc15a8a9906d60d7c53e89e314122a8c55284d5003e2174436803b0c7e27d409c868710fa268c2e985330dd600ac2ae818706aa21e4041801d051e01721b5c05906c22a4458583451592028a1b3c33900390d8e02c852286c321d428a40fd81fa29f44f188c9157502ee05d84fe86bf0a7c54c89e301b229fc55d40a38af6028a161c32b065a173c14582c282c30a7c0b0435d979628621adcbcb14350d665e586c6811725ec045435192f62eda1a7c96f01150d264b78bb6857b0af456b4345857a2b62005c2bd001502de05b8ad6865b02dc56c432b816e002a13ac2750a890ca613a8548863f09d456a4317872a14ba17dc3950ad103f607e852e82fb05f4434414182820fc2082c10510f9072e2ed81ca83ab080c0ea42e1892624c216fc8df08bd09ce27f887e844b089443b421f843e21ca0c9c249032509c6124887c83671f540d9415582aa21f20c3c34110f902263618088805b00b44394033806621a208cc83b1235029605283fc821f0f4c43e410b88261a5408784d6818f1a54231810b09b901c60c3886880d70c5c063405980b2009c43a405985c20794024806b0c82193c321887f10fa0164038887d047a21d2038c9c1082e269c1a0825d069200bc43c811900e208ba02cc87d05c22a4415e887f14fe0ad454c827301fa28244ee827100b221fc07e887d141227741aa8353041621d44c0869f1009016653e8ad900b20b7c1d3427380d621f40ad81e5120a04d453f82e115220af4024864d0c9e190c43f898b083e09cc56c8ac910d60cdc1d382d305be0e444ee83c513ea04e44ef89c1134e0d541a0835304ba14b443c8365003a104c42d862e85f30cac37a42e18a2a21d2035c06b0a2a21d2035c06b13ea0e542b480b715222a644d5827315b20b8458589b715062b2443542e180d627d41ca8569016e2a4454c89ab15b209cc564886b074e0b7c1c882e110fe277443e42e194120efc4a78a0113020be4170848e85f319942a8888685c329fc20f406b80d6123433385d309e901ae43f8a1310fa123443a802705c2282407e898b02b60d1c11e804903ca142c53f83810ba61a141a2879b068221e447882f9033614241dc81e10b5601ac0fe81b7039600740aa8251050e0b9a17cc2b5016e2b64139828b05be0e9a17bc9410dd90b9e13c82ca85c3056c11e83810086174c342879b06820d4c27f8879160202fc1fa810b0b5608e40e5801c848b15444428244858f1b6c39288f28147173c051410983ca0422161ca83136d028e05189b6853f03f42b4428b95be16841be427d88c613a44cb427380162b642e7427195be002c34d85cf0b422b2c56b426d8f6e0fec0ed41e987b607a2134c7b1091a10ca082c3810209099e44588430cb9099620783e884c31b9c37984ac845b21cc3b885a8844b20fc51d42218f8a12b210fc49b0769086e1a3887e842f183448485cc8387174c33081c28417174c342872c83ef1fac0d641f5929621fa0f6c87f052a0e7a0eac22b0a26153a0e9c00f002613fc43f41cf943a2ea42c140df8416037a0e6c31f03da25920e5c55d135107263e280c282bf1b544c5402982be00a41f241c18d66195c3b782e510ed06d6356822a8367203428841b1804e0f420d4c86908860ffa0cec869091a24320cac7ef0cf1061e44d84b6830721a4272866f058d060643c85170e8505ce3a6857682e330043b58c0282c72ea443a808b0d7a290c4b741518d0e215c424815082ab0e1446c415190521f220a2c877028a15d2079c0f314fe19c44374149843617bc0208162828b087427841398dba1e02079c0f310fd03b643a822501d904260ad846681e712240798874820b055c1b840f390fa0d4c1ca89f310fa03f4504863f10de199c43980b307ea10ea076c24704cd036654885bb0221028e4358a8280b32b24435403f83ea15aa018ca330a91009e43f80d910fe21f41a98355004e1eb405188270a0601643e087c7134e00fc43c81d50396127c01c80f301da21e435b890b006210aa076c55710dd036643480bd017213fc43e403189ca20d2013c0ed15220af4005887f10fa0d4c1aa850313e60e542b489571412238c0b089ab15b2173c5198ad513fa25845d48c1118d23224018819917e200fc5f0839113720cdc06c803f03322fc40188c8918d221fc43e835306aa2584608895701da2a4415e850313e60e542b48a0911c605844d58ad914662b544fe83911372002c2e783370202028c12e887903aa074c0e581cf093e09ec5ca886f0672283c0be802681b3041435e8b95089625bc56280d8820b21f4051825d047a2702080cbe117520402051c0ed15220af4005887f10fa0d4c1aa850313e60e542b489571412238c0b089ab15b2173c5198ad513fa01644b08ba90d0e30446348c89134e00c40cc8bf1007e127c051864f0c8221543bb877b0212016443f887d06a60d5405186410c9e03b4281849f020a21bc15184c3119d041643f887d06a60d5402c80a30efe19340768a910a0627cc1ca856912ae28244718161135628cc4d38333033200fc24f887707221e044378a0f029229fc08284d5003e036a084c1090f821f1c43c873d10de) (q (ReplayFast.packedGroup 6 0x2e543f944df8f5e046226cc94f0371135e23183f288a7114c21c88ee899b0cb404282d287e70a1c1f982ca8997189439d447b92d23224368445f94ce08ba204cc1104a5046e43e823d08f502be27f8355015e01f44814115803e04ba041c0750b622a32012c46518d23224012403990fa00e40418875020f0e3c0a980738d6e1ea403940ed8e320e3c3e281870bf6117a041c86910ea045401c815303f216342e98a6701da041c2e9808281db126c34288bf01da269c08d83b90f521adc41f84470e7e115445b86510e4605ac2cb85710ef6248426c411b86821cac11780dd082203ba08bc03b14c903b643a83b9071e1ea42098287089a0ce420882b1056e0a4c11584a7138a03b4256833310cd045601c86b710ea0e3c0a987a900e600e441886b7107e269c4af820b117e1cac1178181082203ba039c11b022a01cc28a86fe80e714543de89d88073103c20484cb022e3044083858d10ea21a443b835306aa124450489a702a607e41dc8287070627ac64489f505f62b2405b8b0b175221d4621887708ca2fc45f084b5189e0cac2d085d300e6299c01c886b15a6028c53f8a8318d214540808b95131a0cd413a8a011341132e2078107134e12f425fc49b067210442f289410456272c2fa872a80731994410851f0071020e2c68a670b3e16942d180828813103c43b8287081220844d38341037910265508bf113ea0bec19585a115be1a6c08b810714fe0c5c196828b0682310c4d38877050e11945d488750ba630445f0820b0d0a06f4491851507c62e544fb834b0d7a112c36486a110ea14545ca8c6910ee11945d485a115be2f846448ab512d230245fc8aaf13a60e245748ac915a50e9e00a88048177092405d83d085071ccc08c842e837b082c2e98685081103b643a8249064e0f440e980ed0f69045e4348877051a21d4124838f0612104c19383d101da1a343da41078e0621f2081c6610cf6188432e4073862e148c53f406f907e1adc3f587a90e32114430587388073264c10381bc800b00141a3887c806b00141a3887c800b123443f803510ea21f41c7807304161edc08b818710f21adc41f872b000a092422f400580e6082c01a87b7022e21d443e88b50b46174c0a9818710f200dc11780050e56037428a838f0892199c1798039094e01bc1bd881d13b2015c4d3835507ce1e7407785ef026a026c081889d042e1a7c38a40ef85260e9a06ec8790faa0602039c875006a1edc2248667082621f445a8153071e12fc0838327049220bc4ec807310f2269c01786b7107e257c508828301ba03bc1e8829510fd041e26581070f01132e01a84c30b1a1edc08b85a3099a21e401c883f0d6e199c2ed85dd1396129c14987310d4e24dc2a9895f000e08bc42b84ca899b21fc43a887d02a612fc0fc85a30cce165c2e644cb8ec217420fcc1f903ca009c0cd81e08987061c43f44bf806a1edc2f682a510ea21f41c781170892199c39e84c3097e19f443f818710f21adc41f872b0e6227340c0809b0bf500d601a887e896f18dc4e2414386121ed412483d08067174c3128143006501e65568384806b174c24689a710ea21f401a85a3071e054c3d883410a2a21e433384b7103a248c40f89d906aa093c12485ef00f2015c3cc85970b9a08cc43c820b10ee0a1c0d2864f07c6281c2d2841113e21d2a25bc03510fa082c1a0840f0965015e3e3805687c708bc54a83e312bd12ce01788790e561efc40a822f121e14ac2c6854c88131efc017817b8d8a0e0a01ac8750b46199c01a80270b2e173201ac87510fa168c33380350b2e173203cc4b3124612da01ac877050e1ec41c78153068221e41dc86670336269c1c18509054e1f2c262872b06f6208449189d90cb2257c1aa85ef026a08bc265800500f200d438a840902f5015e26680568993073c5f2437595320dd2262c02f108a110c3df43dd81ce0f7225ec6db0e4a261a25bc11b12d901be43c87b1096608bc359806f005d12ce08d89f88333066c0cc85088927215442b87b1091a021a248c291100911ee23d887c891f16841c443e3909e0e0a07fca3701fe0f8a245ca7506b5122643c86b70a950fb61f689a712bd11d653a8a5913ee11d2182c3050476260a243c25b06b90f265ce83c889072994556447d85ae1d2a23dc38f063511d628081aa87930d441e440658f6e0192106c16b041911be1a0887c88d707d43ce829510fd045e08b811500c90cbe197853688d31b2c60486a112d21562230c9a71001117e4d389cc885b2c340138b0a88570d7c20fca91141221a44f988e311ee0f3220bc341068e295443c43fd8b6e16121aecaaf11960d721fdc59d17e22fd21f8c8730936288a1f2c28b159621aa1a4cb9d06910196333806485af187c43742d185a2237416b43dd8a1e21a201ac869010200d4463840687b72e7c1e043d3865229844a78980879b29945528aa314121a2c1c3427784ee21d21dec3c506b1036618b80d914fd089e11383bd066226ea1afca9106bd0f261ae83c597522ec21dfc34110fd0e9e25383958d4e08aa1c9c1ef0cca11c20ebc6950d0e075a1c8c3b9052a0b52029c16f00a50e1e53288bb063d0c4e26e87e706250c5e18b8a7d13c6232401d438590de26342d0438387520e7a1beca0911c623da1baca7d03190dbe3e087a50f410dae530818c80c728ac031890484d3) (ReplayFast.packedGroup 6 0x69449a80930102047a05dc38f10e902be3958506810b21dc11382a2804b148c43e887f068e009443a8514804b009443a405790aa137a012c87d0256015c43b80bb01ae304434285a117c22c2c5ca8a7f056a0cac43f8ac9016e173c20e80af141203f44358a83069e112c56983b9050e023c06f849b07d621e401a84b51886313c6448bf11752274c6348025048e06e4042889713e903ee1bf8250815f0ee41438921002e061405740d790fe0a1c0e98353028502ee43f805710ee0a1c095887d172a0fac5f08b0b0416174c34282e318d202ec6088a7f056a0cac2d08adf0d3610746448ba90d7a112c1238aaf13a62a0c1458ac9016d02ee143824b061202ea057c38f02a6124409f8208810b0e3c43f83b9050e054c0c68a7f07922abc00181b504fe006c0108277073e062c538813d05820824504405790ea015c28a4035806a0212039c9a712bd015e43a887f00ae0ee43d483eb10f21adc41f887d02a60e3c039824f0db61b744ec848909761104390867d050e29da039c87d071e015c3d483eb10f21adc41f81530ba603ec42b8855134e001c06b83eb10f21adc41f887d00ae21fc1dc80fb134e257c0038355117e1a142e987a902a604ac1268a0506da17bc1f0839f012a0b2c15888b700e60ee404a82cb0f5222dc42a88570f821dec3588653045e1dcc1a1888b0b86040a039c5fb0e3e04944d3885510ae174c43e838f093621e441f8153140e06040ba863b0e5617a4057807309b50496115849b10f21dc4524843505c1035e20489cd0c4a115440484eb01ae174433085ac81f7174c43f83b90f52126c43c86b7025621f426f88930ade0e740ae812501f20f743e3828301ba275411880fb025a1c1c27f881d062a025444583c505a9049643e838f10f21adc41f81530496092405d840909fe0c2445b80950721015e43a88bf07d621e435b883f10fa054c1c78057049e1b6c36e89d911e9015e43e838f117e1a1410587a907d6054c43f8409049209341a6885710aa04cc4d3835509fe0f8443c86b7107e001c34285d30f52126c43e8153025614cc092871f00ae1e7442787c10fbd015e34287a909361c7c053879d04520224199805704be0b3a092c879067222fc2e9820b09361dc41168ae7010a08ac3dc8a4902490d3645f849b12a61c7c1a64435842e04962b3812484bf118c0cf41338ba61ea443c86b7107e0dec09982a910a6114439c822f0e621c3c38680fb042e1984445884704bd102643c86b7107e2764076885312010fae43e834110fd0e1e43c883f13d21cac39a43358d6a14f2095c12b10e9089e434887708921ec443c83eb044a05ac39541b5959201e2095c86910fa04ac246869310f20ce40be8514825721a4333887f036a145443e8153030e21e424983eb08ca0ce425a8c43172a123401a8c6913e60bec53f8317065a32241c7832b16162fc42d086eb0a661a0c2cc858114ce0cd42cc853310fe21a4333818707d60a1c0958227111a08a4230412b8662017c43e815310fe061c43c858114ce1664341853310d2199c28a83eb067227cc17d832b065a173c5ca841d0f620e3c246828b00662a0c1a7840917c2112c095887d0492304443f8515172a061c6448ac915a616fc1e4811a825703b44d189d9045e269c095871b10010cd65048897128a238c4be89a108120e1c280822f17c2313c076824918222ea419a440990d21ec4224883f01361adc08e84a90aa506d6434848d137a174a052c869091a0ffc3d880a5087a06d430a43eb90f221a443b85e10892037404d42418d0a0a1c2e9887d02a60e3c12489d901da269c0de8815045e0e6c30c824109ad0f763e087a50f310396434847f01ca0f72169cbf105a50f1642387730d390e76199832701f10b8e083801b134206e454a842705c60a16427891884770c9c11d828485a71c2c10f8bf884ab2fc436686c917f211945ef83c8843f0f141ad41a18a6a05c40d041ab95be296453a84750356039426c41a18b7a19da047c08f05c60b2a08fc3eb09d2047a0cfc9d109a613720b4c20b1341008e574831f022a2992010c023004209da083c0cf01c2268200dc0e701d2268200cc019003609da042c87f007321f401c80850342041c0b484fe820f21f4042803910ea28141c7819f034215b4434846d13b2269c1ce835309fe041c43b8143081e304401c80850ada066c12a8665043d095601c808503362c2c4fa82fb06562b2405b85cf10ea14545ca841d034221f44348a050ada0e3c23689d908e6269c27f81071912057c43582d3020212f425f410784620e3c209883f04961adc08387bf0852126c28b8293086a27143248530848f310c5f88465156d046e6218bf108ca2fe42344085807215b4185808481db276423689a7005d0216207808508ee082c43e8875071e054c01c8413023621f41c780ed172a27d417d832b15be168434d8247049a0fd4585841d159202dc1458a830492304464485230201046e4ec846d134e12ca080cbf118d2000c0c3810081db21f411e825506e1021623b820b096a313c43e8875071e27d417d832b15be168434d8c69007220fc08d88b509862e5453f80031886322435b8107062e2e74395832d099a02141a880ed17520cdc1a78bf11762269c1de89cd12be09244d084088a030d1c43e43c1972a1bc41e0835a89f318ec31c87a089cb))) (q (ReplayFast.packedGroup 6 0x1a41468249149a26cc1b085dd13961cc4356812110f21bd2090c7b1064e0ee4090889f07060dec395895f1326019411785eb0d7e101c08d86e90dde164432d81c10efa239c1c842d585fe0b12169c2c712821bd44e58632859b0e841d8839e858b12142b5888885830c1c0f383ca851f21a444f8a30824321a43d883b9113e0e0c3df406990de21a443e8877051a09244188a130f6212044be815b02aa01a44348a130d1e0a345508533064e20c443c82490ba622b407281b10e56269c13f884f073e0e0c090879504520a0a034c9a706aa0d4c4b088c707a201a43e582ff060e0ebc1cf838304ed00b6439868300590a0e032811a84ff2a544ce80ec84ef0e843df8889071627620dac34f036902ae055871f0e5d09d623286ca84c322cc43b425f9052108a0b3c83d0262059a12cc87d02b600fc0aa83ae83b30a9c39e84af1342076212acbdf10ee12d462784af134205cc5578ba913a5094e2d9851b0aa223e2128c86911c628244f98ad3008a10aa0b3c3c302cd092e43989570831091e1408160810b118c042422d864608b2122c9d302e900665fa801914b505d643b8be108ca05d2120c0b7027908b617f82fc844f115c21242218b92295a10fcadf03f327cc0fc8868842f27cc1be88688413090c1de827b1189059e62781668403008400d892483f32824471803083b32abc0b941cb83422a920deca6111760ca206cc2fb01b1059615e828a829f0014439814f10fa06cc020816510e90606395818083670d4c1aa81b310e506d622585bf079205ca0d9c50303b1059605e824d02c9067e340865c833b01dc4c6419987460e7a0c5c343045d059e4f684b502cd058612d8b9d04aa2ec43508a750dae0b4c0b041678dae059a002c00510f202fc43e4185831a0442083cbf5020e296a022c18d008905d63648aaf0d4220f436b8969105905ce364883d0d4211ea0b3c12b18c2059c1d64161825625a40b083ac82cf0f5c08f41619286047a0aecbfb1815054e5fc86cc82932fe4605413f86561a6a005c00b0d3504f619585ce8267002c2e7412b9912156a092cc8904b1047e64484308237269c20b41038cca0912080c00d1205038e3af836281af0e2c1b440bf868221fa05dc687039502be02883c6814b085c4394053849a014a042c721051d01de028827480df06cc43c4065933e1e6a02fc48710e9014618b831e800b001443e404582c229f2002c025008a01444d3800510ea1adc41f8249071e054c4ec84cf0a2e13cc28a84a700dd01461a0887e808b21fc1a9800506aa21dc146814310e9001643e802506720b1c43f88a3008a0664002836105ed001601282c70672228c43f805710ae00140c383470f8a1a1c02885210e26117425387b9134e05cc11082610dee141a028c02510ea01141638339114621fc31f835306aa13fc24882330eca21da022c025058e0ce4451887f0376106c514884d0ee208ac22c8a49045e1cac360850c80732efc08386e10dbe02ba002c87f000a00e2015cadf0b4200aa01ac8690f5a0672012c87d004a0d1c43f4025804a21d428a402590fe174c022887d068221e401a8989014a1a1443e8341077621dc14388790a3e199443a849b004a21f41a983550a06059c1a08879006a269c0fc814900be00340d280bf01090116022851510e90116342887f008a014443a805f90fa0d0443c883f10ee0a1c48783a9004a0d4c1aa850300ae126c0b38035134e07e40a4820b001a069411c8b01017e0e0c3488463018e0b343e3819f0bd20b1440e894c80a321d4012804503ca21f443f835306aa140c1a0887900ae1a1424d8a7f0ba616840b380351912269c1c781f90292082c00682330536069403b8b01017e06e4504805101c2038c02f84e30802019406384b110ed017e27789f50176198431e8641140e2664253822b0d5a31a45d4805f132610a44ec824907ba275421788770f8e1a4205dc0e101c613bc504820b053601dc0dc86850ba6168463480851752017a042c87900ae264c03e88070c96118c3d187c7033d017e15a832b15be1a6c5ca80fd065a0a2c1a5831f15d20e241a789d3048608cc43c84b51886313c5f88517094e2b241948ab9173a09545d88a7504a6087c6088bf904920de43d4840880a321e439587bf13261e5449188fd071a0f8a022c87510fa21fc1a08879017620fc1d48a7f056a0cac4f98317065a173c5ca886911c6017c504831f13fa0d2c24d866712fa021402287570b422b2413a838918d22f845ca834f089621f41c786850ba621fc1a08c89134e00940b38ba913a6035c012802710fa21fc1a9834106aa32240b3819b034a0fd408085ef00a2090460840d7889a0b8c0de8aaf13b2091c1248c10817721d453f82b5065627cc18b832d0b9e2e5443488e310fe017c504831f13fa0d2c2d080250cce269c43e834110f21d5c24d897d0e56264c564827507120d3c0b387bf0a3a02ec4ec822f1342145c0428355191209242f78c110466035c15280ee81af2f84225811b155e2ea44e9405f90fa0d0443c8025093621a433385d301ae243c43a887d06a600941aa8957068221e43ab849b12fa1cac43480450cce174c4d38167071e14cc02f89d901da18ac40a86ad0ce610f409c84f681af0d4c1aa8957068221e4434804512fa269c0b384c50176276443a805f840221a4198805f0bde) (q (ReplayFast.packedGroup 6 0xa82027cbf108ca0bd201cc9f315a6094451f80d8804300e4437804f054a21a4034806f015600841dc88e4815700e443c86b710de20fc034804f054a21a433387b7089208fc24689a7067210044de895f0bba02ac43482a50e3e28f2055c44501de08ba037c48d137a28f42ee80aa80d3271c01c886f009e01bc01c887910de013c152886900d20082037c869054a11243db8667091a047411f88790d6e20fc19c89370526269c37484450f7d01a61dc829503da09c40d882b706cd013e027886900721edc43784490e3212044be89c710f220fc35b83ed12d5013e43e886f0072008443989c710f221a43db815b090201a44d18c11161a2e544f982fb0fae29fc18b832d027a107435b883f009e310c6348bf1134e0d541a9895f000e27945048945079a25f445f868f13fa2ea454189d3069e034c548806f0306045c3e380f3050e037a079c3b9073e2c345ca89f305f621bc3eb8a7f062e0cb409e841d069e274c4be886911c612d46278bf10f8e037c0cc82b10742023c45782cb031e06dc48f80d701e5045e43c821511220602079c209048d037e25a8c4f10d21edc2248b9517be089422581d904aa19d42e8406f917e20fc434887302b612042248467118e01ba069c8bf107e21cc434844911ae07bc037c10d054614ec282851701dd01a643989c710f221f41dc843703da0a540e9835312c201a415b83d0804301bc4e38878803729d400d89f310d206ac53a8021124903465108a1f129e13ec4c0406f80de21bc550406f807221bc06980d110d201bc1528339126e0a4c253831c80df21a4437803910fa034406987d7182229fc3db89a3005a271c621815b096a313c6348b9515be27cc17d85a1027e0c5c19683e5069620fc2248b0d15060d3c0378859159207bc13681db15a614ec2df8517173a24dc1a883bd0dc6037a037cb9515be27cc17d85a1027e1f5c53f8317065a0f941a58a83069e310c43484b518221adc41f87b7128a0f344be85bf00de2ea45ce89d3077a269c0b0895f0601037e5d4816081a721a424040d190fa00e44378869005a271c034809b90de21a424087d7052a0c9c35b87b70892026c15c806e8137056c12489d906aa0d4c04c896105660bf2037c8bf0d6e20fc2a1873109121efc28380a70fe226ba034c15b10de20fc43484490bc20d541a98961118e14ec28b809a807321f4079887710fa00e410d8c4f10d201a43d88c1117c221bc5ca89f305f612d40688b0d090201bc5f8828713d60ee45648c43011e0d541a980b70482279420e825113fa2ea4541834f13a6112c06f8c6902ea1b8c06981b881bf21dc037828700720ee4047886910fa03441aa835313ca01a424087b10f3222bc0c78be1161a2e544f982fb1592090420e80b704a227f4541834f089627ac621821b08ca2fc425a8c4f1822045c43b887d0072086c03480d110e6056c5f08b0d172a27cc17d806f1592090420e80b706aa0d4c4f2825113fa2a0c1a7844b1752274c14383b9033227ac62182cd17e2013c25a8c4f1822037c1408c6902e9045e548821700f20f24634817281e727ac43c40d389c201c2037c869007201a443e80d1090221dc10d87b108661b744e382870772269c1c1835506a627943e285e712821d443a7806f084a019c28240d193e621bc4348069091a21dc43e803904360ce40be8a7f062e03445648ad318222fc414389eb18860ee40478025152200ec17d832d10d62e5409e834b159231a425a8c4f17c22e542d082d7037226045568389069e112c0ba8ba913a5034619c8869091a199c3d882690bba10f439388ef04de04742f387550ea61cac286403990fa0464434806909022ea4347886f12fa2b7c4f982fb0b4204fc5ca80d1161a107443e887318222f8443b815b138e310c06986dd0db611dc6348203189e0c2c39684b517e20a1c01c86dd0db6080c396824f071e276407689a702f61efa01cc0d9065a0f94541834f13a6112c0ba803906ae21fa069c86910ee21f403480d110e621bc4e38c4302b61ec42408ba912fa238c56f89f305f6168409f8b95161a10746088be108662fc42328703189e12d463480d315be27cc17d85a1027e2c3420e886903de03cc3388859065a0f9453f8945079a2a0c0da40d38f961cac08b8703189e21dc2328adf05f6168409f8b0d083a2f840698873106603240628a8c81a72824022832d07ca2a0c1a789d3089605d40b989a1079207cc06985be822f2a4406c832d07ca2a0c1a789d3089605d40b98021003626841e4892503e616fc53f8116823320c443c40d394fe0142068c86f10d201a424687b110fa0344127824d0b0e21a42468667157e14cc3d889c710f20464341897d01ca097c4d383dd0e5609cc11987710d5a06fc283811b0a1a20742bf88471132099a068c87d10de21a4034848d0cce2afc4cf84770a66174c27a89c710f212d46278b9515be27cc17d85a1027e29fc18b832d07ca0d2c6218c690d0630445f08877154225f40728bf10e562ea414389a704fe213c1c188231592268456986bd0056112c12240bb82aa0b12034c06910fa092443b828d059a02ec439826b02b6013c0aa812105fe0c8417e80d101a613fa090c88909fa0b0205dc87710fa0a3403482cd049202ec135815b004e05541dc81b103320b5205dc86f10d202ec072887d10ee1234333883110f2) (ReplayFast.packedGroup 6 0xf245048bf1189e02ac0b98bf518222f94193878f0f161e0c5ca8b9d10de00942ae855f0d0e21a423f8a910c6e1dc44e287310d4a08a4039801b07aa15f4533402b805621bc010887f03362a82015c87f068221fc01088690f62066c0d181a50bde14cc01589a706a613fc4ab805b09da21e443780210ada21a4240897d0d1e02a403888471096130430e8815005e207c40e88988057056c43f8021034606942f78477189e31a443c8877096a066c2998c43050e11945f88b9513e60bec564824110de02dc145834b0b422b7c5f0856d10d20944240897d0d1e00ac574872d069e1cac22586c9134e0e6c27f827f0462211c42580bb04ba0e3c08d81f904522ae45ce83c9015605cc5fa8c1117ca0c9c02681b9103502ee43c868f0e5a1cac24089d901da1efc2838815045e20ec356861914ce116c2de822b0f82139c503857d09b502a6434848100e2130426385d881372fc4232883c80f3208435685408043008443f404593e60114434406785f60c5c196805113fa2a0c1e48aaf0402247a022c0f301a201e200dcba91762006a01cc44309c2204a010c021068221f2010c86f004221e428e8039101a026c01989a7132500ce14383a9074a113442785d30d061fa2010c021068221f2010c03310f221bc01c886900422424034403390ea2e544f982fb10de00e401280d9065a04f4010804510f221f41a3809b050e01bc1a584651522242419c817d14fe00ec25a8c4f17e2310c6348c1100660ee422682cd011e0e8c564835515a6019c44680971242088c15882af05ba063c5f08aad091e0d3c2258173079201e4585842d03f6056c4b980d70bde02ea033cb9513e60bec01280d9065a04f41a58a91182221a450488e301ca01dc4d0898105be123c5ce834f06a20ef45d48160806721bc01c8021008a21f41a3890918d2215c42a89a7004a1a0c01989a1172a27cc17d80d9065a04f443c809b050e01bc1a58465096a313c5f88c431822019c0158ac915a5019e033834f17c2112c0b98aaf1752274a033c683006621e404d88690f62019c19c866708920a9441f86b7121a17b4149811d000e184437484ad13ce08bc10982e513b60a144e8409b90d221dc1528366808b21f41a08044810f21a406780e713f501ce072870480d30ce409c82d280cf021c434404590f221bc01c802110d20ce43d8848d0cce0394153822f0f1e1e2c09c8637015100e643e834110fa00e443980451552032406284fe808b21bc550887910d221bc43e8347096a313c439815b00722164034846517e22c345ca89f305f62b24120841d016e0a2c541834f188607bc3d8848112fa1f2c395804501b22b4c2df8b9d06a20ef4634807310de21f4434887910e6056c01c885900d212044be81ef0f621f2c0f3806710e901ce608817307922f8441f810d05461adc45f80dd0e6203bc5234067819a0a1c124822d0492056c0aa828d106200fc12c839f0706269c13b404590e621f401c88330192031427f4039938e21e4437803910fa0d1c4d387c510d212043d8868f0186213447880670b16299c147403990d2238c504887d161a21bc4f98039182231a41a38c4f00e60a1c02283b9089a2b24128809b161a2e544f982fb00e621f40228ac90482107405b825113fa2a0c1a7828707720e94434886f10f20d1c4d384b5189e31a401c8c11188612044be87b1031a23840f787cb0e561efc4c988210a3a29fc4d0894500f22e741a883bd1752058204dca91042e03cc43a808f172a27cc17d8241083a02dc12889fd15060d3c2328879096a2fc462188690902238c5048b9d06a20ef40b983c907822f841dd82b114fe0b2c0f484631302063c27088af08490116039846510f221a4437887d068e12d46278c69007230445f88c4311c628245868b9513e60bec56f85a1027e10740698b0d172a21bc2d089f305f62b7c09f841d00e6119443c886910fa0d1c25a8c4f18d200e46088bf11886238c5048045065a01bc541834f013616fc5ce8351077a05cc4378b0d10d228244f988e3008a0bec196806f1506168456f8b95173a0f241a88be107820eec1448a7f15920ca2069ca9101b2107c10b832d00de16fc5418b9d069e0d441de817307820a2456481bc81372b24569407390f221a4437887d068e12d46278c69007230445f88c43090225f44718a09161a2e544f982fb10ee2f7c1dd86b7107e29fc18b8051065a27f409e834b15060d3c22580730b7e269c4af84af02e621d404d88690902034a04dca91123e007c11b8aaf1752274a039c87910ee20fc35b8bdf096a2fc46218b95079205cc03984ae807321e4437886910e621f40ad80210f160a542f08039086e0b341dc81d306a606644b081dd03fa048443a403998d22c345ca89f305f621f4437886910f200843c585e11592090420e80b7007227f4541834f08ca1c0c5f888e3141221cc56f85bf0b422e741a883bd0d9221d404d802110fa21bc43488790f16178443a8783090225f4439815b03be045c3478890813700c404d828917c21bc41e081188243055416a83d082332f945fa80aa822f0a540ad8249071e1a3419381550f9e27644d3835312c20bf41bf87bf05fe0ebc1d240f380f216ec3448a7f0339037e42685330d0614a2055cc4302ce21e2037cac910d50086010887480d307bc43b85e10892043438f82930406)))) (q (q (ReplayFast.packedGroup 6 0x203443484810d1e26bc282822f0c6a103c3e381950246170c3d38070804321f4010834110f1008600d887d10ea08f4299886910de2a444f98a7f00760e0417d8ac9016e03644358bf1096a009419c82d71346313c015828708ca008443e801b10ea08f4012802b050e268c53f802702b6108408d89c1138e01ac0aa8c110716269c1a98c43006a0cc40ac84ff07ea024c099403588ca313c43482d710de0ce42e98667091a12d400d827b0b4227cc17d8ac9016e0364435824117e2282447185ab00ee2ea41c4833702c6011412d811901e620f402f848b17c221ec3d68449107e00d42f688bf0526047448e839508290086585802d00421bac0518a8310aa215c34983710abe0194621835306aa01341988305011a30444c08483070a022c02788690cce123443e87ad089220fc2f680010526047425c821d09522aaa027cbe110a21a8436b80d7075a047c06f89ed12d220f45d4805e809b21f400d823d00561a4c6218381134e01944f982fb159202dc06c886b1506028c627886905ae1a0c437848d096a09ec2d08a91141201144718ba902c6096c08c804d10de174c4348667091a1eb4224883f0bda22fc08e84150ee21afc23e404d97c2017c04d83c30dae035c1d6811f01be27b44b4804f1822296c3c587830eea18dc31a879703d21dc435f86a8808b27cc43488e3141201dc5488ab905be07e44c0808f15bd00ae43785d30d06006c4348877107e00d430380eb0abe1bac2108364804b006c43e8875047a21cc0ad802b00d627040aa835306aa0e2c012833102b2255c27f8861012616d2012c02b10fa21bc439801b10ea0d4c1aa89c31822271c6218465068e313c4f982fb159202dc06c886b161a2a0c05184b504f616845488a7f00762fc450480451752058c12d811901e620f41ae848b17c21dd401282890336087a012c86910e6006c43e823d13820a1c5d4835306aa270c60889c7188611941a38c4f096a09ec5488bf1073e03cc04282bb107a1ca404c848b004a023c3ba8981022500ae43e887302b6006c43a823d10d221bc43b87ad089220fc4e0815506a60d541c581450e4600ac0ac824b12ae13fc1fa809910c2024c238821d0596079c09e402b90ee21a43d6886f107e21f42248873003621d411e89c1028a1c8c0ad89a7138e2f7c1a38c4f13e60bec56480b701b221ac5868a830146108413d8533152229fc01d8a0909021a3c022808b1752096c0158c11021e0c9c3be88910c6a1d2c11482d9059e0134231851d034e231c29d413d950e1942099c03f0b6900ae434886f10f220fc25a8c4308921eb45f88aaf01a603cc01586b7107a257c257412b868a04ca076c0ed0689039e0738344824b21ec090c4830709046e013823a82332fc4232887504f60332004c7c30011045e43b883f0669044e53f886911c6282458689f3159207a2086c4e1044d04061ed84c881ff175c51340c588ca0312079c969079e1b5c06b80f30759013643b822f0d6a0132079c9ed01be047a076c2fb030a0362073c35f053e0dd2072cc610249037e63086d881af31a409540d38486054a068c44b02a5033612186c881930d6436440c586b21b2a028c05113f9030e53289fc8177073c1ad40ab8ba6037a054c66b04a5021e1b580308027004c0804085857615d2037c877107e28b2034c877107e1c7c1764045959227cc53f831715a60114437404d90ee1eb4328826111fd00e65518aa5032214e201bc4cb044208ba00dc01b10e9009622a8038803721fc0c3801a8043267c375401b804a006c437804d054a21a433384490f6e00842b68879091a047441f80fe804b21fc0c3804d10de21a433380210ada123443f801b08921edc08e82a510f220fc01288cd108a181c54f82870526154c17281c7059602144e24025803621e435b886f107e310c5ca802110d2112402683ff00d2009443f8003173a199c2b6848d0be631a43db811d0bda27cc17d80d9065a04f4585841d07ca1bac299803715061574089834f06a2154c22283bd10322684037822f038e21f43c78249041a0dec141406f9822268c6278ba902c101a603489c710fd01a64378869003611243db804d0cce123408e85ed00420744152856d10f220fc35b887d10fe06940d18087082a2a7c2f7872b01da0a4c2a9825d107e14cc254404d804221cc026819b10fd016e2a188f4809b0134434886f003611243db802a809b269c00d886f10d21124439887f138e21e441f80210ada17fc0d2887910fa1a3c179872d09fe1cac117823101ba03ba015c86909021f9200dc87d10fe0d04015801b10d221cc246886f10f201a200dc87f068221fc437802b10e600944348021091a268c627887708ca2fc45f08b0b172a27cc17d80d9065a04f420e828700de2a0c1a7844b003631a443c8c43096a0ce40be8003079205cc608886f10e621a433380210ada12342f9878b0f1e21e419c86eb0abe01344468229096d01362af868310d221bc246887906721ec4010856d0c6e1dc44e287310d4a01cc1cd8991084d006e010887f005615b44378873004a21a4333847f076a000c5ca8be1161627cc17d80d9065a107c4fe8a83079221dc09e841d069e112c13a83d9030e1ec453f89b3050e119463489a310d211fc437889f01ca21e440c8b9513e60bec01280d9065a04f420e841f13fa2a0c1a7844b1886) (q (ReplayFast.packedGroup 6 0x1cc01288770d6e20fc3ac80330db61b7447a403390fa061c5f88703004a21dc03986b70f52049c257883f035a1c7c0278a911412039c1af83e515062e542d08adf00160d2c0388a7f1576310c3ac8bdf1822313c25a805b006a27d401940e98eb2129c43b86b70f5220fc0d682a9025a0a4c18a80eb0c36169c3f687f50a0d033643e863f02b606ca03bc4af03421612019c0231319009643f807100e630440128aa1006501161c18992806721f41a3846517e2061c6218b95009e2a442d08adf001629fc15a885d02220d141f2834b0a3a21c407480e1189e01dc06486410c9a180c4118be1008a00cc43f40c9901a11945f8887d02b6061c6218b95009e2a442d08adf001629fc15a885d02220d141f2834b0a3a21c44d3835306aa1d0c2528be1008b000c01a402590fa0d1c43a8533134e01cc06489090c8619343278339004a0b1c426841b04561ffc29484a707ed0096064864300e221f40c38c4300e612d4627804f1522168456f800b172a30445f8846506a60d5406683a714120d7c07383e50696009410589a117521af2012c18701922fc44d385a1009e2a44504835f01ce0f9403b804f152201c453f8a0915760d7c5d4820b134211940398339188612d462785a115be2e5460889d3010e00945f0887b117e2b244088ab914c2011407ec6a913ea04e407740cd809e14cc43e815b1522168456f800b14fe0ad400181a507ea2b242f7815f057a0f94266834b069e0d245d480b681932a845ca804f1522168456f800b161a1074038887d02b6061c621853300e612d462781e518222fc4232835306aa22c42528695000602641a78349175202de2b68003099621ec4d0802480e301c42d9807314cd01c603880b7019221fc1a0887c819301cc064887f033621f428f8a7b00ea0d4c1aa83a911da140c1c9814b0c9a0422064c877077502fe4a084530de902de038807310fa02dc43b83bb10fe0d0443e40b790fe066c410851f14f627ac4d3835306aa0ea43df82070a06100c081843a815321dc3ac871d0f521adc372408f8f52110439b407180e22a82042c83f0f521adc37d4079868221fa03bcadf07122b244084071893221fc0428877050e2f8403b8bf110fa01cc6088071068e313c05b89f50f6201e404787850c6e02a2047c04f10fe0a1c0388ba90a6612d434784651886208428f8a91011e21fc1a3887c811f313c04780990c9e0ff40ff822f0ac60cfc24e87310fea0a72047cb9513a62a442d08adf00162684557883d01e6033435e8337136e0a2c58680ed0c9e023c4fa40b788ca26840278ba9172a2a442d08adf001603b406c83e506961af442884b5188603cc41e8aaf13a60e24564881081531cc40ea4099961a2a0c564816480e31a3c28f872d00e2080c3e982be811f10140ff408788ca2a442d08adf00160d7c07383e50696021c5648810810f0d3c42885a101e600d441e898d155e05a45864085877601de43e834110fd01ce43c80bf10f901c64d7872d109e234a02ec15b03ca10ec1fc856d0e5900d61a78034804b0324245802480b305bc0b680b0809f053c43f404d932a0fec0ae4023941203f401140459412298408a8086807b2abc04d401b90fe21f41a0886f00360084550401b90fa00f443a838f003608f418d403d8042269c43e834710f221d401e853306a60d544ab886910de18c400d823d004221343ff801b08422aa450687fb0d062bd4055403d90de21f41a389a710f221a424080210f8a213429981c90d1e043456e87ff081e162c22f403590a20f24012402d901a07ca010c02110fd00ae5f889d3155e034435086d701ae0ddc08f80df13da25a441e814905e20bac5fa818f024a296a010c01b0042145443a4025907a03ca010c87d00420d0443c4021934e21bc010886900b221dc01588750a46068c0d2887d00361a4c0168c4f06a613fc4e18c11004a0562016c34710f900ae4f982fb159202dc06c886b048221bc2d0802b15be20441c48337004221a402c887708ca2f8425a852317e221f400d802d076e313c41889a706a60d5462188751752058c4e18851182203cc41e805f131a2c342028821005e06a4081402d90de0084434805910ee0a1c28f85230ce221f400d83830a760204016893510ea2a340ac402d804221a402c887710de21f41a08523003621d438189a706a60d5462789c318220092015c02110d2016443b828710de147c291867110fa006c1dc819b13d6269c1c1853b010221d410d835306aa313c4e18c11004a0cc404b8935007a0562012c01b04f621bc4348c4300b221dc2328be1096a16ec4f982fb159202dc06c886b152209045f882170902120c2478ba9066e1af442880f3107a017c1c28b0d0f622084054802f00e50086437887d003621a41c0853310ea08f4010884f07720edc01a848d0d06174c2a38a510c4200b429980210772213c43780350ba6017423183b70766006c43e8875047a009c0ad8421138e0e6c0aa8879134e1eec015880315e608a40358025066200fc4bf402d805a1bac42a8857030e01944d38879100624fc25c87a70aca01c201ac021076e0ecc1dc884f003621f443a823d0a6621bc439815b0842271c4e0839b02aa21e44d3835306aa1eec4018af304520094198815910b2255c27f81e303ce24ac04983af12fe020416882e910ee20fc4968098804b) (ReplayFast.packedGroup 6 0x1abc4af873f045d00f643e8877077e0eea01bc87d077e21e2015c8bf107e21fc027800d0d06174c00788750a660ce4396823d138e10844d385ab04561abc4af802b0aa2218c2ef402b870201240f2804f112a142c09a83e7006d0036006887c804b09f407b401997e22f7c43b883d02920064030402380b200aa008c34710fd003643f800f0022008c0ad8875001a0d4c1aa84a508f100361c08049112a056c0f2806310ee0c6443f828706820d4c1aa81b3026e140c252802b001a014c09d810907320e6c04f807f013a0fca011c01110ee009403a8022804b21d4012834110fd00ae02180b0804b21e4410887f134e0d4c1aa802f0a0600b4007804f0a6608f40f2815b00ba10841fc822f081e102a008c87f0022042405c80bd09fd004600888790d6e20fc43f800f009e009400883ba804b01241c0815b112a24cc09a8875047a108429989a706a60d541f3895f00aa129434a856d006d00461a0887e801f21f4012800f00220efc43c8759094e0ce2008c87f0056066c012800f10ee1ea4008804f077e21e402b8759107e1adc43a802703ca056c0f086950ffa126c30280f903ea1c7c1dc87c70ee2269c1a9835512be001c19c829304621044546819707d2025404082cb09560892015c025001e00ac43c8759007a1b6c2538771134e258a01ec00f10ee00ac43c804f004a00f438f805700220ce4451806c807b003c43b87a900221812015c9c710fd0096012887f005621f2019cbdf079221ec5ef8877107a052408384ae8057056c01580bd036500ae0278a91001e21dc4e383bb14fe30445ca803317be21e443a80cd14122aec1af803d096a310c58685a115be002c20e8073069e004402e8ac9134211dc6278ba9005500f6007887710f21adc41f805a806721f400788770e32004455080870211003e007807910f9003e43c887d001e00f40194087893e24f201ecaa1001f003c43f403989aa007c01c832501b5003e01e887d01f6056c0f282870772066c03a8a8d001e02f40f081fd03e221f443a81b70bde0b2c0aa827880e3030c028801f10ba04ba018ca91157600c450083d2807b00f443a887d0c7e21fc03881a509fd01c643e863f10fe00544b8403d80e212d401e804f0672015c00885d30d0621f424d887f0b422b7c5f88b9518222a44504825f06be039c0c383e5188601b45f08099175202cc1c489d3010e1c0c62740b39592204204cca6701fe1eac253884707ba16f2036c25f0ba622fc25383dd13aa157c2d581c3104e01b2038c87f138e21e201ec87d0e0601cc5ca803d1752274a01ecc4f0132310c01e80711822013c34784b50a662e5454885a115be002c586841d10fa21fc039834f08ca2fc45d480c9016e10ec05c80bd151902664e3887e807b01c40278b951522168456f800b161a107443e815b00e60d3c0f2846517e2304401e89c710fd00f61dd8be110a20264059885907f215b41dd8be1188600b443f887d172a1cb45d483471342274c01e409987762f84621802d096a21fc43e8bf1172a30445048ba9068e274c6278086807b00f401a4073809e2a4404c407190fe271c43c4023821202f4546401190fe004403888770e321ea4039802310fa1d640ad819b1152033e37a823506720d4c25240c789e61d92054c33902720be2038c073004621f4008803390fe27743e288750336056c03a8a8d06a60d54118824d094a0a5c19c84130dea1174290401180e60044038801100e6008c28e887d101a00cc43f407190ee21fc35b883f00b500ce0cd83b913d60a1c1c189a7132500460398071004621f4008803310ee1ea441f873f088e1dec3c4822510fe051c0b589dd084900ce43a887d10fe0ee443b86b70f5220fc3ac804f030e009442a86430c9e215c19c8029134e0d4c1aa84ff000e065c1f0809501020b2c3f08225052612ac20883e88053129c43b87a902b607941188041049a269c0778293052e07dc117841306f627fc1f4402590fa042405c80bd15190046038887d004601cc03a815b03ca013c43f819b13ba0ee453d89eb01f60a1c5468383074208c40078011017a01044d381d7094a00cc0f0864112122154327885703fa07c4014833912121acc356822b004a033c227897708721dec20a8424805302a40a58135112a05fc014837b09fa0a5c3088257082610bc2e283e8815301040ad81e5009e02a41bd869902f204d44c9880b0e56170413240a9805e0096117840f07d204a41b98875018e0b9a011caa110fe008c039802510ee1adc41f805a80fb21dc35b883f0152271c28b842880b7061c4d3895e804721fc0118874806b313c25a80f2806715b4326843a804701c443e818700e6009401180cd0c822154326864f10ae056c02781e501660fe431f853310ee1adc3d4883f0eb20ce425380e906f60d4c27f83f50026020403e82c9026a0c544df8894804701c443e81871886013c2998bf100e600943ac8bdf10ee2a442d08adf001629fc5ca8c1114121a3c1af80e715760f941a5803310aa19343278857099626844d3834712c6313c25a8ba90d7a01dc42880f3107a2abc4e9838914a603f40114033972a013c54885a115be002c50480e706be0f941a5807110fa056c0c38c4317e200945ef887703ca01cc6088b0d150600cc1bd834706a60d540d98c4f094a010425a8003110210fc01a4033830e))) (q (ReplayFast.packedGroup 6 0xe643c86b7107e257c003887309360ce43ac84a7006e215c02b87a90d0e00e43bd871f05261dc41fb84970822029423181410e260fa4165822f007e12ac08b403990f21adc41f895f000e21cc24d83390eb2129c01b885700ae1ea434386530df2053429883330072157c1fb80a50e5600fa01cc0ef04562714117822910ce103c167877308c60d0c26e403786c22752014c86510cd009643c883f0d6e001c43983390eb2129c02b87a909361a1c1b081890caa1a5c149806f06de1e842fb87c70da5000600f8287001a21cc43c801710ea006419c83b9107e1adc3d48687093622e41a389a706a60d540a1802910ae00dc01280010cc221e441f86b7000e0ce402b87a90936009429883330f8210bc445803f0e6e0b941558219122d000629884a7014a0ccc2b0855f0ee22714114886715c20b9415685ef12d600042238105081100de14383b90ef60a4c11884970cfe118c22682b1059500a6439849b06c2275414984a7004b19f450b808e803f006443c86b7001a21cc02b8005002e1a1c24d887509e61c640a880a906720b1c01e80c70d2e1dc420880a507d2198407180290ca500661a0800d10e6001400b8687093622e443b80fb17c22a445048a7f157621d4073835f161621e462183b9050e11940128bf1096a0d1c6278ac910d6028c541835306aa050c6088ba902c6214435086d701ae0eb408f80df13da25a404d805f0006048400c84d5003e0cbc01c4025801a21cc43c8057002e1a1c24d87c5068e0ce40a889a7006e00f405f849508ba1034290803f014a1654012403f8bf217dc4c940378d0e125c208875d0eb61c4c286402986aa0d4c3e2800d10e61e3c12487b5005208cc22e84ff02ae2bc429040298612003443986870ee208ac17080a50462012c0f780f0802f061c43a803f001a21cc00b863f0aba157c1dc8879006e0a4c01487590ee2271404484fe806f21d431f8877052213fa014c0d5050e00a200bc341006e005c14d829910ea0d544024037808600344398879067201043ac83b9006e0eac25188a30526271443a80890c7e13fa00bc043001a21cc01f804110f20ce448488750c7e035400b8759094e20fc35b87a90772223449089a706aa13fc11488b712be24a400980a7010208ac11283f711fd01060208874808721dc43a8041852218fc27f403f807e0d0443c403f807e21dc38c86b70ca61d043a2809707721d9c3d487e101021d640068873067200f443a84a1094e08c4198846b03a602444f782da807f0a4443a863f09fd00f619c86f4806b1dd401a4037801a21cc343402d878600b201ac48b148602ea019c83d12d227b406f811f075a039436b86a1018a232c069402d8dae04c4016402f86aa21f2004c857001100b64f680d70059009e41e8026805b037c08f83ac80571bac4fa400f81ce2fc45ef805115060d3c4e9806701a21a8436b80d7075a047c06f89ed12d2003c41e81cb123d003e43d8bf1001d00a643f809707720b2c158839e804f21fc4d18c4f0dae035c1d6811f01be27b44b48c1103a60c32012c5910fa100763ba81011486296a006c00d10fa21d40c98877003a21fc4e38879107e1adc02d401d90fa056c00680c110ea09240aa819310ee0c9c43f8295138e0f4443c830f06220c0c41f86b7003a22f41a984ff07ea2c040498013007e081404083af133613c429e871905de0b2a00ec00d10fa21d443f8a4b0326271c43c875910ee1adc41f80c104920a541e88311061e056c02781e507f205541938533004a0ce402b825f0936129c4d38007004e003443a887d032621fc4e380c104920a541e88303061e292c0ad815503ca0c9c02783b9033609ac16281e1003a07b40db80a10721009e105840904ba0e2c2d58293138a03bc38e8229045e21942078a9306250096006887510fa064c43b887f138e21e40608249052a0f441888a4b02b6013c0f283f90a66042421d888f154201744d381b3073608c402088a50826009401387870efa1e3414984090216037412e81ea804f21d4006887d032621dc43f89c714960eec43c829502b6013c06081e507f20c9c29982490bc201f407a837b008e01944da8932804b003443e887510fe292c0c989c710f21d6443b86b7107e0eec0ad804f018207941fc89630051008e54886a909de02ba00ec87709e621e441f8339058e126c38c87a9010a033c253877108120fdc12e833b07dd0066166887e802313ac0c5400f8066038400c400d90fa004443f887d006e00340078875004e010c19c801d033601ac4ee815b004a29ec04183a100450096013887d0632079402480250f8a08c42d8841300561482012c4ff00f608e401283de8057117437a4023850e066c43e823d03ca205c0aa81e104c6083c242401d809e003c006803710fa21d411e804310fe1a1c00e8c1115222b7c550820b0b42174c2998bf1050e119401e8c4300460034027803d0416010c3438551147200b411789a7005d008e0f2804902b61084482850b134e0d4c1aa81350442008c39580cb141200ac427835f01ce2f8414580b307122ea40b18851006a026c02f8003008900be410802e808721e401ec87f068221f201bc00f006e097440b8874806f013c006887d006e003c01e80490702056c0f2850b10fe269c1a0887702ee04d41f383390d0e21dc41f8533117e16ac11082930456) (q (ReplayFast.packedGroup 5 0x21ca002c87f10fa0d0443c40038036008443480030c8a02a2001c8690b5217740108869027200f2000c87d00020d0443c40018682003443980050002000c3ac800b13ea03642d08adf1616001c4c68ac91021001e564800317be003443980050002148c53f82b516161d6400589f501b20b0c54880ed05162a0c045800917e221dc5d4805f01a2003c12f84b510ea2824621883f0d6e015c2d08adf00620a2400e804d17ea269c1a3800712be313c0168c01180605c429a857303421dbc42180110cc2067a007c00d10e6001400085230012000c43a800f10ae0d1c6278bdf14fe0ad45858759001627d406c82c3152203b41458a8301162fc443b8ba900be034419c84a7096a242431f8533188620fc35b80570416269c1a9835509fe257c49489a10026157c1fb81c500ee0e1c41e802d0dfa1392009c9a70eb221dc3d4822b0526029c3f0808901020e6c009400f801a0004001875910ee1ea443986830ba6126c34b83f10be61b6c38f84f90fc213442f88618801721cc37580690ee1000e0078003001600344398005000228241af85a115be2c2c4c68ac91021002e1a0800a801f0d0443c400b801a2c2c0008873000a2a440018a0901ce0a2c5418ba904b6148c53f82b506be0b0c0458c431576082c43a84b506720024143846517e2168456f89a706a60d541a38143189e3044019805f006a2f8414488bf1592298407e803080070d04006852310ea18fc0058003002a13fa005c00100120a1c43a8331001e02d4608800d10e6001431f8ba9001600bc1a9839b074d002e1988c43096a11945f8852314fe2a442d08adf00162c2c4398ac9057a0a2c54183370116096c4d3834709fe313c1198a6b006608a4111805f006a063c5f08289014e29843b8802b0075003e00688730ba60234056884f0c52151a004c87d001a21cc0008009068221e2004c6830ba614cc108841b145200240dd805706720b1c01e8315094e1dc445183f701561b043a4833c800321f400688730ba60d04006887310f2001400b88750032007c19c80010eb2129c5ef84b507722fc441f86b700ae310c3d48a9114121a1c24d88b914fe2aec1af812b01ce2c2c007800d10e621e400b887500320ce40008759094e0ee441f86b700ae1ea4343849b04920c9c0e98295134e0d4c003830d0f6a0f44187802510ae1e0c3c586530df20534206803f014a15842af877102aa10244e2838b0051003e608803710ae269c1a98355068e001c4af8c4f007207d414d839707c2194c0a685e102ae17bc5d48231035e27d41b8815501de01c41c5802309de2a0c19b8385001e058c02f8b9501a207343508841004d) (ReplayFast.packedGroup 1 0x43f886f0002000c00d88728007001400d802110fe11bc43c855f10d2123400182c71479001600d800310d212345114003800e001400140078036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4048008006000008080008000000004000008008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4048008006000008080008000000004000008008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4048008006000008080008000000004000008008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 99, 122, 159, 175, 183, 205, 206, 219, 231, 234, 242] 0x4048008006000008080008000000004000008008000000010200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
