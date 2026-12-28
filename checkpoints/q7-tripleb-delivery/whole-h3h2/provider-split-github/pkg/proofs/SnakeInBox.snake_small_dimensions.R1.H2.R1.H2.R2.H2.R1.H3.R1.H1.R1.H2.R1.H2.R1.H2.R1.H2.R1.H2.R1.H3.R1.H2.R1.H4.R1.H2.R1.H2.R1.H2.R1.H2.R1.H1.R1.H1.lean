import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6a054)) (.fork (leaf 0x1622b45282d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3a472865)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1141f7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c63857)) (.fork (leaf 0x12622c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e88d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xce595242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f636c5d89b)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10114b) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc6d8623e)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c437831) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb6565234)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x19623c45883) (leaf 0x132834))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4246)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x102169) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc5588f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ea1b)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15226444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140850))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd1d9c336)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1722dc5a8b3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1422744d895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xca58d240)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x10d197) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xba56d236)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd95ab248)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c6584b)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613425843) (leaf 0x79072)) (.fork (leaf 0x1da2f45682d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1da39452865)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc157b2f4)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1d239c728e3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18628c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2744681d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x122894)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x11462126a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1de39c578a7)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea35462855)) (.fork (leaf 0x1021e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x17627c4d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc8589310)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023fc78881)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea35469895)) (.fork (leaf 0xee1cc33857) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc4d82302)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c668c9)) (.fork (leaf 0x10116f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e195) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb4561234)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee35c63857)) (.fork (leaf 0x13623445883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457831) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x123896)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2744d88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x121812)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212423809) (leaf 0x87)) (.fork (leaf 0x1131ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea39471865)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbd5732e4)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x142854))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xdb5af24a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x73066)) (.fork (leaf 0x1da2b45282d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc05792f0)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3646b857)) (.fork (leaf 0x18622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xcf597242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21b435865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1662ac51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a228448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3945a8a5)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc758730c)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1d439833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1962ac45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1762d4598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac2582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5582f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x110a1f)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb355f2bc)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1922a444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e22c457891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a473869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd2d9e33a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3446788f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16625c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1da394668c5)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43a86d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x85)) (.fork (leaf 0x1762bc5582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x1422644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbc5712e0)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744888d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12581a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x114a27)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c69853)) (.fork (leaf 0x10a175) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc558a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11e88c)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb155b2b4)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae34c63857)) (.fork (leaf 0x15224444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd159b244)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13625449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1622bc568ab)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x120890)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023f478881)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d2394718a5)) (.fork (leaf 0x16e27c4b817) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb956b236)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227448821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c45782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11f88e)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d22a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023846f8d9)) (.fork (leaf 0x16e2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xb5563234)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd4da2246)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1111f7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xcd593242)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4f01e)) (.fork (leaf 0x17a2b45582d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a)) (leaf 0x3783f0600bd1742b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d89b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdbdb035e)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x72064)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1b235c6a8d3)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea19422825) (leaf 0xced96242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d4568a5)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xee19c2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x15222414809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc758723e)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436869) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb6d66234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x15626c45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x20230440841)) (.fork (leaf 0x16e2d459833) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x13e25c4781f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4346)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1b43584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844e899) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f636c6589b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21dc39837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc357f2fc)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x10f1fb)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16a2744a815) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb2d5e2ba)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c63897)) (.fork (leaf 0x19226444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c457831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd259d338)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13625c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba354668c5)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x104a07) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2844e89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xcad8e240)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5)) (.fork (leaf 0x1762bc5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbbd702de)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb215c2a853)) (.fork (leaf 0x1722d452895) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd9dac248)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x102175) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11e80c)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2744c895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae34c63897)) (.fork (leaf 0x13224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd0d9a244)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x12e25449883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x120810)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc59893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35469855)) (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45788f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11f80e)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x10416f) (leaf 0x12a824))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13e2644b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb4d62234)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15623445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4568a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd45a1246)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1942682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101f7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a62cc49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de39c678c7)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3783f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x121892)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x4e01c)) (.fork (leaf 0x17a2b45588d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xbdd742e6)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2744680d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4e891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xdbdb024a)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc53897) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d432855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7506a)) (.fork (leaf 0x17a2b44682d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239452865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276))) (.fork (.fork (leaf 0x10c15d) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1be36c6b8d3)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56891) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x122814)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be344678c7)) (.fork (leaf 0xe21b43582d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17e2dc578a7)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b23544a855)) (.fork (leaf 0x1021e43b869) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc7d8830e)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc29833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb7d68236)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c64859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1942a845)) (.fork (leaf 0x1762d459893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141852))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x124818)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc39857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc4581300)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1121fb)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11a804)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c4b857)) (.fork (leaf 0x11e23445883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x123816)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b42682d) (leaf 0x128820))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a625c49883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3946a8c5)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbcd722e2)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x133836))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12589a)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a23346284d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2c4578ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x10d1fb)) (.fork (leaf 0x16e2bc53827) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee35c69857)) (.fork (leaf 0x19224444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd1d9c244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1da1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625449883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x17e2ec578ab)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc9d8c240)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e478881)) (.fork (leaf 0x1762b45588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239471865)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a844))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd8daa248)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be36c4f89b)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee1cc2b837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x12222408809)) (.fork (leaf 0x1de2c45788f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc658523e)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c437869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23a472869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd55a3246)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x112a23)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c63897)) (.fork (leaf 0x20220438861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744a81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xcdd94242)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5a034)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d88a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63746d85b)) (.fork (leaf 0x10f18d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xdc5b124a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfcc3e8885280db01b42aa8a80879f0a3c1e744078892112c35a43fd868e0d0c13c43f78e620fca1fac84f1676214a1f9c85f10b209ea1f8c21304ee259c54143ef89ee217c40e43db8ba229ea1ecc49b08d10f4e46f83d287ab08ec45983d391c209ea1e8c5d514f50f3e144827485d3152c2a782e915010f3635f8b290d710f2e2aa855114f603641e4c10d021e09e21e3ca2708e10f1624f8468878721f443f8276878311a41dfc2f105de09d211dca81115e08ec45943bd89061bda174ca7b06fe01b406842e785d20b9c13a43bb9e1a3c7217ac2f51ad90ee617a8d6a876f0bd46b443b585ea359a1d9c2f51ac90ace1598c8487630acc64143af856632021d6c2b318fd0ea61598c7c85770aec63b43a7857631d21d2c2bb18e50e6615d8c7087270aec63742bd857a31621c6c2bd18ad0e2615e8c54870f0af46294385857a31421bdc00b18910d8616b8bf086bf0b5c5f7435785ae2fb219fc2d717d50cc61628bce859b0b345df432f859a2ef2167c2cf17610b661678bae857f2e8416c82bf17250cb616c8b8e865729e43f0432794ea155a190ca7509f9054e53b8152827f29cc09f408394ee020a18cc91b1682247a18bc6bf161e1af2189ca830f8627344c8430b8f8627343fc430984fe1524442853c85f3041453e42f79afe1f7c6c042f59ac200046b142d18e361c7438f872104f621d443b8a94805729f4080802b020d0b2e034806485932f1c5e482c38aa629fa15ecc4d0502313a15dcc6b0c9e31b215bcc5b15963172159cc79052231ea079cc39186e302c5628c0c8017002c6198c2280170bd407982d717e60b4c5f282d117aa0b345e282bb056e0af416182c90566002c78d8f1916a9002e0058b6285670acc5b842c985922dea161c2c317110af615e8b98856f0adc5d442bb85962eda079c2d705a60b1416682cf180e30245fa8bf717e22f845f18bd717a22efc5d880f3057e0aec5c88b93171a2e0407d8b7e81e72e845cd80f314f90bd616b82d3058a307460f8c0b181a0bac6018bf117c62f3c5e38ab117910bae6068c0b17ea2afc5fb42d985b22df413e8b7e85b30aec5c042d797ce0a0c5f442d3858a0b445e942c585a60b5c16282bf05762e8c5d28b9d17222e4c5c68b8101f22dfa16bc2cf17650b4e1668bc085a30b4416782cb17690b461668bc2859f2eac0018bac859b2ee413f8bba85970adc1628ba6856f0af415b8b96857b0b0c15e8b8685870b241618b7885930b241658f191e2e2d4a165c00b16c10b261598b6e858b0adc15f8b94856f0af415b8b84857b0b0c15e8b7685870b0c1628f171e2a2d42162c00b16bd0b0e1598b6c857f0adc15d8b82856f0af415b8b74857b0af415f8f151e262d3a15fc00b16b90af61598b6a85770adc5b982bb057a3c447878b4a857b002c5ac42bb85662d9a15bc2b705763c4c7888b4c8577002c5ad42b796d20ace53b8b64801729cc5ab400980122c0c00542b180122c0400542ad80122bfc00542a580122bf4005429780122bec005400780122b8c0054005800a2a940034291800a2a8c0034283800a2a840034003800a2a7c003400180022a74001428180022a6c001427f80022a64001427d80022a5c001427b94f229d4548427994ee29cc547427794ea29e4546427594e629dc5454267801629ac004426194ca002a12eca630015096e530800a84b32974005425594b2002a129c9610015093e4af800a848f257400542458fee001a121c7f5000d09063f98006847b1fc4003423b8fde001a11bc7ed000d08d63f5800684571fa400342218fce001a10dc7e5000d084e3d98002841b1eb400141ed8f3e002a0f4c663000d079e330800683cb197c00341e38cba001a0e9c65b000d074632c80068397195c00341c78ca6001a0dbc629000506ce3138002835b189400141ab8c46000a0d2c585000d068e2c1800683431604003419f8afe001a0c5c57d000d061e2bd8006830715e400341818aee001a0b3c575000d05762b9800682b714dc00141598a6a000a0abc5330005053e2988002829714b4001413d8a56000a09dc527000d04e629280068267148c00341318a42001a097c51f000d04b628e80068257146c00341298a32001a092c517000d048e28a8006823b138c00140ff89ba000a07ec4db000503ee26c800281f3135c00140f5800e135400240f1800e134c00240ef800e134400240e7800e133c00240e1800e133400240df800e132c00240cd8006132400040cb8006131c00040c78006131400040c38006130c00040c18006130400040bf801212fc00540bd8976002205dc4b5001102de2568008815b12ac00440a98952002204ec4610011023622e800881170ea40044089874e0022043c27f000901f613d800480f309e4002407384ee0012038c275000901be123800080cf0914000406384860002030c1590009017e0ab800480b704cc00040598262000202bc08d00090156045800480a702240024051810e0012027c0630001013603080008083017c000403980ae0012015c055000900a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x11cc54443e387c62a122f8c6fb14fd17be37c8a7e8bdb1bfc53f45eb80021ed2152c2a5142917a64c78a828bcf26f454245e5938a2a122f1c0050ff117864dd8a84896f270c54242b1856212da06ac0d514f517362e68a7a8b9f173c53d45878506161a2efc8b5150117764588a8082a7193c0a940838102020a124c001049115be0408a790add176e4598a808a53000c2944297852e258a2ecc28102690c6e18d8a80863b0c7454043ab852e0eaa18fc31f15011756148866480cb09fc03240d981b229ea068c0d114f5034e0698a7a81af035c53d402d84fa00b21f5c3eb15090fa61f48a8487cf0f9c542405d8006017220fc41f150d106620c8a86883b1074543441b88362a1a11fc2810c55001e003823e8843108454345d393222a0a2e8c9931505172e4ca8a828b8b0ac452f40098012299a2e0c6f714fd12f64c58a828207040c53e4101820229f2235c46b15110ffe13f853c87f3002425e438987f20ffc5494357950627c428684fc859f0e241ab8c4101e6310c53e8c23184e30441678bf501622fda1abc3571845132671184c91c4916fe497859b063116d6149829904e916ce53d87670aa20f6a2d8ccb90d9632ea2d5c0090979041e0838a7c89cf09f43ff850f09cd15ee2bd8b9e86af0d5c615456b8ad63b822d4c56b1dbd0b261648bca8abf157c5ed45a795021f1c4a088ae8b4b29fc2a785a394fe1c7c37d45a19a161c8c686459f94fe1c7431b86fe8b23388c4718e248b1f207c27d803d14f5163640482951235162e36b81cd04f6001413c45899a8e08bc6a245859a32342c5708d0c8b0737444308dd2819f29ec0688abb019d112e502844b1509160613883ea8aff112420b453387e614cc13d4417883e2bb420b45558aa215542beca7b01b22aa406a437b88a20594211435f89e22062117c22f14f90d6610782008663083c17cc20105d707740ed827485af193435a42d386b2238c54042c584fa139a15eca7f0dfe2c9437d42bb8c6a1bda15bc6450e3a1c42159c885110609da085ca7d05f22ad408540dd868a0d0454940b9923a2d1448c400b856e15f415982bb059a31a415e835f0662002c16282d305ae312462582eb01ba2fdc5fa8c39186e2f1c5e480b90b6229ea06ecbcf17c60dec5fa8c3717ae037453e437b97e22f7c5f78c051832308c617433186622ffc1bd80f318290d7e1bd80f306be3064618800b189515f60b98c92856f3294651857d056e32522bec2cd18ca0e9c1d8838d82e63242166c38d0afa0d5c61882cd06be306a2becc4706ae30ac6114357859a305c60a82eb059f0afc5fd42cd857e0cc460042bf86ae15f42bf82cd059e15ec15f457f85922f322bec55f17b915ee5cd8513173915e66a980071aa915de6c680051b1d15d66cd88091b3915ce53e8e55073e394a2b6ca831d6a27cc759456b9dba145c76d45679dfa0ac477f43619e0a0024783435f866230141b0855f05a62f82198c35f0ace0b2419845678abe2f7a164cbc714fe2f24164806d14f505ce6438c8902e62a1a17bcd8105ee2a141398d7e8acb18ec37b45618c9a1e1c38a455f97ae02045ec455b986e30e430e861704f5155e6e58ddf1bc237446e98dc515e236f22a9c4ed0b99151e401893309de206229dc4f90a7324cc21d4537926613e440088188a6b09b4149824884372a0c11a821b131514ce3e088208a63145c239452f8e3e1c741f9452590c61492296c54b0e0114ae37e8a7e8a4f18ec37e452590d209ea0e3c6b9038e148e09d827a8a432a0c4c88b371325147e28c8733085514764568a808a371bd453f41c78d6a071c35c45198e6a1ce41f945178a1a2a0a237c46f151101ce19980730671145613883e28a2305b421a81968a1b289453f4259950e10d40b48418849f174c53d41ed849e07b412c8a948137026c04f82748a17109c2198a928a0f21cc43c827a8a0b22bc54044fd931a2a0a272ca030d69138e30c861b152913864e789cb1392273413d86130c2a2a5226fce9713a23a6226ec8ef11e609ea26dc9211642248a26cca87083e2bbc20c44d78452058410143e587d62b341f244d59292254c54a44d384d60d4419a44d1800a0f22267c6eb0dd2133640082768997193454244c991d2239c13d44c78e5a2a52262c3f31035130e3238406898332fc66a4109821229f225fca87088e12a225dc8b7150112e63ee8a03081912d654384af889212a2256c9bf1676270a255c6330c5512a620b8a86894f3b1c1528ec889472b74100440f8306103a250c7fd1241127671183491c49124e0858a7c890f09ec3e088b6890b1e5c17c448385be11ba217c42f150d02060408a7c890337d4705447f9cbe0a5c73044759dce11d223dc7c71505041653e8229020911de57a8470855b0ab47784475855a3bba236c9cb13922a52109c9c1150906ae10981aa847b08f4121881688cf1f1c54041df83be29fc232c71d0e2d118e2a28a7e88c31f2c541445f8dca18aa21cca3308711176505841688b3215458788528877206459f8816855b3bac1568eec8873193438644378c962a12218c1d503fd10be4fb8418834306840e9827a885b1ad459686b68857216c42e8a9488531f7c5424425834609ea0d5c1ab04ed10463eb884a881f091413d440d909a2cfc425440b94f61db420543d587aa2a02205ca7b1266166c2e6440984f6) (ReplayFast.packedGroup 6 0x1e36320871d0e29072e0f481cb0e291e263e38487903204c441043d595020f541e9854f090d1e1654087c7144614123b1c763150d1dfe27c89f110311df653d893f09f229ec2a887750b991dde543817909511d8e0bc845109511d4632081de8e972a042a786488e8704e409885ce831717040c5852a8def2a0c35986f68b4f2a0451185a68e8324ac49b846c8e7b112c228884a8e7318e44f384bc8e6b191438a47338eca19a43af44af82ca12ba394c7c509791a0e1f987290d051cc650182d68e5b13bc16247258ce619c413b470b8cea1062382c16904e91c0e3dc87cd0bd512b61ca809706c908862568a84838f212c4278221038d1bfe337866d04ed13c627882c482bf057c2ec46fd9502152451186488df72a0c51187c70bd112ae33684aa8c932a043e3864888cb191423246f984f60fcc3e988548def2a0c2e585d10f861bd631c827a8ddb24a4498846c8db714bc1f986cf8c7217ba365c96512ce09da364c7bd0bd51b1638b8b2b0e25150e3dd85428d43259435046b3939a273c13d46b18f7a150a354c2c314f51a863df85428d3f106456b842084a3094412440a1806202840b1802c8d3b09bc124469980b217d234bc1d903ae09d20c9c193159e065234ac19d0d2706ec0df82788d1b02bc1ca8364844b0894107816104110f961f28a848a1b14345414689806605ec016468787062504540468585360a7413a468388561c941f946799c5e38c424e8e171bf2380a324ca81125a141230fca7b01b22abc069461580d60352309ce791d150ed67368e4b076918467138e388c1f37fc70c460d9bfe384a305cdd71bd918266d68dc08af336b46e345758af215d2303cd111a4918166888d2a8c07339c67d458b99ce34021d4c3a919a905ce0b98cb08b133264658457782e632aa2b6cc99195515ae1d986151c510ece1cc86131c290e661cc86111c010e66197860f1bdd0cbe17b85891bb10bde17b85771b850bde17b832f07320ecc6bb42f785ee36ba197c567065e183469e45678ace182c69345678ace182468945678ace181c67e45678ace181467445678752180c66b43a987260ea4660439382e60e4c65642cb84fe004c17382ca82e70e140b98c9a8ab31b440e2858a88bf19c44b382810c9218d422f44b3941a19e2258ca3f14790e8e52a87e2847329442ac41438472050a042c3a30109116e259845a891712c424542638962098a15fc2bf0c3d0b6615f8c2705b215b461f4385857e0e142b38c28894f129c2b54619894e18622bdc57b0c311a0674a8ea48cff3a4c752467d9d2a3a8a33dce931d4519967398e848cc739cc74146619c860ee232fce211c69197670f8e348cb7388471946599c3e38ca32bcdf51c1919566fb8e0a8ca737346f146519b9e378a31ecdcd1bc918ce6e78de48c5b0ebc6dc42f59a620bd2315cd3305e918a66848d1c8c4f341c68e46259a12347a311ccdd19e5002e0058ccc8c43002c665461f984e0e1215fc61f057e2ff230fcbf918250d8677a836087633bcc1b043a79dea3be21c6cef31df10b361668cb4865b0b34659400b859a002c65b42cf865a3272166c61f071a0ec41d382cf059a319a30fc32d1941186e1968c9e86c33bdc1b042ad9dd20ab22b5ced90ad5186676b856a8b533b542d446179da616a2253ceb1094d15ee75784a68ae73aac2bd455f9d52157a1dcce5107710ede72783b688ff393423f85731cb111fe23f8e648c2b3844309cdfd0c2337ac307cdd50b1336fc2bbc2f71b550ebe6be83ae875b35ec1d643a59af20e922bacd7507310bde1d985750aee35cc17b8d828aef15dc6c845758aea367a17acd4305e90e1e6a08386867f34fc19f45799a760cba1d9c60d076615e469c85891a9115e62bc8d568c1b348c305cd0f0c1333e4303cce50c0b334c301ccbd075332a41c9c173192d0e1661e82d882e715b40b983a90726317c61d838482e705cc645456d984a159e5fc8c0e85932e3416443bb97160b221b0c3bb06c2159c781436186c23c2a1ddc3bb0ada159c780456d86c23c22253c4a71d8a15b475d44a7894e3b3a2bdc57b1d8615b475c457b894e3b322afc55f1d8215b475b455f894e3b2a1dcc3b90ae639721dcc47f1cd10ede1db85731cb50ede23f8e66876b0ed42b98e56876b11fc73143af875e0ed417b8d8a876b15dc6cc43af8aea369a1d6c3ad075e0bdc6c443af8aee365a1d6c5751b490e961d283ad05ee361a1d6c5771b290e962ba8da287330e641d282f71b090e962bb8d92873315d46d042f585ea0e642c48d50873315e46af438787720e1c2c48d4e870f15e46ae433f876e0cfc2c48d4c867f15e46ad432f876a0cbc2c48d4a865f15e46ac432d865a0ebc1678c6307490cb60b98c8e85b30b641d68399070e318216cc17319190b2619f855f05920cbc16c832d0af5180631e8a7e8b033af42258ebe873f0e7c53e43c1951212641e04543800220143ec87b48a7b05b41ac453584fe150c29e44e5950a12642c044e3800214d2270c0470a261392255c281095505d64e489cb09c6138209ac28102ea053409a41df83aa077a179ca8905e60f12185c00506150f661ec8a88882f105c54345ff86722bac19d45fd8b5a1b9c18445fb80a2015c19b45f9867a2ad419b45f794fe1bfc58a86fc88e711cc544408f8506023a238c471151117d62348a888be7))) (q (q (ReplayFast.packedGroup 6 0x271e497891a80cb029c03249c5841e065a032c07b00c90246048809304e9270e7178e9f1c7e3a3c1db89c1928a39fa4dfc2710bf126f63b489ed0b890c76572831c93772a1422483e88807100c4e88a84936f16bc2d682768203040455d810293631d942e046019506180425e499b84e617e23efc33915d20cda3edc7db0fbd266603f8338932f1d9c53f49958ece1aa62a885cc80db01b4354498f886a263a4c9c8d7000609e24c8c00306a209e24c7c03b032926361e4810a931705341f149898fb617aa4c3c94d097126062cd8933123525fe40086c892fb20042f54979845e1c52205ca7b09f2102a407c59b101e29ea4bac96f03311dae3b2876b032d051e0a381690bb125be3008a8280572584015807304f1026604c8a7c92c72084243824104f5258653e810d00ee041a02ac0d100aa034a4afc0a3111d257654481d50789256e16d80a3072222d24acccb9197607140e6827892af0654030819690d31ff4499891c8fd704440898a9284a30b741378250810f021c13c416b82d606521c1c36f07061ff426d438581e60e1445f8c2086af2a0c3de835686b724d41cf835b12451e9e148827a8aef27f442e87f487772a0c1dd8e910d02245c3d343a98b02329c53d8869181a15dc26088e907511eb61dd87eb1cd637846f98ddb0f5925561dd87a68cc31fac33043b59cd61fac1da455f8776157a23fc7eb08fd186e2c0861a8aeb1fb42ba43a58fda0e921d6c7ed075918b63f6862c865b160419642cf8b020b3a0b9c2c90b0205ca166c58105990e6616487ed0b020e6470942f78b021fb416482f687670b243f6858107650cbe16485810fda0cbc6f64951859216042bb45678b020b242b3494b8b020b241d443938b020b241c943858b020b241c240f38b020b2407946238016188a2bdc3bb0af5129e1dd84a68c330eec30c4573877615ca332ce6b0cc9198e7358662876f1fac1db43b98fd639141dc49479cd639ba4a2ce6b1ce1164e2c9859704ed24f64a285c4927329ec087803701b124de1378332925705b4543473b82fa05fc13a47378e761cdc13d492794fe1b74492c71f0579247e542827b0d661f4c1094429841e05b40ca427384e610a206bc0d7154e0352457ca8708a205ec254428d925e22ba036c06d14fd0a1e143828d04e921ae5408dfb093a21aa48bce9f1d42137c7448e8c92273a5c46b8e98921b10d40b68418920f0ab430b847511f123fe3878b310e191fee3fd87ff04ed1b8e3718a7e8c4327442028a8480171604310800b1092329a005c32d0015160662d8a830c0231721ddc581150d0b26164886914f613ec1dd47eb9c92391c3f588fd928e29ea47ccefb06c11fce04a82290fe523de04a816b116523c60b68447084523b653d809f041e00c406848e98b623252473ca8504e2111c1f148e382d622c246eca810a9e23cc28e48d793ce279413d48c794fe1c7c2d1815d0e25230e1bc838115251e9604a87a48e731ce4541434384d60d0c2fc48bf9872045461b4235846a12da45eca830f86208412184bc916f29fc2a085a2916b0dbc1b2414b829603ec13b48b3809222c6018802c85870b0c2a8831e8f932a043e488af8aa2141211bc241046e1772456c8a516221b3a455c449084522a640f882109f6226c0ca46cf94fe1c7436748a594fe1c7431c852a913f1f744e3489b93e62a0a44cc7730ef210aa44bc81b046e206244ac4fb02d600b2449c77b02c2080a0e9c5c103a617c2448c035005908d611a85e0911f083c0b68202911b08a453e47af87e61ebc13d48818d86190418b47e787e61f9a3d6cdf11c12386c3d6487f87e609ec3e1882090fb01640ce47e58fca208243cc6c304f51cae685872b1a1921ce53f871f0a9e0afa435ce0305b3385c71542bf94fe17bc59185f081e70afc07982d890d30eec01e82c88bf736c46e2403981aa03442fd803904f1214e74b89e71d31213606a803901a1212665c81c31975211e71183551c49190e32184b703ce1af2421ce7b1d1920be53e807f020120ae1c683b082530b5c3268128905332e436b8cba904f338c67548238c821af40f287168fbf1f7c19e48158c821c540f286bc9027060413d4811872a042403983c8901f043c53e472f9a161cbc68644dd9c461374712480d8976067c282480b84de0f8a3fcc21f04051fde4bd85c08feb213c59c88508fe7083c0b082028fe32c3c20447ef99721b4465d47ed9ade11846b847eb9c8e1a1c72447e98792034a094c1290d791eb632f86790cc238fc33183b70f591ee638d87b88f9f1f3c54247e784f614cc3e087e59612207a3f1c7c70fc318e44e784bc8e6b1c7439a47d180da154406847cf84de0f923e6c1e30a551f2e53e822902011ee63908a948d7f386c717413b827604ac35f47b7950e0a543b147b5845205e40ff47b3888e1082218c22708611ec61f9827b0fa221523d7c7c310391eb633d8e710f4e1eae73f87a99d1e3a7a169c2d304f11e9e2bd8573055a185c1c6847507611e9610784d68ea307543c68b190ea11e8e38f827a8ccf199c33582768f4333ac67f469f8d3e2a1a3cfc85f0a12213c543816d08b91e7640d8b3310391dde54384490eed1e6e23c85f28f33153c45c47978e3e158c389424f94f613d440d874302722c4412747938a8a0ffa3c8c4fd03c6172a102c1ff15a20812275c4eb0589) (ReplayFast.packedGroup 6 0x256408c8a0495d3089c0b6820f012a0822573cae514fa308c45f839295c32b84572cbf517ee02c453e4a9b99da33fc54d4483893e120a4beca451b9115c6540893f0aa21472193c88912f908e619382390ae11b9e37286e704ed2b8e540851d168a1772570c0f318452b7627788031266207a56dca81125a12ea4c5c43508351cfe10c873f0c510b5654282711315046e08d82d5075505ae018816a8f4f0d4447787a695ab00f401d881e959f143c5674ad194f6043c01b4acf8b321cb2566c34700ee17fa565c33f1a2a34a2564c2dd04e92b1e23f8e7a958b0ccc57983349587079c35b4ac190d611fa55fc3fd06860ce403b8278957b24bc55e4a538b46294a55ec55111710cfe4a2833e8aeb25142ba4387928a0e1a315c9450c550bd64a282f485ef251417b432f928a0cba3f4c27108b10c7e53d89570fd1095e540827907fa095c18f47a78f4e09e255dc2dd156f09a41244ab586720cdc1cf827310a92ace7438a85075e3a3c1dd86811cf6255473b84df1d3d2ac60578a7c955f11e423e8a60955b2a1413884e500be0f8a158c47d056100de53d80370c3d2aae17188871501133e40184ce80a70cf402983328f570fd428486f88cab36c46e585570c6637cc32a8e070cb2386c3308e2f0cf628ec3d58954955300ec21448f99c06387432f86610cf615ec15688f908ea185c2b98e9f1d1e270451d8aa59c5e19e42c88e0e904f34642c285a1104d2a8e53f852f0bed10de24c843692f3080c251897891430fcc29984f70f3922760cf88a1113a258a310c4030c4209e239bc73714fd2a86543843502da1062411c8231632205254fc78713ee09dc54ec6470e2d21b66e8886d1ba52a6e68b8ce10c052a6673a8e7a932718844c948a39146228425e4a97900e143c42545e1950a17845a485e6952324b43fe84da905725147438a850b163454694833f1b6237146ed8df11c06385c715847f075e3a3c34086030c0e15d4304860b0c1a184473e8e8d1d4215cc25382ad105611d42d4855f1d363a7426f8e770c251ece54387b315a612fa547ca7d043218a2546c92d09411ae628486c70d71180646b86009327100c4c94a8b80be0faa53cc09514f929de543843502da1362250c94d0941141e6e885071ba529d631b871d0d861752539c9d314f5251669b82191a690b364a282cd14e232ba166c2cd198d29c665c8cbb15b6329a537cde91bce0b8c4438a8094db165c3964a6b950618ec3e38a69897a2d2427e47299506288c38f871d0d661ca413d4a3f947e12a2533c36506e60da45494a65900613aa2f4c17111650b2e04882ca8ba32a0c2f48b350ba1298e040827311b60e6c1994a61838206f45494a1b952a1c8450d85f094bf02bc53e4a5d82f2082252dcc950b12330c6628849194e15b2251c4a30405271e15989c694b30b7c4f789c7150129563ca8953145e0022529c1d304f5294651a84990bc11eee3dd82b30bd5293e7158e2d0b22383c30646db8f7a1dfa314c2011582081a312c6290c4a342c6868d0315c233da332c5cf030e1732331c6db14fd0ee61dc8664874b0ee4331433f867e0e92196c32d198d25161668cc88ccb251433243af928a3a021d6c3ad0fda0ebc6dd4a47875a36da522c3ad1b690ede72083b6944b02cc5124a3f88962a1a510c0b114f91dee0588a7c843329fc3bd821914f527760588a7c921b038451046438c862a123a8c6e30ea1051e49f8a3e826f0bb44ee40f7826e051a011c0f7004603a430f48b3812622ca471c90d150d22b64568a7e91271d9c44944af895e2a1a2a1c8830a851ac64b286b08d130a3c34442cb801a0b2a244c50d0911058e023816284a30a241284753813e238a2a0c6e10a8215741ff46a191061a8228bc51708dd05be371816f0ea607fa193c06d064d097e2308a7304bd162630d85888c2b185453d49d58dc227523b9c46d02ea1dcc1ed4a43845e089c47f4a3f8aa2167251ec4f5103d16763e38a231171029649084db040616740528a7a947738fc1db4a2194422a0a51bc787038d289e3238a18944b02d413a4a218d6618e42f44a198c6a08fa50bc23504f524ee49d8296942b28842e2451b94fe146c2e049d58a922752509c39706c9284605380ab04e9283e3e3877e941b29f40838aad02111986330866282c7024c0b188b0940b0e4c4a584c11092329a4ffc92f1501251e715847f928e38ec23f49df93be3a624fcc92d0b1921e6363887893ef1bac3748276823330e461b811914f9245e5418e751cf63a44340857b055a23e423a8617122e15ca4f5c9ef063224b44f549f59ba221846e949f39ba22bc46e946118c220ed24f7c88705be2a024f5c2df1501133640184cc8e272a242358af708e10e163898b270e21026604c859d17ee03cc611409994f6303404c8bf70709279e2ca85450dc2275206bc0d714f5146e598851a93bb0b7c54088870b7d26ee67b85a119fe34521f3ca8508920f9c57589ba93b715cc3d5c9450f5519de74f8572851b0a3454043e9950e05b433b407987c601e41f4459f94fe1dd42cf49d98d86190435e49d79112222c13b49d5911615a41ff403382fe0034147803301350e26088811307120f222c2cd1b0b0a33dc67f413b9036225c09d827a93a7081c55e81fe8e5f02ac016409b84ea026c016466b8a1e19ac276c4ed05891cae395872f04f5)) (q (ReplayFast.packedGroup 6 0x19ec3d44bc987a6051a5e3c94d152d2ec63408bb092c3089c0ea82048ee71dcc53d403f8c9a23fa015ca7d12c200ac085827900f600fc13a42d985b20eda5e2cad107f92f0e53e83c903e60bac4b0810b007e09e2553c19b154e066252dca5b16752cfe6ee8b3e978336c45d44bbf8b4234521a9c1831171022e0458352865709cc1954bbd87be3a225ddc7ef105213725dcc26b0bf12e264ac8cc317112be65998af9028d2e4e1cd8b92850f290c10240b385da12642fa81db03ba02cc143889116c12e5e0658b96958f2b1c5a04b8996762e225dbc2290411017608781bf00b91f066d4865482431f0442c881e823f30dc08f812087ef29fc1fb88990be10cfe2c1833e9437286c53f4bb581020ce2099c133024a1ada04fc9d30406027c17546f589ae18a40ed8a108203040453e456b96ae15aa290c6f50a41040603f82310201247e07a80e701e2247a020c04101a1082e10582089767086428d4a19898215aa48bc6df143120ae6058c95122e1304002882a97633a7c4aa4ab39ba2374c4368ab2975f3a3c1db89c0975b03f42e64bab94fe1b842ca8a53025b04b42e6435981460d625d4cdc5173d2d965b28a7c869b388c712834d06a70d4c5494b819b7a160c5c04ba79c5e380c51d8e170772251c1dd47a79a5a0e1a310ce970c423a621aac3550f4d24de24c8275077e24da512ccc3167502ce0598a25050e1a7248bcc0b14f6325426083b50fde156a3f6ce751c1e386c32f86611506380c33c8e17147639d43f689c11d2e3a644298917080a26444a34b9385e22e4a5d2c07706aa0cd25d1ca3b1c56270423f89169743156465d4b9f9bb62cfa5cec03b138914d62ae8534973724b44db8318973300f401d8818972f16544e34b958dc20c225c9c07b06652cc649f8b30972319144e786390e3a17525c7c6050ca92e362608cec971713043014b8999d60cfa2d4ce231c4a211c3d344758b5211d23d3c8f30f4d22a649f83f304f61f044544b878c06181a5c2cddb167e380a321c1290c852e0e65c8cbb12b20a0c368433f9c1e340c4138d2d070e291467f8d150ca237246948ddf067e2ce46d88657170337143d64b7f99da2ca22bac9c11da215d2409c81315092ca667b89bb19fe2ca25becd29067d285e2608ced19fd021e19e8053010d241e13683328aeb3a3c74f8573120d04860908a9286a332547158a4f108e0d4430589590c12159e2b385748c87190c50b4b7b8cf627043d4c7a912a92cc61f98b3096f313d440d4b778f0e22025bace97165a3a625b9c2ef0d3929be7028e17149e29bc7154a198c9628625b8c07714191a2602380930d112d362f885ef04322d3228cc51907ed138e271827494cb14045324b6f82521aca3c7c6090c15164636f86e104ed15960808a7c876729fc511856480131e3c00442c985920ecc70785910c212db6176837109592dae323823e96d302bc3da43c585da0f125b3c7c70a3929661768a5896cb1fac0854b598c76146a55eca8314461f145ac8abc8863166c2188a7c96a72cac5a94b5b994e2d6a096c12d07b52d8e2a882bb94460aea5b0ca8909321a745afc2eb0be92d7649785cc96b725445aa4b338aa22cca5acc2450b952d5e423827906a3388c1a88e24902720542b0823510261c325aac4c111d20ed25a9c0e701e22d3a4c8ce231c4a211c4c884dc95f72a0c3e28afa96a31efc28246d18da21b5c13d4b4f950a1acc2f282210fa6191413d4b318f3a13d4299402f805e2cc25a6c96f03352d2e2cc84ef0b991eae1f987aa962728bc5148898960b288c4564aeb8a1e1ad210ec20b043a081a572c6d7032d0a363df828c9567219c13d4a9990f6253449047f984161fe2537c49d1bf1281638f871d0f72219413d4945825e1ada271c3bf09c5185e30b847491f31b64152482b960a2baa32aca6f162619523f6cb1311f116065898ab287772c4c1d783bb153115ae5898a6f10550ed65828ae514090b265378ae5160a25141da87ed059216042b58e38922f2c4c48b4b4196260eea3d6ca6f16261eb21d4cae5160a0ea24aacb1312a9182e537860a8caf29bc32b448194de12020b9cae502e50e665378ae5160a25141cc43b394de2c1457289450765254657289508acf2b94582856692972b94582894a87272b941c940f395ca03ca260cb050981188e582862280172c140058cdd19e90ab658982ac88eb2c4c23a4b3f94de37c259ecb0519b52cee5828cd8967329bc6f94b37927e13ec2e64b33927e1e1228fc2bd15050fde28f83f708552cc601f802c965f2a242f98adf08d51e8e11d8b0a865f1c743d141a18ece24bc2cd81a085ef2c145378ae505ee182c58b832e920f2c4c30c8906965b188414188d69653345c6718602964f025453e4b238c061816302833e963f14343e385ca963b09bc19b4b1b8f8e2b6a58bc9f31b792c4e5898a851dc628d47724b139dc612947724b1194fe216442f83f3161b152c3e6cb0b0de70f6c58383d083d307a43e641a18de616cc2e6812d03412c2e2e081a10be12c2654087c10ae12c1666786e319a12c0e54384350d3d2c067468e2b158d2bfe4e08e8e900b2014403827695fb03c407386b315052bee54189cd0b951c160b887048c0f181c2ba466b8b32201c3354af594061f4c403850f10a12bce3e9885095730cec55c833c95e303e44284aeb95ca) (ReplayFast.packedGroup 6 0x2a8420c889b0a8e1f844b181a3034a15041ed86cb180e086437985cb0dc21b2203fca8702da348464a82cf059a002c6538caf15c215b459d8cf10c4a29ec753892d089638dc3b9880915de36f42c18a7f19c21cfc0a38af919d6388c68285850f4e0bd43298a7d1846160457785831b7a325416782cd0016329c6578ae10ada2cec67886251a4224b44048ce119d634142c287a705ea194c53d8a7f15f2388c39f8e3702da112c03f8a7b14fe1cfc147828905d60b7c24c85f480ff36a45228dc91bbe195c03f8da914f629fc57c8e230aa2051c67085831b7a10c46118cf7137620ac2d082610c062df43038db1162a18245d5860b0cb6381470e8e2f14760ee41848e0f14de11fc2dc407f89422484707839f05be19642ff8c2300fe20ac67b89bb0b42180c5be86071b622c543048bab0c16386c5378e2f08fe28ec1dc8ed1077516064158a850b161ac45df8b7d148e37246ef8657006a12844908e0f073e0b7c32c85eb19ee168430186071b6637145cf8bab1c3638bc51d83b90a3e086431481dd03b60f3c6d486090c1629bc23f8ed10b011dce6908c95059e0b340058ca7195e2b842b68b3b19e218945438aa11b520e9c1298a7e8dc326844bc451f94f629fc2a8892d1666173437484f503462a1453f8a230c9a146c31c863504f609dc3e98b950dc21784384851e8bd7127c4cc4035950a29fc2a88a23101216642ca86cb04c20a2401a45b99da20eea184ca7f144623844a687d710aa0fcc33186390de6146a130c551144624b43e385990b2a09dc31a86df057617bc2dc852f103d094e53d8147144605b449687c70832226c2a38c05150a1f843fe8819090e20844b182530482068c0c18a7d14f61544511816d050e246c49083db04c21bcc3bc83090ee61b2c2e542878ef616542dc86cb180e294c32685cb0bd61b8c4d082868fbf2a143268b9501021f7c19d8bdb969a2f6a603c2770d9618d427e4c0582da106444d81471c6e3a9c49687c7088e36f42c187fd08f6194c2438c050aa2288c54c83d30b7218e428d4c0594fa126439f82df1c1e111c3e3892d0ffa208442c85831b7a39d457c8da91a4217e41a183d707be2e0c74b8e89098233b468285850f4e29146e48ddf0cae33842c58bbf16fa36c46e28ed10f59300e28687129803284453e4bff8352083c0cb4bfd85d6083c10445f78dba0cbc2fb4bfb8aa21d9c28d4bbd8b162efa572c8a50d9e086403680ce95671c9413b850f0f0e0b5a469ca85007e28cc32688d30bc1096621a841904b205c41df869d04e918be36e832f0e0108fe317823e902704a440948f98dba294c28d82bd08ae25d450287b912e623e23dfcce109321d9c2a88a231da2383c67b89bb0dba16841c38a451b9218cc4568a53124e1e8c3018ab30f8a244c16f86051bbe22e473a8db10cae0d246e2833d177a1eb201aca8502da10d43bd85990b2a29f413b84570c6a1b7c325851b0bde086419782010406135c28482eb045e1adc01a8ae4884b18e421243b1925e1544511816d0ef616642ca82010432146c31a82770f7e1a842828a8505be12642fa438d871a0ec25a9ca850c9a2f8222dc9750b81115e5428b53123d050609f80bd0282116c22b4bcd8cc219e45e64bf98faa17825fbc3b717952fd628c852a97e71c5c58c878c97e326ec5be4bef94f624fc277899497db0f742fa4b6394fe1b943b38b62976f083c0b08bb697b311f45ec4beb81e615b25f4cdc91783377c59e44a785da184a23ace7d1d1a3a842b984a7071a11d41d84bbb9782380a306cdc91bbe195c32c860c975f00ec1b880d0974f29fc37282ba970f25547158baf1d3d184e24c85f48c1b371459e8b9f1c362e9a2afca7f19c216845c3447588ea157c74e8e750c250b2630682c9177618425f3cda916292f9616f80dd06712f5e22f8bd68b4f0364069861f00da169a5f1c94d15212f865428a330fba17825efc95707952f7619c833b146a2f6e13985e097b329ec186831508f21fac06b4bd78d4226da5eace1d1c5d072665c81c919752c562bc8583173d177e4968adb162a177a5d0cba119712e5e74b89931d312ce626086d199721b4465d4a159c062852563cdb11bbe371459e8b9f1c362b1a165c1db0269004e009801505951eee40080cd0f7518ae0608b96806700440078032875b18ac1d642f585ea0eb2316c62b0c590e9e17a862c855b0ab41d3438d855a0e3232bcb390cad2eae59c8e08967b2ce4703432d865a2cf2166c2cd16790e1e69783869677331459d4b4d894a28d45424b4b975629ea3e6c7cd14f52c465888a7a966f0afc5a641a1834229ea55ac7df15692cce5a58a7a88631dec2184ae983aa2ba258fcb3714f52b3e4018ace9577226c58f448389062a2223dc435113611ec21d490d81de243252aca0914a90a7e404829e92871de44a1491792ce245a39fcb3315011bce371873e8dd31bcc53d424d849a2aea255c6e912ce192c255413f92de04fa537ca6f10d52b1e7178e031476385c4e08e2b158d140637585690f0e10e2275c50109d52e3e5228603171d2e8e53d81750d66153437942bb857629fa50ace2f1c2e2e8a4a1c943142900fe5198787007d28b63c386dd0ebd0026516800897a734543024995932a29ea5e8c5950b3209da5e7c6591c3619847178bcd94762f2e7438a85150639d426f8b7a8f53)))) (q (q (ReplayFast.packedGroup 6 0x2a445f1839f15661bf42e485fc813f2a1c2258a7f088e01fc0b682c914fa0f741ef8445087e288c3e38351013e104c23a435194fa24b453f878500da288c3a586fd0f8e177c39f807f041e2a1c223816d05921ac41ee83df0ffa112c31480950dc6076c4478939045e1f7c2ea841306a20e7c269803115aa0efc42f83988bab288c5b984190662226c13e8c068b9302045624475841e18a404a888f0ff208bc3ef82df0bf2037417f82b087330d542fc4351845e193453f89230f5618e438e89cf114a1e342ea8255137228a451786cd08561162164ce89150e111c2c18dbd14fe168467b8c95059e0b346708cef1a063464005862700fe329c65782c91d4e308c079856d167633ac4dd8387075a194c1a8844717c612645488a7d1c1e112c3fe8ea70f0e160c6de8e370b4224b43e3889b086a20846d48e7510b220c45228dc91bbe195c3fa82df06862e0c26086030c0a36c46e28ed10be61eb418388131d2d0d4620c83510832111421f82df093229f4593839917c612645488a7d073e1ff453f892d15f217fc2fa807b11be17221cccbd90be50d462c185a1192a0b3c1668cef1a0634640058627070e0eb43298a7d117e308c5f18e0f125a37e439f878509020ea403686030c0a291c6e48ddf167a386c32f83511b52083c15443518e7e30346fc8a7d117e308c5f18e0f0b0638dc2d08ca71b6237145cf8e030cf2385c51d8351077211fc76883ba85933a2454384471c6e01fc225897f08263a9c1648a7d041e34843fe85831b7a29fc2d08a2319c233dc64a82cf194e32bc49687c70c5202540ee81db111e0f3c1178da90fbe126416f85c915c215b459d8ceb13762df46d88dc5173e308c7078583192a0b3c1668cef1a0634643d38a451b92377c5d58e1b0cf212740058627075a194c32b865914760ee41a188bf041e329c60683a90c06181c304860b14de11fc1d78e8f0d0211d43088399197232ec5c181c510b22b543b942c99a4229fc2d08a2319c233dc64a82cf194e32bc3e38df90e7e177c3a58c0d15c215b459d8ceb13762df453e85831b7a325416782cd19de340c68c8d210f4e291c6e48ddf167a002c31383ad0ca6120410787fd1c6e22fc314809503ba076c44783cf045e36a46d88dc5173e380c70e865f0f7e383c33c8e1714760ee41648c2292ff027c54384471b7a160c53f85a119ee325416782cd19c233bc6818d190016189c69087a7075a194c3fe8a23194e32bc49687c71bf2177c3a5848115c215b459d8ceb13762df45238dc91bbe2cf469085831c6e1f1c75388e3083236a444d8e751b62258c6e287ef173e130470186031c3a181c32f86090cc2182c3078e31149e28ec23f8ed1077524366e28e750f59237e0ed83ce85530aac15480ce89a701b45ef80d901ca134a409c3d70bf11fd649687c70bbe1e1444e86390c822b0c45145c989321b8c1078a7f14461f1c57c85510bf209bc175816b12de17bc28d852f0b92207a3efc7fd125a25343a887db8ef21e6647087988ef30fcc3bc87b08593329c64a83b506a2180c23f8607075e1824747860b0d020b2423a47bf91be1d441f9827b0ef314243fa409f94fe168467b8c95059e0b346708cef1a06346400586271a421e9c1d6841914fa01fc1078a870f8e29fc511809f0ffa24b444d8435090e2084107894d153202943bd822f0a7a1d441f983d30f31027e5b9809f05be126444d87fd125a10d441088591732325416782cd19c233bc6538caf0c520d0c0ee81db05d62e0c04d8ae1144a008c2b68c048ee702541a183c90b4d1c0e22f82768dc3036406b803d06ba11ec20c428796321c5a122c7d7153d01fe53d892d00fe166c53f899509ea051c2d981a317de1d9c2a88a23050e2a1c22586dd14a61b3c28d85f1045609140598a850c9a084c2f386cb0e1217f2120c6cb12fe09da059c14711be0904115873f05ca1d9c57c859b0896111c24c87fd08b2214455a89050a260204516816d0bfa1c9438180b312e62cc22dcc3a517ed162e35986cb096d069640181a515090a1e53d807f0b3632541678ca7195e2b842b68b3b125a1ff426d839f14fe1cfc57c82870942160453e4287925a136c53d8147048e166c5f78af90e7e26045248a4b073e38dc64a82cf059a002c6788625150e112c67b85a11a0634642c587870dba0e7c2258447150a234c22f864d05be1f7c13b86cb0d920a1c3ed458b9b7a128453e8c2310560b7c6768b7f070e0eb42c58a7b0e7e0b7c36e899509ea051c2d981a30aa21d9c58f8af914462a1c753844b0bfe2b3403d85c114a617c40e98b110f7e09143dc8da913d210d412c82a5082a15644ba458b950a117c32686b104ee17f4040833b17b60ce22c0c2df0bd5153644d8820899f226c21a8546881f153447088b887633a5c74c83d7174a264a143cb4d050e2942184c481167a2f3a143c2730e1a020419d41a58a021b2c54288010a02133c3c3864d14661c94409407f950e29ec225816d00fe29fc0a381a514f60a1c14d829d05d6129a143ca7d14fe1cfc17284990d1a0c3423941a5950a069414d829d06c60bac35883b10402086428f41a594fa2a1453d8a7f0aa2051c5118a870ffa24b43e380af0c9a06945428a7b14fe051c3fe892d0f8e16642ca86cb14fe1544511816d1542106444d890d1032121c55e85cb081e0a1a0d2c16d14f6) (q (ReplayFast.packedGroup 6 0xe3c1ef83d7159a3a2474b8b888dc314bc2f746cd99d626ea2b5c509115108d62b58a88839712dc11a81cb04f51ac637c850907e9157e67b855e8d03025453e436185162a820e6cdc91bbe2cf470d84811d121964330860d1b622df454d8e2f098228ec65c8cbb105227040e68e8f16ea2ec2156c2ad06c1191603b81088c2300d454145d59da21eb22e4c2eb03a50d6614d835886c70a6c1b182eb14b9169e33d8e0312aa38744e1456b806a2a0a2a6c55114f5147e53c897889a71b8c2fa409f813e29fa25dc6d70d6d02f61f980bc895b0e9470b867b170d03a63c386dd01d10e663038b1486b30bac1ac411f823e30e21a9c38707590d462878a6c85931c1420c419784e6230419e40b3901a258c25d407f8cc628f201ac035150e02cc53f8035150e01fc0cb8a7d125a11243e38a8514460bb404b839503a60b2414d829d05d50b263fe88b50e9606660b284190592226c3f083f2832f2a1c225807f08a2112453f81970b42325416782cd001633dc3138035150a137c3fe85831d0e36f4424892d1c6e33846778d031a320d445488ed11292254c53e8c23117e03cc2c48a2519d626ec1c383ad0ca6066460683b50c0618145238dc91bbe195c0e9835308260e6448d8a490dba288c3e381db03ba1d241e788a50b4a0fcc56a8821085227a44b787b90a550e665eb8a8486a7383c7538b031b5236c448641999522254c4a486dd14461ff40b2892d0f8e16fc2a88767115a29242f889270a360fcc3dc835312de2b544f489c9054a070c0cc43518fe629f2130ce2b076d074e04a8bb6806b29ec53f8551144600d4543807f08922a1435887fd125a112c191826106a21d9c36e8995124e074c28d84f504f611d459843518d621ff453d832304c2288c0b287c70732076c0ee868508320d442a0835288eb25cc22b439996d229f21a8c4191136133c603419794461ff4542892d0f8e25343ee8799032d0c8e1458b0284a729bc1db419797c2215432283f2806b29ec543807f0ffa05944968a7d006a10c42508921073e29fc39f8af90b0100d653d8a8700fe1ff42248a8502ca24b43e3844b14fe288c2a88147006a166c54885bf0ece16cc4ca8b1f1292254c52481a302ea13d41a988f8806b01fc4248c9518162b842c48a25059e0b346788cf71a06209c00586251a421e9c1d68a87125a1ff453d844914fe051c5118c2314fa2a1435881650f8e094c0d48a7b0aa2288c3fe844902ca24b43e3844b082600d428f82190de61bd40cb8b3705120c8a129c41916060b2444d825310b21f841a843539446226c21a87e116610d462ad8392864714bc2c742c982ca1064581854c84b30fcc57a827a8117291c6e4407f811601fc54380b2834b106412c854c817b142442840b395d229f204fc5510ece074a045ca8714fe027c05e82c914fa2a1c22587c714fe288c05e87870dba111c0d28499013e0bb43fe8445087e01fc4968097072a022c1b78343116a0a2c20a8413042e0c8c45383490d9e266c0598a7f0dba288c2d2876717b217ca059c66312c62b5422c885113d227b44a489530a12083c3dc827b063e02cc2f7408b925624b453f878500da288c3e385df0e7e027c543844b017a1e1c36e8447034a0e5403f809709320bb43fe8445087e083c49c86e101160a6c14e835d05d6033c1048ad501ca217c1a8408b925a1e1403680970e7e083c3708111175e288c3a587c70bbe0e5424c82ed0ffa2dcc25683730832022c44d85f912c609ac1488bc3094d0b2653e844b06a60bb43e3892d14462a14326845f072a1ac455982c90df90d4e542864d146600fc46d85e08647288c3e388b9028e01b45ec80d706460d143f54217842e0ac21a8c355067106963fe892d129a1f6c074c6410e3a2fca05ec09f14fe01fc54380bd02da0d640ee81db0d0a257c051820f05da2dcc1988a7d072a03a445a873e817b2a14326816d06b207740ed868512be24b43fe8474813f2a1c225892d14fe027c05e81a5150a117c3268a230f8e0d4416f86b115222acc1cf82c886a329fc04f8a85017a117c543844b0dfa1ac455942c98a9217f445c808106922f720d2c1a511a6136a05ec09f14fe01fc49682c90ffa29f4543844b16a60b7c107816d150a193451187c7012a18a444786e303ba076c11780bd06a22bbc1cc435188ea104c1e7835309a62d342f98315060e0c3423c847d0bf2019c1988031032e036c04e87ea85933484543809f1c6e29fc2d08a2319c233dc03f8c95059e329c657892d0f8e112c6fc873f0bbe1e143a58ae10ada2cec67589bb16fa2d4c707835115de0b2453e435194fa160c64a82cf059a33bc6818d191a421e9c5238dbd1b92377c59e800b0c4e0eb432884811c36197c3fe8ca7195e2b842b68b3b19d601b4107816d1d4e2a1449687c7117e0254314893903ba076c1a88413079e36a46d88dc5173e19e451d83b90ad60a443f78b57143115ae1f98ad51846255c1d4856a89a708bc542864d0f1a178438a87ab07e61f4c420881f128a0cba1a9c54f0e3e0d4a23ac22f0dc605b451187c708322a8444d87e1090e2084299852f0a9e0d4e1a987168733083c0b688b30c5207740ed84e286a305b451187c708322a8444d87e1113903a6018802d01d2169a164c20f02da22cc31481dd03b6138a04fca7f150e112c0b682c907be0f74358809f08be) (ReplayFast.packedGroup 6 0x14c0178a85140e2a0c48b82b30c9a2b3c2878a7d14f61ad404a822f111d071e04a888e80a7014c54341418ffa20b44104053846a24ac690802f192a0b3c6538caf19ee0b340058a7f19c2168467786271a0634643d383ad1da2014c3478c23197603cc512856d19d613044dd855f16fa36cc52385571b9618cc32b832b086a136411a802f1da2014c690868f1976329c64a8c2301e615b4260855f14fe33841678caf144a33ac4dd8b7d1b66168467b82cd19de340c68c87a7148e155c0058627075a372c3198657065605041b08e368283348453f8ce1192a0b3c6538caf00a61a3c65d8a2519d626ec5be8c2301e615b4260855f1b6608d4017892b15123b442d08cf7059a33bc6818d190f4e291c2ab800b0c4e0eb46e586330cae071c753887b1c1e29f42c18140865724ac0e342c183ba029c10241c79d4e21ec7078b45045e29fc6d48b151756386c32f8679150639d41d28bcb147638dc52f895f040629ec10c8551038d02a659982b2811336f42c1878e80a73b4411a8887005e21ec5a280531216240c1b08a7d1c1e24ac5428a070c9a0e5405787f90656113414a8a13150602245a687c714fe0b0419980810e2e14bc410889b09b1014e53e8e37046a21ec443802f00a629dc11a8ea710f6383c7688a89005e160c0a08c2281132a0c38685e1010209cc531833b0152022428584d886573a9c53f8d21150a0c846118a7f1506288c73a85a119ee325416782cd19c233bc6818d190016189c3d383ad1b5229142c186511b7a37246ef8657150a329c65780f30ada2cec67589bb16fa36c46e28b9f1756386c32f8679074a2f2c1db8a6f0c1618242af84c1105632ec3f78829117e1a4437c83a9109e2c4c2d243218c9a1c3438a8735030214bc35841c58a7a076c0ee86f482832a1454184df1cea29fc2d08cf7192a0b3c1668ce119de340c68c800b0c4e34843d383ad1b7a194c21a8a071d0e329c65780f30ada2cec67589bb16fa291c6e48ddf0cae1eb46e28db30abe13044158cb91976025429e888f155202740e281db0281071e59982bb0565014e71b8ea71da229fc2d08cf7192a0b3c1668ce119de340c68c800b0c4e34843d383ad194e32bc6d481c707362a0c73a80530ada2b820e3ce37038e308a029ca8509be29fc2d08cf71a0634643d38a4519c2281c3268e87167633ac4dd8b7d1b62155c6e586330cae0cac5a68e0f14fe27cc16087ad0666014c2bc80810abe1c5c19084c0865729fc2d08cf71a0634643d38a4519c233ac4dd8b7d1b62155c6e586330cae2a1426f8e0f0c9a3a1c38687150e6a17840c085070f5a15e43e98b390abd0c8638f8ba0838f29fc2d08cf7192a0b3c1668ce119de340c68c800b0c4e34843d383ad0b0636f43298da9148a37246ef86571c1e3b446538caf01e615b459d8ceb13762df46d88dc5173e2eac70d865f0cf228ec1dc8bca80ff218c502402f951200bc03f8234832f0a2c5b6402f805e111c543402f94fa2a1c0b68445087e08d45448887005e1e1c50584990bea11cc37181fb03ba076c0f7850d1106221439281971106221439287fd14fe1e1c567809f0ece154415985a50b82191c4b7856b080d065e53d8c0d17b237e40cb86851d4e221c24c84731da22a0c71b85831b7a36a453f85a119ee325416782cd19c233bc6818d19194e32bc570856d167633ac4dd8387148a37246ef8b3d0016189c3168653090222fc442888310f614340f781f303f61b8c19087c71106221439287fd168a05b43c387491202169445281c707e6144c284882115aa042c13d889b12ae1342190cc231296180c3028db11b8a2e7c3f68e8908be2aca0cbcb6104fa065c3a941a5927e13bc21d402f846a00bc54488870dc612642fa402f846a2a2403f802f07ae08d4544888710f6240c485892d1106221424c84730a1a29fc25381db03ba29ec5058a87088e05b43428a8308322d843cf87c7113611ec13e8753006206941908c070a26216427f884b07460caa1ebc02f1b522a2411a887b09323b447078e37110e11cc64a82cf194e32bc570856d167633dc1668cf11a06209c00586251a421e9c1d68a450b06194453f8ce119d626ec5be8db10aae195c5438ea7088e10fc2228dbd1b8a2e7c5d58e1b0cbe19e451d83b907ae36f464a82cf194e32bc570856d167633dc1668cf11a06209c00586251a421e9c1d685830ca229ec2af8a7d098202545ec8cb919761fbc6fc81c5132218321ebc6090c1629bc23f83af168239ec73a41978566144c26140b59cea2cf470d865d0cc2285203fc887150e2a84144828f05d6184a017ca8900fe08d45058a87088e2a0c3e38a8702da24fc4438499094e29fc23981dd03b6288c2a8868508322d8423d80b509ea22542898a7d016a221c1ca868d005e0c344818ae306aa065c20641cd89ba38aa03fca89046a21ec24c8ed11c6e221c6908a871d4e111c21f844502da11cc2fa87fd0a1a29fc0ee81db0aa229f45418e750f8e1bd40e687f9142209bc2fc830700fe2b8a0e6c7c70a1a29fc2a88a7d1b7a160c2d08cf7192a0b3c1668ce119de340c68c800b0c4e1e9c1d686530932383c6538caf1b5229141eb8df915c6308c079856d167601fc71185f907be073237aca87079e2a8203fc8ad0f8e29fc2a8893f11ba23bc03f827a87af126467b8479060e11f41a18a930bf2))) (q (q (ReplayFast.packedGroup 6 0x2a1a1bdc28506f5085e1c082168fc31f8454144a7894e2a22191c323150d0026500800891e32c6c5404477951211dc2fa408f80d6023a143c2870e2917a614c85e88f77031c3dd42d385a6388a00dc01b0032256246fc021003a2562469c06707c5232e31a83bc909b08643b3884c8bbf177c54045b99c362e7c2dc47a3825a1e8a460ca8709522b4c2104531969a14c2152c9fb054916e673a85b891731b8c5a685f48b73383c33c886b0b7122a639d84a88497092c55b42d39c4a211c16945a38b4629fa30ac10d0c29229e29783848b9f2c1c40e45a38a96168a1edca870e0a219a034c7670b9e0f6c27a854b0d6501960348064913b10d45ce4249849209d244ac7b90dba1b12438ce1d0cbe198433d857b055a185c2b9886f9d3e3a3c4e08a3b093a38ba436c1650835219e44d841890cb14345974863873e0e5448e484f944a16c452d48278b6a12fa40cca8b07c5204e21f84450fd51fd63de89888f5b2a1450185e08d630e7c4a683388823253420846a394fa024413a80470215191603580d6837f16d435141bb94fa0434322407b950a06ec0df869304d61eb2009c07b0025066e4b7863b033507a60c581e904f517363fe88a0863b2a2424c847285a31ac443782d080af086410785cc80a3015c028833886372a0418e831a8fe733ac68288268fdb007400c807707fa0ce23efca8514062d4a3edca7f0eea2d623dfca7b0aa224bc1ed42dd85ba09bc2fc408f868e01dc086808e8f5b021c1f246199d3e15cc30c47ab89f227c4345440f927e103a3cfc94106de02ca3c7c4270835078e27e85cb03c614ca0b7cdbd148e05ba3c0c85f1479059e0b386c48eff130c1c3477394fa04345b8475394fa308c45f89508e4f1c9c34140899b52022230cc6190c2e0e3237eca81110a1bf21bac37511f91b263ec86c88e5710d4478468f8d1e2a0a36fc49904e22e4c2da46b18f7221c416846a990f62f8a016c09300591a9624086588373059434981b88d4717a413a462f8a9e18ba15ac2b50c150d7e1af80b28d2b24fc507468f94461a3a32acea70ca91a462a883b28d1f2a0c4f88a6a8c9724fc27c843a8c7b21ec3cc417b8b5a27520bbc17b02ed184e54284991559182e08983aa8bcb3a9c2b942c7858e1ff443088208b2f277c74b457194461f222b5c4cd0efd157e4f8835e8aaf125c549454d950a1264473435f968a221415984cd06bd14960b2898a89ff288c60342fb86220bec23544e7925a1334490437b886a0dea16aca8509320b520bbc17704e9135e1c88364898733846758bbd14fd12de5fd8a7e889736f4329863d1ba2374c4368dc910ce291439584079a2a0e1a109c5e51656084a1ebc50310a10e8e3928350805f00bc5434269948a2fa20b7cdc902dd068607086390c5d05be707816e833329ec2cb8bee823b1e0438a409f950a259c32584b6805f29fc1d18a83005e112454284350f8e226c511841306b2047436e8a890c22221c56b8883110a2d143fe809f180e20845cc819904fa14bc141854f0b4a101c2f78219049209a44b78694813f2d144428a7f14461b742288449150a0d6453d87670aa22d8c2cd809f124e146c2f882b3100a26540d080f908ae1f4c4b988510e7a1494432890112a6250c3dc43a386b204740178a890c220e8a054ca7b127e02a21d1ca8314fe2d142258885110629fc5418449150a117c5eb872507ae0e8c159444b94f61d9c2a88b630151101e2e48a7c87af2b5c5ff43a3807a139a1b0c4f50b9d0d662258a86823b00bc08e8449150d0cfe53d8c0d15cd06b673a8e0f1c36197c5e6411d950a29fc08e8a83122e137c73a8ed1005e2a1c2288a890c223a9c4248c9515c216245128ce119d6168467b82cf059a33c468188270016189469087a7075a3a1c43d8b45056606b45428a7f023a2a0c48b8a890c220acc0178b4502c20cac53e8229058218a40ed86f4835b014c19581ad1c6d0c865a18570835b06b453e4205853a0d620dacddf0cad06b605784d682df36a42c18db11bbe195c5c0411d950600bc0da8161067e047437181ad02de081c4e9821914f629fc2a88a2107ad0476543802f08922a140da833f08a21a9435186a714fe168467b8c95059e0b346708cef1a06346400586271a421e9c1d68be11d0e3a9c4248ae10b12289473a8321150e00bc2248a85036a0cfc5a2888502c21a943518a8914fe10d410286cb0d3e09f408e80fd05120bac10389d307450816543802f08920cfc5a28a7f1446221c10243218ffa33846758ed114fe168426f8d2100a638dc481890f12be0c844278a5514f628a4297889906c10f5e5a28bad05650e8e10c83a2840b2a1c21a816114fe2a1434f828f05120bac10389d3040a17d410c8a7b0ef628d44638551025a072a1b0c55105790cfe3088a8885af232c47f40539b7a33dc6d4833e805f014c01786dd14fd08d644d843501631f1c40c402f950e05b402986e3046a2d14017822f040a274c53e8a7f016229ec1eb86df09de0aca017c235168a0d845438053005e2a1450382d7080e0acc36f8a7e880f03e407f840714f90d860298235168a06b41598a8702da1b8c1b0440782da29fc1ebc6e30c521bcc10783a38d5229ea1b0ca7f065618a453e4053846a00bc5428a0700a629fc542888511062acc22f8a8286570864107854d1665014e543823514fe) (ReplayFast.packedGroup 6 0x1d5401187591046083c3a389dd101202d413e80310b5a166c4a687790ac629fc493871f00da2a7c0688889070502d6404874d000e1d5401187590b5a16bc4a680b4805b25342d685af0ffa1de405a8563006200b42898a7f081a1c7c12240e3891e11da05ac8230ef2158c05a82eb14fe000438f8a9e816b208c3bc80df08ee2d343918a7e80672a240198023000e1d543a687590b5a16bc53e8ae90872158c05a80e3150508364eb852481d70cbc53f40e3946619345018b6f113d02d63658a828067166c53d40239506001c653832d184603cc30d8caf109e33c42cd8c0d14fa29ec45f875316aa33b46828585001618942d785ad016a008c7438a851c1e1d543a687590d962a24574877f165239d453f8ce1075a289c30289b7148e00cc40286c880673b4432682df09be12740b689110566083471b8dfb01c6137c27080331b521952071c2eb1da217d449583591d4e105c3e040b5800226dc0118a851506117c53f4023816a29f440780230d3a038c24c8a8881c70b74180831c8047203c465880f016a166c53d820f14fa27740b688b10062008c30f8111022603ac07185ff068a106c24c8a88919720545af8a88902b1264544441b82da106c2228814883705b420d85ab0a1520562858418901f0b7c544460599ee168459140b5901e001c653832d184603cc30d8caf109e33c41ad859b181a29f453d88bf0ea62d546768d050b0a38dc005862513ba1d746768a7b093a383c0b68a891da22ba424c82df0efe33dc59485f508e60eb467f81db03ba29fc67083cf0b6a16843018da91b7a112c3028a450b0637246d88ddf1b8a195c5cf8ea7083e02d4222843f17b237ea407c007194e0cb461180f30c3632bc4278cf106b6166c6068a7d14f622fc3a98b5519da34142c28e37001618943cb89dd0e9a1d6421384350866104c5418e751b521dfc753862d101e00743108a891da22ba424c82df14fe33dc59485f508e6168467f81f303b6077467084790b5616d43018b6508961814289816f0e623a22407c79707fa29f42cd8a7b041e277440782dd09322a22407c80f004a187c1e483431511203e54482eb09320b7c2fa434389320b7c1a1479793ba166c53d820f101e00da28cca7f057a146450f89ed12791c8e40a87970f610b8e2a1887e8087010c08542418b920a740b14007800e2a041208a850eaa1d1c0b68993121d041e28685f2811f202425a4007800e29f44ee859b14f6083c56881d3020e08a4171898104822a143aa874d02da2a240ed81dd14fe12d406b864f02922f140478343119e23444a1408f84f20f2404787230d460a1c16e40d7950a112403c80d686b72624544410784822a1424c8a8881af29f4542844911a609d43518047021a06e2003ca8304822a143aa874713ba05b4544859b14fa29ec11481d314fe076c0ee82df093217cc25a810704822a142248a7d045212642d5847908fa166c53d8a7f041e1ff43aa874713ba1d740b6835b071e2abc48784270a161fac00389bb01ad041e083811306f21a8c06b800100da232c4db410784822a142248a7d045212642d5847908fa166c53d81d303b6077453f820f13021d544ee874d02da2abc48784270a161fac00381070d461c8c04088d30c9e1c5a4ddc723137516ae1ce85aa915710d41e788aa937701b415e49b9966a207a4ccc8d305ba05245e24981930207545444981951227740b68225086229ea120c9dd02da2a2412081d5044a10c453d497f8886113c549454394fe152c49342418eb229fc54189170a861f742d685af13ae09022a1c981150216b42d78a7f0a861b2c54145438a8625fc4db4993950629fc51188a50b4a1ff421a83f315061f1c44d892d1041262614d829d05d6129a4c0ced11c1e33dc544816d05be12744c08e370b5a16bc2cd8a7d184629ec606822901e6074c45f8a7f19c2186c0ed81dd02e6168431182cd109e189c67787f319d626ec67f8387075a26241e785b51b5236f42c1844b148a37246ef86570cb2266400880470d4604344c986cb1505264e4bf82770a8637ec59e8e1b1c5e28ec1dc8ea713162f2c20984990686264c1e44999951229f42cd8a7b14fe1d642e48001136e245c5414993829206e24c5cea7121e2f2a4c4ca8914fa166c53d8a7f0eb2058c2e48001136e245c541498195120b7c4c0836f0b3629ea4c0ca7d0d1a0a6c14e859b0b9229ea4bfc759122e2a0a1b1c22905be0e541b188b492f324b405847e984e61fa24aaca7b041e0352162c503058921be7018e1d0cbe198433d886f12a9257e04a853c92a311fc24e8e2a92970b6c45a44f18cde13c24a1c64f02a21c324a0cb4d093210dc110493996c60aca495cb4d09321782457c59b1496254c434476f950e0a6445745c5927e28744f6876f0b89243e5438449083d1e8e5408a7b0b3624bc3b385510f4616ca322ca7b0792191413c490d8a8a09da2e7c5cf1041155e248855683b3075c0ec85b4915705944554903917e29f247ec4f90eda175a3cfc2190ece0802196c32d19720b341678c9515b232ea252ca85094a28e20f1c48703c50dc61b8879e86bf0d7c54048f9915a2b923facc0715050d8e14e8362865724b419543a381820e8a05ec0e10179068607a81a08bef17dc53f472795120b942fa426784ce1c9a364c9650d9114964b287f486a319cc1a843818a4a)) (q (ReplayFast.packedGroup 6 0x4d404c8a81125a1ff4543841910ce2a0c02984350f11014e6fc85831b7a2a24265800b194e186c657884f19e2189467087f31a421e9c1d6865308362df45238a7f0b4207547078a81150e3a9c7448ed1150639d4029885309ba18346d88aa11b51014e653861b195e213c6708ceb086a014a09aca81125a2a14544846905de04d460040858ef621ec546402995122a140418a810052076c2348aab15121c4c286877b150224b4340808514fd00a63bd802915120f040ea82eb14fe018c017877d012a29f209aca89150a076c389850d08d22aac3bd8a810d0229ec53e8629043229fc3e485510f7e184411d85db025a068c13d86370a35021653d8a810f921df43084083950a2a1c2548417083e0d6c0fa8a81125a1dec543889b10122a245428a990106076c0a6813508d21c4c1f38a83155614343e38789101a1802041ca851512126444d802910122a041e083bf03aa013c1758a7f063a019c3e7850d017602b454184890f8e1e242468739010a21fc14188dd066e17e404141f5950a2a1c54484a906b6026430d8a81082e24b43bd8e371b5200a4404841f1bf23a9c265800b1da234846538caf109e33c431283a703ea07540ed804f05d6106c670844b00de019c5be87f31b7a36c43d385831532194c5228e0f0c1a12642ff831d1c4620640a980bb016e0e8c0aa41f595122a142348aab0d0229ec0fa43a3891612220fac63f150507c640484b4814b02940578a7c83972a0c37e87f4829f205417d8a7f0efa00ba09cc62d0d9104c617d802e814b24e445c81fd03f607d44ee81f10262029404a8a7c814b136444d882d10762a143e98a030fb21c4c2868a7b128229dc3c3864d10d20e8c49984670eae1d24052881b029e060427a83f1039504c645c8939150a1f640fd8a8303fa07d44ee81f10ffa24ec53d8131027214fc4a087870c9a1bac2ae818107fe2d3455585f4827329ec32a845f14fd04c63fe893b14f622e449c8a850fa61f640fd87130a1a2a0c53e80ab0fee24f44ee81fb150624e454288b90fb21f4c53d80ab0fee09ec28483f5027204c4231494185e620544ff80a4927b030453f87670dce151431c85c088c729ec4cb846307a11fde49e89cf0fee195249ec27b0a120fcc1fa493b812a29f249cc1fb151207f40fa81f1164e11a441184a714f62a04443892f0ffa02922e5cda9148a0c22233ca83169a26844d6847708ce172a0a7c14f1695244649788eb8aa2175a2e2ca490b8916e66fd8e0f1b52160c6d88ddf1b8a2cf42dc43099cea36f42c18dc90ca60c22467c6b30425232e2348a88917307ec54488b903f62a245418a03113e0bb457b880e91732a142538499101d227e54485f50c9a24aa364cce109861b22448c477150121de5408a7f14f624e43d1486d83f6300c53f8b2709321e8c55585f490472a2424c8476902b2a244ae8af708ed203e23b85f51502221c548480b85be1bf23fdc5450b811fde544828112ce0efc4a085f48faf1d9c49986690c7613e420587ab0cca151443c87c30ad51b563b386d48eff1dfc54086a9015e29f23bfc77f03f62a2424c84768f8324cc250479794f6253420b84a9083e202444d8933049e10223bfc7df15051d7609588548eab1d9c2a1471984f60cbc2b187188e9b2a1c4fc84be8e472a2424d84768c7f1cfc53f423f8c7e08fa106c277099a0832387c7c304f5115622a83f88ba7172c59285d28dd324745a3891a8d1718ec34543099bbe0c2236ac54b0dd11b361ac841e8d930e1c5c7440194461e8a1fdc35911810e261c483fb08021faa34ec1d103ca1c0232ac2770ff60d42322cb351035186609c827a8bff202c54245bd8cce2daa2ddc4970922155c28582168b6f3a3c33e86188b5f007c32245ad95aa208444d819289cb2a1422384e48b0b0acc5cd4469893211a20b8c171051e22420c0c71503021c32291c71711721c3a11ec1e7102e08f429144f18182133427842a590ee1b541524519950e16d43b144cb859a186c570444b950e16d42544439950a28cc3ee85e68427084c542441b83aa103653f8ce10d990e0e3238787068b0cbc14342d38992000c169432791d624ea122c5cb113621b2071c22f0f0e080a068c89b06b2107a05acb4d0932132c47f402d9512008e2d785ad150600b401187550eb202d413b87d70f7a0c9a05aca2714fd00ce44d84d8805b00b42cd8a7a805b00b45748a7c805b29f40198a8502da00b42f484bf05260bac40a8476805b2a0c01180070eaa1d343ac816d005a0d6422e8a0913fa2c3c20b841f1012226c0688033000e00b40b68359082e160c6d48e751d4e11746de88bf19ee083c74480230f2e329c196800b13ba1d74018829d1c6e1aa42cd8dfb18460ea430f80f31da2043430d8621195e213c6788ced16fe1894681858519fe0e1c316844b148a12046e48ddf167a21c47018b9f1b8a02d46d840d181a20bac53f8001129a03a44db8647050e0c5c38f87210e36102409783450275034644d8433084e20241078033150a1d543a389dd0eba05b4104822d043e03442dd85b70b7a146440d40d181a201b4122895506f2038c28540d194fe277415e852f01a2208440e8687007a034c3f58479091e11c21a2c93112522a52122c7eb08f2123c23840d192ee1fda05aca7f19c21812016c023000e1d543a6875902da208c016874d000e) (ReplayFast.packedGroup 6 0x10f4158402585be09d41758064804718cc3288b171b91003653e8a7f039e2a1c0b28023001a2a0a011ca870916130a006cc2301e6296c64a83e7039e2124260833f08362a1c0b282e3001a1f7c0dd8e0f150a117c16782cd19e20ce41c380d70ffa3a9c00586251b520d44244849d0046219c44d81b11c6e18b45228309184603cc52d83e7039e06a420d8c951092130419f8a8702ca11a419b8063004a0baa184cdfb1da20c22011c93308361d9c3c386e30a86008c246433999c21fca0ddc9ef05be1cfa06bca830376106c3c38a8702ca2a0c20b87fd0ece1b8c2a1802301ad073e0e78a82864f2a145198bf90e31073e61180f314b60f9c0068a851406106c6538787192a15b44158a870982006c53f81c911be32ec65c86e308be0d543ef8a851406073c1fe82df064e0e741c785bb067217ca1aaca810d421bf4559433988f211f454943278c9a17ac1aa808106720c9c19d43558d8a02d438f87ed0ab10c9e139892a85fb2d342b042e3883a1dbc049801505d506ee16f89ef0e7d048613a83bf120d024e543845108950036006816d150d01be570856c801b00345704067950e10d448740278ece154451181a08047229443285310f1900360118c9514b60f9c20d841d05fa329c2b684c10fde20a453f8c23105622fc1d48067001a024c037880907ca009c543848b0d0a048416f85d3096e2a0a090c933115e166c3b38cb919761b6436986e31502154424c82e3000a216409089590b8606ec1cf8863064e292450d42e395021544457859b0ece32e465d86d90da620a4371853f13d627bc5248a911292286a037c7670fde219c2618a830ffa24cc2a1848c80cf0bac03384cb0f65019e52d82eb08360f9c64a82fd194e15b4260882914fe308c41588bf075232e465d81cf03921fbc20e8023150e0d54404848b00de019c031893303aa0b8c2228413005e2a0410b84c7096e2a0a1aaca8310521fbc46f801b096e12641df8b7304de17e41fe807d15022e0c51183551611174e46f801b068612641fe8b83157e17e442c839f0fd114fe2f9850d14a5132e1498a86898f126406e85f889872a1c21a8418896f1ff43b3894d0a861ec2245c289051e0baa17eca5b07ce325442484c105fa29ec6068ae684cf217442d8267098e1a0a20ec00f002e0baa182c30105b90bf62578a5b150e11240ea8809060a0a3c20f889b15060bf44f782df0e7e29fa182c80914b62a1c22481d505d601bc144893305c50bf6499841b0f0e1b8c53f87670a8612343c6853111490b8e175800108361e1c371841f11362a0c53f87670a86078415e85450caa191c31a87150a6214aa0f0c71d0a5e122a0d8c29b053a0baa06bc3f31266107c44d881b150613d443f40238046106c52d80f31845008e06b841d150e0bac144835901ae107454384b714060bac03381e1053601bc4048499192a29fc5438359083e109c21980d103f607cc0f78a03161e1e1c371881907c60fac3278473015a0b8c354894d0ea20a1c540871f00461e5c204882905fa296c1f384c10ada329c0d885ab16c90bf60798c2285c714345418a7f0bf2130c2868a7f05fa0c141fe8bc5109a000c49988ad05c5130e540892d0f8e1e2439c88dd0a65078624d81e107c512de14982ea883b0d6425440d786b2035c01384a881af035c6068c9514f622fc5708a5b07ce0ed461143898b36253443440d78996107464a82cf012622c440484b714060d64006800f00222a1c24c81f3121e035c2d586a3086605241c444b7994e32bc5438171126612dc51283e7098215b40798c22883b0d64543841d150e202414784c2883b107421a87fd0985132e20d8a5b01e6308a261c9330b361b8c53f876701a22a0c127854310fe22942868a23014f029c54044b794fe1d9c3f7882901a20b8c54143e5801e00342da8a8687130f241c4826b07c912361f9848b96f221fa244ca8105661cfa234c2b30069119e54187c3139a0fc20e1c1c30d81118e3c0885f09ea19120bac9d70f8101a60ba80688837348420d8b7c88a732bc51243ff85662a421c3c41b070d0fc62e98a8287cf29fc67084c303aa181219bc97514fe288c25b421596ba29ea093ca691505015602a8558806f03741fe8215024e00da16aca8508a60b5218ec551025907de4978a9883eb18d415941359a063462053ca8909320b7c23940858c8229d2014c1f50052025453e402980522a245438a85010a208c0fb81db009e209c05380990ef638dc6de831d1512132c0058a85150e014c67b8a7f0b42189c6708cef1a06346469087a7075a39d4541882305be12642f9849d1c1e09443fe8da91266160c5228653026a37ec18382dd14f90c765088a7c83eb29ec04a8a7c814f02bc53e4085810a2a2401481f7150a126423b408595622a2401482df150a2a2454380290ef62a0c53e8095014e29ec3e08085104e076c4114085950a014c3fe894d104629ec53f8a890dc6021451588c9146214c422c8899115a2c42042c6e314fe23344688084826b37246ef8b3d0902196c3308a7b1b522a247538e891da234843068e1b1b6238bc5be8a3b0836270452d87a913e21dd427c8e971d32093c33288d6810b229c22c40839b7a160c5d44053951207543914029950a2a1c014817d02fe07dc1e04029950a2a1c0148083088e11245408053015e29f2029ce37010a))))) (q (q (q (ReplayFast.packedGroup 6 0x1654499889b049e21fa0cfc4770dfa29fa0a5ca89093205dc0e889b3136a26bc4b389ab12ca2d2413e8807029625340cf86e303ba07540ed82eb0e2229fc1df826f0bf21c7438f8a870a5e0d2413d850310a216d4460419f84fa2a2424c8a8708ee0f04540817d083e105c314889b12f213bc1078a7a8297201c13e80c115121264543814b15121b8c0ea871114fe1c7c38e83f30a1e215a0a5c5f508ee129c38983c10a0a2a04286817d083e105c44d897909ce052c3244177856e208c54388cb0a0a05dc544849908e2143432488f1033e2a043e384a712ca259c4db89eb101e23d417880110ffa0744382841f11361e2429987e114fd05de15b81d1136a26ac411841702ee2a0433a86bb0d9617f453f46bb8a1e1e1c35a45bf856616fa0bbca8715120044465841705e205da03fc07f065d157e4878417113614bc20ac7c7125a20821edc7c70abd0ade4d789b515121b8c0ea86d283a32a1c223844907ba2a244d989b513562d2420a82b717da11dc2388a810a1a1f1c44384a700220bc43fe892d0c922b6c05e880d006a21fc0e886cb0dfa29fa01ac3dd08ee2a245f68a81110e2a1c22383db13e200d412f826305420a7c13e86cb0dfa29fa0e8c50f087603f435d81d1114516de1ca8a7c867b09f454b839f126d0ade3718a87088e0f7c1ee8a89136626d44d789ab1692075453f8711056e14bc38f853f0ffa16dc05e839f04f609641a486cb10160cf229fc94d0a7d10564718a8707c20f7454489b5135e1054144828f05d62fb423b847114fa0efc540850d0bb225bc36c83dd136a2a24543844905120a3c17583e1082a2fb41df85d912de11dc5408a7d135625943c386d50dae1b2a36cc629043229fc28d8a430aa229ca36bc72515d51b5653f83090bfa15245d9862885930b2454346d38f0e1c32164c43505911b2653f855114461f6a360c4f91266206a0dcc4490371013e67f84068083013c02046a388be1222079c0f3144a2cec5388bea8d2318146578b3b047a32545f5432195021f1c51183210e7d082e311820a806f00dc53d41e18e3e07820b9c60502e51a2e6f08b3c8d0f37845d546579bc2195a341cddf1755008e52380228ccb291c6e54655948a008a328ca451b950cb61968cee8c870cb4678400b865a002a166c2cd19dd18fe1668cf08c070b3400543b5876a180a31bc3b519d9162657085888c372b8430d40f381e61622210c89b06b21082319c7d714f518c63218a8485632ae415844e98b2213a230ac7a314fd18361e78a8687071b941c145e3904e2a1a2e1c69114fd16ae2e18a808a2b14545424539852a256a1f2c3e5150d131e2638a84878b0f1454444f18daa29ea22ac61514f5103611685aa87fb287c4de437d818613c205ac49f016902f606f80bc86a7158c29c406586fa019211fc967047d0d463ff835083fb03841fe416182c2025453e41618bc62a1c0b08ca7065a2a2453e8ae908aa308c079861b047a33c40fe840d06a5178e2f180f31845178e5438161194e0cb45448a5b0bc633c467087f306a610345748a7c82c32a240b081db03ba1bd20b0c161041e08241148a7c8c1319a443c868a8a4b20041aac8890a49082e312820a85eb083c1aa420b84160bd2302c0f30c35180667b85a1026917ae086806b01b5178e0058cf10c4916b653e8c23117e05ca22accf70016189c31285a119c633ba02bc93f09de015a1e6c9330b361ba206aca7b0d0e03521d0c123079908ce11983a108a90fe63f285ac873b113c1ce83f8823b1e2c08e45d394062aca2e1ca2316cd16ee707886a8a2b126428a45b786b2111c42a458796be2a222b6c75d109514fe3fe87788a73153c38f88e10b0d149e53d84f90cc9006e65c8cbb00361b5c5ba43c38786103a028ca7d00ee0144506450593de2a2227dc77b0b3607fa274c2770c6216f2265c8a9150d131e32687ac89872e7c59f8b170c1104861cd812082ff2a1c0bf84be86931f0c2f188ef06922a02215c7bd04ed0fd61f983f51406142437c4267950e0594487411d84ce047421544c19cea39ec5a044b794f6152c20542c589d20b12251c64f0c9a1532220ca7b0b36265221ec4fb0a71107654186350df50e5e1cb80af05ca0d92209ca870516238a1fec0f50e6d0fae53f87750a4d0f9e4e085b687cb11043c743a995021844230850486ab05b4251433785d614f2158c33b0bf202045a6870c847b329c2d8845284171fcc3d341fd99c21fca0ddc8cf150906a610f820a829f10fc2228a9282730e7c2b240bb81be13d411e881702561ada04cca77066e026471b81bb03523a1c5428e7515061dfc70781fd03f6277426c8a7d1846025405d8a7d012a07f40d48a8509b2226c0dd81fb13ba04e40a78a7f095220241584139837607f40d48a8509b2226c0fd81cf14fd02ee605871301763a9c5438da91da22a2430d82cd0016137c5408dfb093a11dc40a8479092e29fc6708cf708be1f5c67785a11a06109c64a8a5b0c4a346408f83b502710cde0578a7c8613143438942b183f624cc3b38a8318061f1c2a381270fc218d415981470a86258a0e7ca8315021cfc60187c71106151c0e541bb94f6025453e41b196b6180a0d4c1a90eae07ec544882310d9004600b8011078106a6544849903fa07ec4ee88230bea2a044f7874c810f021c1f540d78fba280c54b40658422) (q (ReplayFast.packedGroup 6 0x1bfe65781688df7119c3e6854b0ded1a7e3dc82868a5b03443d8439d82562de2112c1d50efe089219ac7670db61bfc19a421594fa08c44174131865e14b2082c50f0e0501fe35787670dba059453e8845073e166c2a88a850a261d7c4808a8314461a840138917082e04142cd892f06c215442898b950a82020413d87cb047607ec03f8130820b09dc07c8215073a0254082460d85be2a0c5428b0306760a242c38b4d169e143c365410382061a4a03fc6af0dba0b7c3b3859b0ebe2a0c03f8901108218342a28793056e0af4383892a8c1b2a0c3b3850f07ad01fe35786dd0ece166c3af82df15062a1437d8a491496059420b833b08a209ec3e9860d0a8a0adc15e892b00fe1c1c42a89090f25183654286af0dba1d9c2cd875f1506245c5248a4b02ca201454186dd150a105c19d845104f61f4c42a807f07d610d4184869f03b6077430646fb85be1b7454287670e6a14c445244ef950a1d9c22b84ef065e1f6448685ec8dd71684203452d8a5a09ea36ccb9f0d0d122e4be848b1b51191649980f90c8a2b7227fca830f8e13fa348c5430a1a1bda2bfcdb10929013e675804e89df0cec0dd44e7800a294a24ac66509cd124e2a286ca8347068c4b1445b9716116a1ebca850d96150c0dd436b950237ec437419585160dac34640c98afe2a1a062ca830f8e288c53e8a8702ca15443b384ef0332133c1ce890f02162a1406480c50d1e06544b785c0873b24bc2cd8767092a11021b0c12502461a4219ac63b0f550cce0928360840f27c436041c1904a20c448e41bd951212642f9411784ca050c09f410388fa06f40e08a7d00ee2abc2ab839c80ef29f403b8117071e040a063c43506660f5c2e0407d83ba076c2da407594fa01d4086849280e301c403e83348187030c06382068afb325419e4495822a24421f3ce1b0cb638bc3308a3b07cd0f5643d83d4891f12542478a928adb1f642b640b194f615f406c80d5007a02c236bc809126a0d7448d46d5892211e423946d38c02338c3f946bb950e114446046519b621942348c76711d51a2e28986ba86771d5453f4335866a2bdc19d45c780da171c06a40a78a1a288c053467586b20f8a293c66916ed131629384c48bbf36cc2bc45dd824620722ecc8870be90b861708ac882330ed45c581191741162e45f817302d20e1c0e945899d2e278c74c456f9c1e29ba2b4c1b508e2195a11ec33d047a32522a9cca70d21139e5e0868b08e32c5c6e2445b97a617ea200c2190eca08021f0c50511950f5e31d8a8287832a1c34284b4808729f40878042869f20fc41b88208697162c542433d8b12289459d8a7100dd07fe057822903fd0cce3b5845a847314342374169909228920acc8491715018644e8061131d052e3498bb90d260d2c1a78a6081ff005453f40fb802a29fa01ac4011501005e5408a230bb9005600a8a89002e0b7c37e40179512052c2b484990aba04f40ac80fb010226cc4d58b490be614343fe8168802b03fc07d8a891366259c4d586cb100a09f400a8bc705d6126423b8a81154200d200ac6cb01f6052c0408a89136626ac00b8015178e0cf207fc0ff150203ec0a58081151226cc4d58b490472126416f88230be61b8c286833309322024040813d0aba05a2199c6cb04fa2a5c1cf833304de0baa0b4c6cf017a198c0b442398ad22f1c3654169956a0d2413d40ff950e2a2407f828f051205a424c858682d3052c0b482390d9604f4282855284732a2454380ff051e0efc178828915da29f44b389650bbe03045438a8905d61cec20b890f07c2174c2ec862912de086428d8a7f0aa2257c53d4169951205a424c8a8882d30b7c54380ff05120a3c2c340ff901203ec238814b01022a244d989ab125a03fc0b4849905be055c54482df093208e418386b1152d08e654482df093217ca0b4c8090069055e04089670d960acc0ab89210d620c1c2f940ff90f62534546884b02ae03fc3654035951203ec0a580811366259c4d580350a0a0acc4658169151200d428281db119505a60ee833c806b2a243e380fb02962a1c4d989ab09ce1b2c13e855302ba177c01a84e715121b2c13e80fb029602044d989ab152e0e7c0ed81dd126d00d646583c100220bc40b4803507ae151c2b787e1047100d6238889b006a107a2efca2314fd154e496878514fd139e37e8a7e81f7154c369855315022a1c33a82850f8e11c449682931012111c53e814b01022a244b380c10daa154c540867510122a1c142847101821f1c0a5896710f603ec0b6803281f725e407d84e71176177c53f46d58b2612641cd82710e0a0ccc20f80330a0a08d441080fb1066139a369c6cb0dfa29fa35dc04b0d6919d654384471181154e411814b1512020453e85530ad21b2c13e8a870f660a4c17545b7899a0f322c9c49904e22e4a2a9c499073609c45624471950e0d6c23843d787e62bc41f983d70f5d11c6544814b08e223041ee83df010215a417685b7066511c65438a89029602044d989ab0d96230422383dd07be2f1c54b839f05da0cca15bc5f314fe143431d89b0840f164c3b6855283a31d3c3ab870c833f2a1c0b688c109b20a64149818f05d6081c04c820882ef24b43c4414b94fa2a2424c814b0d96067c0a586cb04fe05dc0e88a89136a26bc37181d503b61c4453f871f0e3a290c37a87fd150e071c0b68a7b083e) (ReplayFast.packedGroup 6 0x4ac3ef4041854e29ec53e8a870a26017404b80a1072a0bb409c82a700822a1c53e8a7b00ba065c1ca809702ae1a843e3850f08be083c03d4157944629ec3718a850b4a04aa09cca81116a0a6c175405d9b7a0a9c6068a7b0c3616b40b4863f0c020e1c006808b0c0618941d680230b0606d47078ea71c6e055c71b8dbd054e303453d861b0b5a05a431f8601070e003404586030c4a0eb401180410b0606d43fe8ea7144624b402e84df1da204e4743816f14fa07bc543843514f600ec0c9896f0a3601b406782a9055e00bc1c0416f82de39d20abca811bf612745e086591c3638bc51d83b902ae36a46d88dc5173e0c920abca8702ca10d4768898a82731f1c5118a8702ca07d419c8635024d01765438165054e00346de8a851d1203240fa8da91b62371402e41058ade11fa020c7fd008204141aa80b8820b0a9c53d81050a262a1c0508165150a12d414d82ea825724b454387c70ffa059437180c9096a07d41ae812b173223e42994105808236f41538c0d14f6186c2d681690c7e18041c3800d0116180c31283ad0046160c0da87fd1c6e1aa47688dfb178201341aa80b98a020412026ca8702ca00346de8ea70dc62a1474480c91b5236c473a8dc5173e0dac74b8e9913ca1abc3558509068901061538a7b150e29f4289804d012e02841ca82ed01720a9c10c8a8714fa29ec0268197072a025c3b9851301421ff43e380410d421a9c48b850f00f502e654088b505360baa03dc9b7125a288c17687fd0dc60acc13b86fd04fe15242a088b50d0a016433183f8808324b45438a7b0f8e0bb40b28a85096a12640fa835d053601ec5cc804110fa09d2026ce0f1b7a0a9c6068a7b0c3616b40b4863f0c020e1c006808b0c0618941d680230b0606d47538e370172143c53d82a704321d8419986a7009a292c3fe8917125a0ce4350876907fe09dc4208949108a1bf42fe846d05be084c0ab8b4d098d02e65408dfb093a2f0432c8e1b1c5e28ec1dc80b91da22f2a05cca8702ca00346de8ea7019236a46d88dc5173e0c92026c7fd122e24b435089b70f8e2a1c289821503e602e40e080f9039a04e456a881f0326013402c83cf16050ce63e38a8702ca032448781f5039a208441883fe842b1ff435080b90b0a25244a98215048d0cce71b8e0f1b7a0a9c6068a7b0c3616b40b4863f0c020e1c006808b0c0618941d680230b0606d454381651d4e2a1474480c903ea36a46d88e751b8a2e7c3438e1b0cbe19e43308a3b064a017673a8e371c1e160c3fe8a7d1d4e29ec289892d0f8e1e245cc882110c201745ba85d4865324c41fe43259da216ec23f83af09810c3e31f8339070d0b2e240857f0cb619842d341679d12380c5528e1702cd0b0e51d8ed116f5043653e8343021604341e4814903710af60b287c7144600cc3f08165125a1f1c179837b0ffa00cc05942ab8a1a049c452818b0e1d0a9e53d81d314f9085637683fd08d907d644d890e839b03e44968234825704ac2ee4039861e00e2050c29d0141059e51d89c107761ea423f88530399031603f8767150e112436e80c502ca12d448788091136059c54085511506288c3e3855f0c921c040d281f482cf226c49986dd0ece0b7c54181bd0a1a150c081c8ad0919040643d8bc8811f040c080855100fe1d9c54380c5127e126417684d302ca243c047889b1506078415e41038dba01fc0808a870b3615440628165096a243c404889b15061f1c07f8a230b8a0fc426785cf024e272c31a89c714960fda080ca8105be01fc3b38a87018a059425a890f1266202444d839d150603fc34881bc818f1a6416540c5950e0594064407f8b362a243fe80c702022a0c0138a7d00fe0e5449f83610a2602bc3e5832302cd01fe541833b0202031c5418027127e0d8413d8a850d66091c3fe8a7d0dba2a1c2898229018a0ffc4e388450eb6115c03f810282032a24080851314fa02bc10a4101854e031c3fe893f150a144c080839f12422214441810515050a9e063893f06c22a1453e81990d5222bc2a88767150617145d1824701520ffc2448af9073e1602123ca8312ce10720b3c08102cd031e544859b018d059e35786dd150a1b14297871f065e1f0c3e9830b0b9e1aac50189e913da1c3451788950f6e091c37c41258dba1c7c0b384f0818f2a0c36e8a8702ca1d9c4998a8105be2a141538125055617cc286833b115a09ec1f987c305860a9c3b38a8512662a0c0928a8702ca10d436680c685871c0c0814125824a13d428184930bad0aae3838a850dba1abc5a6873515060a9c5438165086e031c081c7fd12661b745428767067609ec1f9848d0fa619144b889730ff60f5a063ca8702ca2c0c1478289055629f436e8a8105be1d9c28982290c1a0bac2a2830908d6139c08180c6854f1d9c5418a7d150e1ff449982a70666118c3448b0305121722153c2a715020b7c5418a8702ca1b7454285f30a1a0cec45686f704f6034422b42a7892e2a0416f8767150629f454381650ffa24cc289855d024a13d419984630bae10d41bf8217082e2c0c22182a705860c9419480dd044615922aec707150a1b743578b4d0ece2a0c5438165086e150c5a74437969a1cd43fe893306b220d406884170e0621fc0f086450f7a060436284370aba09da383ca8105be257210aca7d072a0852261c4c31c051c0e41e80d10b9d))) (q (q (ReplayFast.packedGroup 6 0x3a1c0d681231c6e16a434288670f1101ee53e803514f633dc64a82cf184603cc31f86010b422a24606858b10920cfc02e8da91b621994041816f1b7a2a1c0bc8a83012a160c3018625075a008c2b482a9041e3b443fe8e751c1e12741b18e37019e01ec6fd805983ea1e2402c8414806b1b742d08c95059e308c079863f0c0233dc7688a890c06189453e8a870ffa2a0c26f80071cea05e4707876701521d6c3a789171d4e07bc1bd80c90646105c5818e871c6e110c2278289051e0bac2e48309181608cc5a684910e6a338419d8ceb19fe101c1d681fb014a23d44808035093a019408f815917a604e4135831d1bf507ee1bd8c95184603cc6758cff089e110c7438ed1151229f411487fd09be001c0bc8e0f041206a4108834d023e05645e9813904d637e46fd82c505f611a20f7ca8301521d6c48b86dd0b4232541678c2301e618fc3008cf7150e2a241538ed10c0618943fe80071b5224cc396862d09121274670833b19d633fc203865503de0c240fd4233951217d423b8505044507be6d48ea702f2383c0ed81dd001a024c6d88dbd0cca15a40f786591446029c2dc40a992662a1c119837b1b7a29f40bc8a890152092c4fa8c95059e308c079863f0c02180c31285a119ee33846758cff080e0eb43298a8306121b74456833b03a6302c21a86cd0932001c3fe8a59054e3b4409584f502d211040ac8a811bf62f4c0ca848101423a9c71b807a84d709ec3e984c68497076c0ee86f4846702a464a82cf184603cc31f86011512180c31287fd1b5224cc3168233126636a454484990dba2a1c0bc8a83054e3b4464a8c2301e61ff416781db03ba0034187833b1b62008c3328569032207bc511824b02f2024a125cdbd1d4e16e2119c30903f71b74543817915060a9c19d88ad08c61234019823283df118c456848d012608ca054ca87000e1ff45448a590dba32541678c2301e618fc300817915060a9c301862514fa08a42fa8473067607bc0fd81db03ba0034187850d075a22b401180a9049610d40b883cf00c2227421181a704e9092e3fe893304d616d415740a9950e001c3fe8a8914b217d40ee81db0dea2a0c54380070ffa2a2452c833b0dba11cc28688ad0a0e17d40ee81db02f236a44998db10cca06d40c8826b0b6a118c75386b30151069e0d3824b13190abe2318233091909ae49987fd10ce12320b8c04702e109a633784ec84670344095422394f618542cd875714b1025e13982b080ff01fc04b414d8fa62164185414b9b5236f42c18268810f09e41358086823b24b42e640fb9b62020a02cca830f8e1b7407d824707e2268c4d389cb023a0602025ca8902ca07d424c804b0bd20e6c119859300b20e6c0258a8304e21264224892d0f8e0b1c36f814d05aa0fb407d82ae80b32a0441182df042e0d0c56681bd137e052c23c83410602138c0a68059044606e2157c9d107e1088e55382230a150aa65248328842f10cc10b42a7811e025a13fc45115062a2446081d908ee0af2123ca8314462bec3598520842b3a9c19240c394f61d9c49786a10b86030c37340a994f62a0c3fe893308c63b446de859b0ece1b7410a86dd14f62a0c3fe893308c6166c04787670332154401386a1048e09dc0548535028e0fcc13d887f0456226c3668850842b16e400a81bd03ea143437d41fd8152051a0e6ca7b0b36102c499837d0a8a10ac2b541c18a0a1cfa0c9ce0f0cf205bc70d41919c1e197432c8e1b093a37e42bf4159872605620b7c68308e21a1a0b4cc390c3a30da0abc5970b122a5209cc023014212041f3412b87e62bcc13d41239c1e380c33c84ac819f325416786030c4e18b432984810cb2198453e8c230b16074c4be800d158d02866de808b014102e668681fd1a1502862c18bc0812f0104544407b9cea383c24e8bce80bb168467b8b8d19fe2f4c6708b8a80830a9c0ea82a700822a1c0b282e2809b36a45f385790d0d010602687df00f60a9c04b8a81008229f41338191031e1ff44f8863b0eca1b8c24c82df037a0adc286806d114a14ac0c580cf0a5e24d402e881a812f2a1c026816501921f7a03dc04d00821d9415386e3144621ec03d8a7b14fa2a1c02681970d5101ee4f887fd125a1f1c2438799114a14ca026c04114f60a9c53e8a870a26013404b80a1032e0e5417687fd01722a0445a829b05d501360208c0d0c3629ec2d681690c7e18043018625054e0e1c1d68a7d1c6e013403d8e0f181a186c53d85ad02d218fc30086030c4a0a9c1c383ad1b7a38dc2c1865314fa01040268dfb09022a0424e8659150e059475380c91da239d43308bcb147638bc70d8bc109162c0a03dc123150e059453e82a7121e06440c7849915020b7c3fe89f10c761d9437181bd056e143403688a50316033c49a807a8247383c6fd8a81093a3a9c76885ca817318ec3b286e3125a1f1c55187e480f7142443f405d824621fa026c7fd0c761d94371892d0f8e01343e38a8702ca032455187e4809b2a14255804d0fca0f6c4188a90809b2a1c3448a8716060a24175404180821ff40268355017101362898a7b150e013405082a702ca2a1425a829b05d501366de82a7181a29ec30d85ad02d218fc3008387001a022c020858300ba37ec5e086030c4a0eb401181b50ffa38dc768804d06aa02e202ec2a714f6010453e8a23125a21ec35487c70f32) (ReplayFast.packedGroup 6 0x35613e85868007000c3d28a7c819319ec064400380062a0a00ec01d0b5d033e4248452818b01e406240479092011a066c6591782198435f867b147615d2065c6590d7e198416140c980f23a7c062c0c50719030e03c8a3b01860e32063c67700e903162b980748187276c03a40919cf60242054cdbd0b06194a052c3af1d21024e4e0867c81232704748408f9c3a38c2043ce1b0cb9020e70d8e3080ff180c313400b8016189a03dc6030c4901e6768857a80eb3b4430b406b8eca182200fc0df003d019e16f86d480c3032c06685bc80a30cf431b404b90e61f9a001c003150d011e0b98a248083120432d40219b5203ea00fc0f10c5d000e0018021003e0a5422881650951007e00a8a89003e261a010ca7d15122a14001844911820a6c120401f811e0102001c003150d001e36e869e800700540018a89000e012c4c386bb03b2127c0304007802a000c292845f136e2a240748501007e29f439282770ac6299403d82588007000c53e807b1511000e0038a890006089400a4003802a000c1c48c0d0c36180c42485ad144a18fc3128c2314fa2a143fe8a890dd224d476886a91bf62a042c18dbd1d1238dc30086dd0f0e083c399877f03a600342c5845515a207740ed83ad0142022c0118621115606d46d48db10106380c73a8ea710e1000e5428a8902ca12d400a86a91502112453e800302a21c8c24d823103ae01e446980910d2e011c03a400394fa1ff400a804b0aee292c15480e90dba1e1c001888b0a82128429f89290d5a1a7a001c2290b42308c302860319ee189c00a80e914fa2a24542816500ce36a473a81f51d4e3b4402586a915021ff44a685831b7a3a24107800314fa2a245428165096a112400e8021029206e402385c90932234a001c7490efe074c67082cd0c0218b4329801f00062b442a18408803f005407482d30ffa083c3c386dd184629f46d486a91bf62a0471b806b003e0014310805100fe1ef420883ef0d5a0d1203fc37d04ee0e0c06f84f70c1101d603a81b880a3181464a800d01e636c4187805080d71ff41e48279050601ac02c83f301aa036401e881a80f717a42e482930ec50186543827f11210166499848c8097012c544405181060b2a025c0c5008100d6233832e802b012c54180350c761d9454381790dba005454080c90ffa27c45518414802b012c543817901921ff4541803513e2012c053805115120b7c00a8b27150e01840494015802a00d43474015950200d454186dd150e05e454482a70096005424c80a70c761d9416f88230a56031c0ee87770bc620242e8852f133e2694428404b806a2a140258a810d1d012e5448051150e012c5818289051e172453e404b95120b7c4ae8cf70b42338402c8c0d0c360b3409a86230c4e12745428ed100a2012c71b80351c1e36a4347862d1bf601ec18481f300fe2a1c01a8451033d01fe53e8c231d4e162c2e5407b806a2a1454189f10dba18ec3b2852b0316049c3e1832f09ee182202cc59b006a2a145418a8909561b7403f8051150e1ff4134805916060a2414785c914f9016619d859b13e213e449986c10db6225c13b85450b3e186447e4051950e05e4028807b14f601645408551006a030c541407b81922a1202cc051150e05e4064803515122a0c54284ab0dba014453d80c50b3618ec3b28a8702f20dec21a87fd0d9a09a420b8b0305120a3c175871306120ef429585450e3609dc36587d909de1cf410988510e86254c3a0405194f62a24062859b006a2a0c0e689f109f212dc3fe893301961b943368897049e0cd413d823f03ca2a1405383ea80972a1c025835b0eed012e0258a85041e2a1c02580350d1e2a040518a8906c629f2025ca8700960a2c3bb8a8700960a2c0bc8867150a29ec36e8a83006a18ec3b28051150e012c54482ed032a29f2028ca81144624bc22085510e0213cc394404b950e012c1ad84ae809700d45418a8500fe12ac0e640439136107a01aca87006a2a140bc806715122a0c01a8a85014e2a1c0bc8a7d03e2010c4ae805315d214141114043992a0b3c3018c2301e618fc3128a89006a2a1c53e858302f22a140f88a8303ea36a476880a71cea383c30086dd0c5a012c5448a7d02f22a140f8822903ea1264224835b05da02bc1ca868d00a224d402c8a7b0086058c0438587029217fa025ce3700c229ec6068b270096074c2c58dbd001a19540458db1036a020c0c8816f0cc2386c03d82df012729f45448a85045229ec0868047093206f40498a7b041e29f41148a8515121264224810d008e26642c340938b0e0c145b0407b950205dc7078df915023a9c0b340618dba24cc02cc33b020500d653e8a870ffa2a2401a895d03aa2ba416f85050612088a01aca8914fa08a45438179006a29ec04a820f03a6076c0ee8059086a018444e8689079e0bac1df81a70845016653e803514f632541678c2301e618fc3008a89181a162c0e98849067e01746d486030c4a0eb40118db10cca15a40c88e75150e05e404a81db03ba024c0418193074a083c7078059125a2a044358363076e38dc10a405994fa00d453d8c95059e308c079863f0c022a24606858b03a6212419f805d1b5236c43328a8702f22a0c3fe8229012a076c0ee8093010605bc3018625075a008c2b481910552010c76884df1d4e01ec5408df900b23a9c7078e1b1cea)) (q (ReplayFast.packedGroup 6 0x11e53d8a7f1506011c40a82f30e7d011e54180470fbe29fc53d81c11505011e6908da90c362a1c53e8ce1033e0e9c53f82cd0c021e9c32a8a7b02da18a454181730b4233dc73a8e0f038212745428e8709be308c7538047024633ac5f88db10cca15a40d18a7b14fe2a1c0b68a7d0c522a0c0b9849d1c1e34846d4861b19c2067c1d382cd0c021e9c32a8047024633ac5f88db10cca15a432c8ea7038208440e88a7f150629ec543816d14fa18a40b98211039e025a0e8cdfb0afe046470b8e03039e00820d1ce37019615fc0268dfb0c0e1b2406240479d4e308c5418a7b14fe2a1c0e08a8509be3a1c0b68a7d0c5205cc24e82df1c1e34846d48c0b0c3633840cf83a7059a18043d386551cea084410c87b516d2288471b85f50ffa019c1848497034637ec24080cb0afe052c5f884d919d6109c08f8046834729ec4998a7f0aa21df43df87c705f6146c01786390c6a010c0d181fc839f02bc16f8295018e0a540ec87268383232c41181c08357158c38f8384829b28cc32687870e31046673a81d11505015e3fe8a7b00ae04dc53f8a83119624cc23187130a1a030a066cce10fe5030e5428a030dba22b419d827b029a08ac44f4057823229f402b8961144227ac24f85f480af015c08c8e371cea2a0c6908dbd14fe3a9c67080c314f629fc5418a7d150e05b4314882302e5030e5428e8709be1f7c2c18da90b42186c67b807f074e194c16686010f4e25f40da8a7b1c1e030c0668bf102c615f4675417384322a0439f85510656220c15985910575046608c81ab150e04645408ce102e6186c1668ea71bf639d45418d2100ae160c6de8a7f1b5233dc2d0807f074e194c24081cf02322a0417288ca839f18043d3814b03ca2fc40108e0303de0e9406487df032906ae54082e512b90656707849d05b105ce6758a7d16d2048a08cc17300ae29ec5418a7f0232025a0b9c2ed12b9046619082e5150e05b40b187c7144624fc2a8846b02e60c4401788c10086202441081a503c2216408c851b0bde1bcc53e41198f8e288c31a8639078609ea04bca7b1506058c5438ea705da232c70785831b7a34846d4861b192a0cf431f807b074e194c36987a712fa06d453f85a119ee05b473a8a8314fa308c0ff8ce119d603145f886071b6200840c880890329015e02b8a7b023224fc53f8a8702da10c41e281fb150a20540d54057950629fc08c8a7b127e154402b887b0b3a1f1c511840f150e025c08c805714f629fc1908a8705ca0a5453e8397061a11aa04bc31913ce28840b6879f0a3618d431c84cd0066258a02bc11914fe07dc0e78a8714f624fc0fd8a85094605b402b81990dba1e1c22f80990d46271c40483e514fa06a404b405794f629fc08c8a87039e07dc0b68a230aa229f4314821900ae146c31a87fd138d07ee1f0831883ef073c71b8e0f150e29fc08c8a2319ee186c2d0807f14f615446d48a210b3616646908a7d18460e9c3da81230c7e1b4c0b687a719c21b243cf865519d6031428d8bf10c0e18d46d88be7091219942b48193093a0b7c32c8a3b119639d41dc8ea70191073e543811905da0a544658a8502da0f940e7816d05da0a5453e868d015e06a4063836d061a155c23741cf82da29fc53d81ab8066073a08cca8102320b7c24f85f4831f07ec53d411995061ff453d8a7f15022a1c0fb81ab1cea37ec67b861b0b4201fc6d48d21074e29f467082cd0c021e9c32a8481184638dc0c78a210b3216543da812319d62fc46d8857f03ca198416f849d11962a1474384df0d963a9c06480cb1476383c0f785251c0613a408c8b14831f29ec53f8a81150e07dc0d58e751bf633dc30d85a100fe36a469083a714fa338416686010f4e1954240816d0c5224cc71b891b0dd21414707849d11962a1474384df1d4e032c2bf8bf119d60cf464a818f09b106ae53f8a7b0b361d9c4998a87150228b40b6867304262024577858d05be232c5428a830f0e29fc36e8a7b0ece1c4c23b804306120cec05a824f055606ac37b4213950229ec53f81f70b361d9c516867104261b745418a8702da02643c384bf07ca2a143268a7d0352025a0d5c15b0355025e1cd82df0e2611dc51f847d092e24ac06e80968427279c2db41fb89ea093c3a189b883ef2a1c14a8a8105ca29f40b680af072e0f940d480c706da155c23784791526113420641f18c1e25420f7c49d17a9079624e865a83a31afc13081d083b32a1c0b681a907ca155a0ebc9e90549074e35085d2832b064c0ca41d1874a03220dcc78706a206e20e6c8090eed031e1c580c6837309dc4fb8647050d06b661183b4819b2a046fd849d0199069e32781d0833f0b3403d4119818a181a063c36706c903166538c9500de0462052ce7b014a052406280791d120e3426f80c6832b0e9412980c9950a3a1c0644119971623a408c417d856614d20bbc59b03ed05ce0b68413127e13d4231847b101210620b3ca030c9a10b20b2c17d0951058e3e389f10c9504666058a7b02322e2a0acc2db032904663f783b5023203c42ad41518a16053c20f4149812619fc26f8e88827314244a684b8826b142425d41238c3608f2086c66b09d1040e13a82e1163903ee1968600818b196c4a386611cf619fc7468ea1018903ce48980c281b3123c3cd40c995fe137c06440c3811636c40c88dc50cc22e7c33d81930185) (ReplayFast.packedGroup 6 0x36a430d8047151233840cf83a70ca629fc0ea82cd0c021e9c4be81b5009a29ec5418321029639d42d08cf703b6077437180df01e20184264855b0eea325400680211c0629f40468089013e181a046c1e503de0e94543816d1d4e183c04682611c6e03241728685015e106446080c70ff2109c21980d9029d027e60581ac811b07bc51d81e5074a183c0f8809e80b324cc4a6805908c614b2030c54b124901360238a7f0dc629ec0268061160a2a0a030ca7b009a24fc543816d1d4e383c02485831b7a34846d4861b008e2a24670819f074e194c53f81d5059a18043d3897d036a168467b86e3150639d40b1800d1b6200840c8819302de0e9405d8061009229ec02386e314fe2a240ea8d210c36338416686010f4e160c6de8da9033e0e9c329897d036a01345418e7502c600340ee81db150e1a1405282ed032200846d88193074a1f1c511816d1d4e383c2d08cf70d4229f461180c50c0e022412980c90832219c04684cf039502ee71b87fd1476118c06484dd01761ff43e381631446154449f8a8704ce07d426780cb087a078414185a30bde08644b78635033a1224349834314f902ee61180c50c0e022470281050175029617687c702c6288c2a8893f150e05b45428029037a2304433802f034a0c443e485ab02e6242c15980cb0306038c0f08a9c80c329fc0238a8914f601345418a230aa224fc543816d03b6077437183c1150a1ff42318a7d045202bc50188930be2294c2e0847503c101360268e0f0092160c6de8d211b52186c0238a8919c2067c1d3865314fe075416686010f4e25f40da8a81093a19646fd814b05be3a9c3718a7b150622b428681bd150a04644e78e171c060084042800c809b383c02485831b7a34846d4861b008e2a24670819f074e194c53f81d5059a18043d3897d036a2a0424e86591bf6052c16f8a8702da3a9c0ed81dd014a383c02485831b7a34846d4861b008e2a24670819f074e194c53f81d5059a18043d3897d036a2a0424e86591bf6052c35f8e75074a2a0c543816d1d4e076c0ee86e314f605a408c80c91c2e28ec7018e3700421a1449987fd001a13e43ba842f0a7618ec0e0804d098a25dc0308bd0814b048c20d8021014a380c71b8e170d0a046420c843300ce23042228a7d015e1fe4063815082d33a9c0ed81dd0dc60f040fa81cd1c6e029c49980cb014a07842a58021057e0032046c16d0d0a02bc346841911821fe41b6808d028e111406e414787be0f742fc40cb8ffa016203fc7fd040d01364f886e312661ff40f083ea809329fc53d80490aa224fc02687670b3604b42d9840b008e07e40cc86e31506288c5438a8903ba076c43b8b0b174e16d425482b3028e08ac0ea835905be128c0178311125611ca026c047009a0754544404d950e05b40268047151207740ed85e30fbe2a0a026c04d105229ec0b48d2114fe302c30d80471512338416686010f4e01240ca8a850d1e00346d48db10cca33dc2d0807f074e19542b48191192a39d45418ea703b607747078c23076a181c5f38193074a032412985190319013653f8a7b009215445448a831446011c37186cf0f8e0654542868f03b6077454385b502da1934026896712ca0fec25484d910ce2f4401784cf03960acc27f82df0622051c29a847304f608ac495404d809229fc53d855115122a0c51180470dc61b3c26e8d210c36338416686010f4e0654542868f001a36a46d8866519ee168403f83a70caa15a40c887c703b6077454385b51d4e383c0fb804914fe29ec2a88a891506288c02386e30d9e1374690861b19c20b3430087a7032a2a14347800d1b5236c43328cf70b4201fc1d386550ad2137c3e38a8702da076c0ee85b507ca39d47538e871c1e29f461181a30c0e01340658e370066072412388850b2a14d20fbcdf9092a046470b8c231c060e640d1cc951506302c53d80c5076a068c4e6855a83930b7c54187c7144605b40198397015e151c3fa82ff06ce0db43fc87bb0aae266a0cac047151207740ed811e831b329c17b411f950e05b42f141018aa2288c36781008177385c04f404980922a1a052ca8103b207946fd8e03032a0ee47078e17093a2b0473a809f814a2a0a024ca89008e07540ed81dd0b6a047c5418a7f14f6279c499816d15021b8c01984bf0d76112c20c8a8506b21494519864d0bc206ac139809f14fe2a145198a830c9a17842928a7d14f6279c13e80490e5e02ac13b818d08be080c46d8a42813f0b9c12484610a8e1fd413b834b143e027c27a80bb102e1e543c1887508d9047e53e816d1512011c0ed81dd0b6a12fc74383e51d4e2a0c54081f709be39d424e8e0f1b52302c30d8ce1033e29fc0ea82cd0c0218b42d08cf71bf629ec03386bb089610646538123089a10cc1c38ceb023e195467f84810cb2308c0d88bd31b6215fc08c80cb1c2e38dc7018397162a0d9c303850b1a4207242cd845f0ace18cc64a41f7808e076c0ee85b50f662a1202dc05b0b690766707849d0d7d0746117821f01ba0ac202dc05b11cd07064f887bd0a6d011e0238a8880a3014467f40c3911a13ea02bc2df0a1a145c2418b4d0dba1e1c3c6404794fe011c5418a7b00ae070454281d112661d9c59087fd031e0b7c389850d0185074653d8a8103321a8a0e7ca7b01be03c458641a388a20912034c06914f5025e48a890507e9)))) (q (q (q (ReplayFast.packedGroup 6 0x25f42fd80c482372c0407940c5818a1b64099410d812a29f2061cbc103b10056544801480ef1a942bf813280d305442ef80c28043273c0424015950e05b40348021086a005454180770fbe106420b828f05120f741758476818707bc05d8118811707bc08c407795120054540887b14f624bc543816d15062a0453f802114f615c43648611082d005600a8a8880c336f45dd40599b7a022c0b1404d825e0e82023c9f702fa09da00aca7f021a00540108a7d0452011c0ed804c808f2a1c53f810d002a05e4010843514fa08a4160805900ca0b7c541804714f608740a683090d921f6c03686f5083e057c221844f028a06bc06e831b08f225fc1bb838f023601dc12b4059808e29fc034868f1501011e53f810d002a348430d8ce1059a325419e820b0fe61e9c02c849f0b4233dc3d08acb00462a1c0108a8300c229f4023837b1b7a022c0b780c305120bac0ac40c380422c0c0864061950601645438021086a043453f801502f229ec5408551144629f4114804705821b340618289079e0bac31482190a3601844b7864f02bd030e581802080b32a1c02c802101860a3c14482eb08ed030e0868b03004101665418a7f021a00545438179004229ec5408165051e0a2417580c30bb201620b2c10d1606008202cca7f1502288c53d8551125e08ec2ed8a8f00b104ce35f8118821b2a0c0868a870042076c0ee83cf02c90436184810d09322d340998a7b14fe18ec3ba851b0a8a01a453d866b098e1b2c3ec84e8821b29fc0998a7b0d922a0416f863b0eea08e428d85450c7601a453d866b0d9611bc1ab810c82cb2a840104133804229dc0348a7b14fe05c40ba859b0dba05945a6856102662a0a0b2c17305be00842fa81dd03b61bd2099c78714f61d9c0348a030c9a117c49587d90fa6174c19785450a1204cc0b2417582e6186c67082cd02461fcc0cf8a7f0b4205c467b87a1080e0eb40548dbd1a422b2c045816f02ea06140ac8a82830b2a1c01081dd03b60f3c550415994fa12640108a8702b238dc0b68435083e061417d802e830b37ec05081d91cea01a426f8e87023105d60b9802108ee07740ed86f482e705cc0ba8a8282e701a4501864d150e05b40c2817314fa18a410c8061150505ce543816d14f629fc5408551125e008421a83c702e5018624c8b4d14f629fc5408551125e01a40308a231256146c3e9863517a2016428e897b130a08820c2c02103ba076c37a41739502107c2ec83a882e3061424f8a7b14fe2a04497817105e20bbc4438172830b0b7c24f81d50be905d653f86dd150201a453d8b631446018430a88850ba505ce543870514f6154401082c9082e0a3c1d48697078d05c624f81d50be9033e067864282030404321416582ca1ada0b7ce0f093a058a004c94f001105a635f80831c4638944238e1711e62e8422d8b8482cb04bc1e840d7929a035a0b1c583018d05462ef84c2829f15b413d414d830a0624314412d83861ad2092c099005102ee24e80ba823328ec1dc867b00f20e3457f80d900e9041616f81bc819f186c06781228203154c30286fe81e73a842f240d99d3e179203ccea700f1021e0da80868193120404340c7836a1962062c6570cb102ee32b865a815f2e7c70240ab82a22a1a052c6dd029900760b28a868033006400e406780ce2a2204fc3ad0151025e24c82df04a2161a034ca8900d200845438a8515420a3c14482eb104502364a68805123101fe2c881aa80f72a045118b5080d32a0c53d8a8114fe15445428a89150e00843648a23154205b41478289082e24bc17583e1075101865408a2311060a3202cca7b125e29fc2a8851b0f7e04b4212404d85821bd2024c2850e55011e055817080432a2453d804714fe013402c80210dc62a0c19082df10ca22b2010ca7b14fe0134010832115050086034804700b22a2456f8a7b0092008416f804d150617cc2868a7f0ece1b8c40489330b3625340308463039e1fc2034c04700b22a2456f82df0be61434460835900c3013453d8a7f00421d9c02480470dc6166c0e7853e80b32a1c0268021009229fc53d83510f0e01642cd87fd129a279c3e081751112191c0dc852f08b2232416b40598ffa2a240108a7b0092013453f80e9008e2a0c19d8059053a0a6c1754059819610844a68778809b011c54481d514fe00845448047009a29ec541802715020b7c37187870f1a14c4456404d9512011c0ea8a7b00420164457804d15122a0c0248a7f00421ff453d859b0f0e04941fa894907e619344998a0306a21d9c35182a900d2063c06582df04f627a43e9889512560d2404086b080b32a0c53f802100b2013453d83510d4501665418a7f004201340248a8714f6011c54487670dc607740ed802d00c21a1404b80cb145a226c385404d808e2a240ea80490b0636f46d4861b14fe008400a81230c7e01ec369862d0ca6011c1c3897d036a29ec73a8a831d121d9c371806107e6013453d80470dc629fc542802115061d9c03081f912661ff4246889b150e0d6c20c404d9c6e24cc3fe807f08c63a9c00680f28043011c5448021009a29fc3a8804900b2261c34d8b9115050166023802114fe29ec3718a851506029c4564021809a011c53f86e314f62a0c01087fd011900863fe8dfb00420124543804d14f62a0c0b68058811b24fc2318100804301242c18dbd1a42) (ReplayFast.packedGroup 6 0x4762c18dbd194e168467b800b192a36a471b8a851d0e1f7c26f896512ce280c2e98e0f0246308c24e82df0c861b4c5f58ce10c5a1e84329840712fa39d406285fb001a2f4c184889f171622dc3e986d0817329f404c8a8703e601741ac844d0d162d92034ca87004605b40018ca70b4233dc005820f150636a469083a701722a1c0b6820f150601a4042862914f902e66de85830ca602e407f802904020114371800d12fa17ec07d80ee821f25a473a8e99023103ee4a6820f150e05b401482010dc6080c07187fd042e12640338a7d0ff208b40558341071e044c1bc83ab10c21fa422c88d911b606ac47f80f18a7e193c33a40ef8b061b6405d8a8301fe3a243fe820f1c6e383c0ec849d020a029c51d8e7507722bfc062867f1d3201e44b6896912d60e3403a80f31086251c70b8b851bf624b4186841517321f4437040b98b0636a40018ca70b4233dc00583a71b7a194c5418e37150a3a1c3ef84df1c1e048c24e86430da633843d387a112fa2b2c2fd80c51ce90216542864d15063a1c54381db03ba16d41fd8085146629f42f081c711b6290a042c023001a36a46908003194e338419686010f4e168467b800b074e2a1c0ed81dd0b6a0fec0b6844b0c9a2a0c26f8e75006638dc707849d05be01dc6fd892d0f8e00bc1888473028224aa034ca8702da03fc3d9802905320a4c17c405b8aa6016a011c02315062a1c0348a8114462a2424f81d513e218ec2fa82f105de1ff4340873b082a10040428a490eae292c5fa4085828a2a1a011c0230d862a0c5c88a87151202140748029010f083c0b6853d01c61d42042c00300461b0c5418b91150a2a1c5448e8901c203bc04288d7194e02e467b800b10a636a471b8e0f09ca36f42c185271a4200a41d38653010e34845448ca71046127473a8ce1065a180409187a7083604ba043cdf90246033c36987a712fa052c0438e750232020c70b8b850bf6106c29e40e7888e112a011c02301ce2a240ea8a8301e22a240ea881481e32a04511868f0e960f8454240e780462a0c4f88069023a2a02035c92d07a901a654481d5102900e613981d080472a0c4f88039029a39d401c8a87004603c45428c231046000c54189030dc606ac12d8da9194e168467b800b0202154c369862d15121814187865519c22a14744803d1bf61c7c31d8e37014e2354462818b0bde0fac3b282550ee2061c6068d21083606c4328857f0c0e01a40ab892910b60a5a011ce7500722a240018ca70b4233dc0058a87150627c431d8da91c6e141c53e8c23012a154c08086d30c5a03ec07384f70d8e01ac690853d08361e9c37180230ca205445448139021e1f7a0a8ca851d12043c6de853f0ffa04741f983ef0a1217ec12e89fd1bf614a440d86d9170a02ec494893103de1ee408c8e990b12260c0f6852a81f72a0c07d8a8304f600e44f8863b062603fc3ef40fb95122a1c542827b13e218ec05387fd117a23d407d414d950200f408e4125994e002c3168a890aa6181418786550d4a19840ed81dd1d122a1420d857f0d7e160c51d8aff029201e41c6807501e6210c4a38e17170a17ec08f8dbc81e3158c07880df0c9a28cc0528a7d1486071a087c1dd03b6047a02ec1dd03b6017207dc27b0f86086c25e88d70486139422c405d83f2112a02dc41b0a7900f6511892d0f8e18f201cca890006329c2d08cf700162a0c31d8da91c6e383c73a803d150237ec24e8c230c0a154c08086d30c5a016c5428e89014e208c371830f00721c7c0c585ef0eca09540ae841b070a01dc12d8589149a12942588a568073000c544805b150a00f454088230ffa168461186050aa60c3c54180a709323a246d48ca719ee002c08086d30c5a29f416f849d1bf639d4707863b0b6238dc07d8935126623d460680390ea601741f9807708b22e5c1a3899a81f727c407d405b94fa22fc611803d150212746fd8e0f150618ec71b800300b6029c07f88230ba21b8c67089a301961c7c2f7815d0709016e0018a8905be39d44f8863b1d0e016c08780031b5233dc2d0849d194e04042a986d309be016c326800b0c5a017c03b871f0006154c2d08a8905be33dc2918ce102ba1e845658d210e92249a087c1670a1209ec3e187d3024e14c426340cb9cea38dc6d48ca70b4233dc00581010aa61b4c3168a890c0a0c3c32a86a50cc218ec4f8831309be1bdc27b806b1a42106c2bf86bf1476024c03c838d00ea036404889471c2e054430381b10196303202fccf7080e33843d0405b950e08bc3c381c680732a245438a851046076c0ee810509320b7c2a684e5024a111c138805b0bc605fc02f84cb03d62d84126803881f722f413d84f710be206a022cd210f4e338407d403d9c1e2a240018ca70b4233dc0058a87150627c431d85b11b52288c49687c70d1e12f453e8c23012a1ff42a981010d2a10543c486d3181a18b43a98a170dd619540228dbd12fa017404a8a890d1e2a0c4f88a230c761f1c27e8e89097a24b473a8a871b5238dc001841512f222f43c4803d09ba09ec141820f0b0601146de85fb018a1884087861f06be06dc0254045950a27c425184e510720e6c1a7840508062cb421683c9008a12120a2c2f50d0104ce1f985330f3a14244a241218e3e128c0b6820f0a7a038c37181dd03b61c5c0c085b501022d3453e88b3024101de32a8076825f)) (q (ReplayFast.packedGroup 6 0x2a0c26f80030c9a36a465385a119ee002c69083a7150e05b4544803d041e12747078e370c76008473a868f1bf629f445f80950c52038c67086e31846016c03b8e87014e03fc06585d113460602022c0c300f900f60018ca70089008e54481d51029003e0078a89150e2ba453e401b81ce2a1a007ca830036003c5448a8110f600f4543816d00d202d444d8023150e05b426c402381a214fa007ca890046015c541801b15021f1c4968a231bf22a1c0b68e37015e017c543889b05222a040b6820f08320134021802f04be0994131814305420a7c007813f02d5017e3e3843b0c72288c3e3820f150e05b425e81e713c21f843c880af0006190438e8e0f01720254071805f0e2a096c252831714821d6c0d980fd09660fa205cc5831b52329c2d08cf70016325416787ef08a6190c369862d1b7a194c42987c7144630845f58a17080e052c06487e11d1239d408c8ce102d102d654087c7125a288c3fe80b2815f2a1c01980998fc21ce427240579512008c5438a8302da006c540805714fa025402f820f01c6018c44d8419009a010c017825f04ca098c0a182a1053e003c018816b12ae04fa044c45f03a50216543889b012a2a040b6820f0c52076c0268043066200bc018816b04be255c08b407d950a3a1c26f811880c71ff454087c7125a288c0598487082a141443f852f11ba153c2d58183016a17e428287170d8a191c54282b304de035202fc6e30eae14f202bc023150e05b4541801b15021f1c4968a231bf236a471b8a7d00be29243ab875b1496015c0b68003041e025407184a308be00cc0314057950a1ecc223803300ad018e37e84cd15021f1c4968a23016610544bc82b305a203e438a86b5133a26a41f8405f950e02540b68e751c1e000c65385a119ee002c1078d210c521fe40e38045074e076c00681dd045a136408f842708662a14743834d09be01da02bc80900ba0f84059401b80362a22026c04310ce018c017401b8006329c2d08cf70016008c64a82cf150636a471b804d10a61fbc22986430da618b40348e0f00ae12746de85830ca6017c411801b001a0c3c07f8e750ca217ec74480c480bf38dc5418023009a01a402b8dbd05be000c6538c95059e1fbc22986430da6190438e86390b4236a45428e87139e017c05c897d0e921d3c3ab80990e2a04742fd8b4d001a08e42e84069950e03a4043809514f9015e54380570f6601f44114057893a383c73a8da90006329c2d08cf70016325416787ef08a6190c369862d0c72214c07a80e1150a3a1c02f807f0e921d5c2fb88a51bf601a402b8a8880ff2a1c0b68da90006329c2d08cf70016325416787ef08a6190c369862d1a4212747078e7510a6168467b8da9006633843d08acb00ee37ec51187e280d3003403b404d8046000c65385a119ee002c1078a831b5201a402680851b7a048c2c186430da618b4329801b00de02243548dfb14fa1dfc74485831b7a32541678da91c6e12644118e75001a0c3c2fd865101422e1405d81ef023202bc06f833b00fd02be4a687fd0a7e0fcc1ac87e908b20f8c46c88db034d02260428069009a000c091801b129a1ff441180fb0dc628cc0d583f480ff2b445ba406f929a1ff429280d7146601fc1fa401b8b0636f46d48003194e168467b800b0c861b4c31686530ffa2a1c011821702da32541678a831c6e383c24e8499020a208c05380671cea3384371800d061e17ec32880590db219840ec8a3b00361d243a7875b03e603747448aff0cfe01e41c6807501e6210c4a38e17170a37ec49687c706221694017804303c5006e73a85830046168467b8c95150638dc0018ca71a42006c73a87fd0b06008c543816d041e2a0c71b84df0c9a024c03c838d00ea036404889471c2e2e146fd892d062200bc20f80431576119c3c489a3065e147a00dce89018a2bfc00d867f00f20e3403a80f31086251c70b80af0112181c5c5806e81bb2c9c543816d14fa1cc4289810b1026044c088840d01550216543804d0f660a6414982eb104501360348a8300062a14743864d01ba0214525875b0eae1d3c524874900d2013206ec7df1406247c05c87490e9e1d5c3ad812904f60cbc493815d0d8902e60018ca70246190c3698dbd0b4233dc6d48d210f4e25f404c85fb159633843d040998b0636f46d48003194e168467b800b0246190c369862d0ca612747078a8309be38dc0628e74809b2a1c0b68003150a193410b84d90066019c2138467013211dc1848b4d0ac2231c31880eb13f628fc3dc88091252013409d40998c9a02e2042ca8702da083c53e80850c5101a60118003194e168467b800b150636a471b80690e921d5c0778069150e0264223805d104502660348a4b0eb61d5c3a78a4916422a0c542864d12ce02645198501050e06ac36584cd05a213ac13d83270faa0c2c4fd88e5000d0266542864d150e05b426c842700d202643ad87570e9e085c10782df00ce29f41cd80b9041211dc0d4822d016a230c06e850b0fd60744040860b05720422077cdbd0b061ff408e81230c861b4c316865301de1dfc3548a7d1bf603fc74485831b7a3254167820f1b52208c0538e75001a0c3c2fd80a112fa2e1405d81ef021e046474b8e99080625b44b5812e81df1d5c0118c95059e36a45938823001a0c3c2fd897d01dd04be20289e50b820f240f485c7090d) (ReplayFast.packedGroup 6 0xc5428095000e00ec107800b0032001c21a803b0016000c3348745085225bc51180890bfa04f428d401988be19343c386dd0d42022418b89b7018222142a08733063216fc288893500a9002e0058a8680270774009400f95021554069893500f500360358a808017001c5448a7d012a0712003c007150d002603680b0800f2a240038ae914f9001e3fe8a8900160024006800f000e2a04541800300121bf4044400f950a111c02e83e0801b05b40038a8115061f1c511892d015e00cc059400b800e2a0c37e8003194e168467b800b00122a246fc8a81001e36a471b8dbd0b061aa40448e0f14fa308c5428e89117e18142a981010da618b4329800d0f0e1b745448669110227c4031400d992a2fac00c83e1061e0034670814b0bf61e840b480c9170a385c5418e750cc228ec57f8149023201e474b8e9910a60ab420280751322046a00cca81184629f43548e0f1b7a2a0c5118e750f0e1b742d08cf7125a37e439f874b11e2136c48d8c0d073e1d1c0188407029603240b68a890932383c2c18a811446168467b8df91b5238dc67088a502d2018c08c83b1008500265448a870012075424f85f505de0bc439d89d3044e29f2004ca89150e05b400c80071502006c541868f041e002453e810d0c52021407186e300c5006e0038a8115061f1c511868f0fc2021453e401994fa000c014853d003200340038df90012383c6d48d21194e168467b800b074e05b401e865503ba2a140ed85e302960324371820f01c63a245408e371506288c3e380850036018a00cc003005214f40b68a850dc6083c07187fd0932001c540892d003214144418885020e199c43988810096008c4504019800e37e40048e0f1b5234840018ca70b4233dc00583a702da00f432a80290a7a077454281db0bc6052c06485831b7a308c02d85fb170a385c0478e891c6e2a0c73a801910a60462011c0d10d71006e73a8a831c1e214c04c81190106160c0308e1680332a045418a230f8e27c449687fd016500260078007009e2a02003c023001e00ac00d801914661b742b0864d001214043c380e915061494154845f0e4a133410689b7145a1ba427586f10dde24a405280070f8627a40934019950a2a24543801b0f0e1b74007802d0e6600640068822803336a40018ca70b4233dc005800f003600ac5448a85150e1ff41e680cf02461b4c316802d0dd224b46fd89350dba1e1c3998c95059e083c73a8a831d121dfc71b849d1046076c0ee830f023e19542bf8dbd0082160c53e85fb15a200645c286210115006e0158a830036014c3ef401b8056011400d8a7d012a2a245418a87010e01ba00dca870056011453e8095146619345418a890bd2071c0b6853d066e290c0ed81dd0526006c1fd88db0bc101165428053150e0114015802902da2a2429e8087111e085c53e87f914fa08b4371802b129a1ff45428a890932019c055834102260de41c783ab10c211643f488db11b2290c0d580f0809f25343fe892d10f6248a022ca8515120b7c46581db03ba047a015ca8905be00ac0ea849f0be900d64768102806301444748a1680572a1c0018ca70b4233dc005800f1b522a2416f80310f0e1b740168733192a0b3c01580030b4233dc65380350246338432186d3009d00d653e80951506193400780310dba1e1c543802d0e662a2410b82df02da083c6d4803512fa19446de800d14060e6c10485f5045a24ac26c8273084e074201aca8309be00c4001845f001e1b743c38a87005a1ccc544821705be329c2d08cf7001612747078da91c6e00d44658105093239d40ed81dd03e6003423c8ce1023e03741968dbd0ce618042c185fb013e031c36c866103b228ec0498079055a01d406c8091128e385c5c2805f1bf500d653e88bf1506137c001864d001e00c436e8787150e00b43998ca70b4233dc005849d1c1e36a471b8e871846154c08086d30c5a19542c187fd018e016401a8e751bf6011202ccdbd1cea3384062807d0f4217ec0ec8bd3178206c46fd8c0d0c560222015ca851d12232c0ed81dd001a33843fe811f065a36f430085830c5a194c53e802b061e048a015ca89068636f42fd858305be232c0f981db1cea12645938105093a383c71b865100b2031436c86611d2e3a640ec840514760f2457f867f00f20ab403a80f31086251c70b8b851bf624b4183886305ba00aa02fc6a10b09015e50187fd0552193436e8787169a24ac2b081810f1a1f4c390871b04f60fd426a89c903ad00d61cd8a870bd22a2416f803503b6077417584e304da0c0c158403587362a1c04a8a8905be05b41078209035211ac1168479060e0c3418884d9056200bc28582b5118100c65438a89042e0b7c0b6820f0006329c2d08cf7093a383c6d48e37150600c45418a871512085c16f816d041e29f404a81c70ff218a4071822d0dc6076c0ee80571d0e041424c80ff0bc611e405587fd140602fc1a0838f17ca051c4cd8081008602f401a86c480af2a1c0b68a89007a36a402b820f14fa18a4006865103ba076c001809501c639d454184df0c9a329c2d08cf7001634841d38655093a383c71b80771bf624b42c187fd140603142fd8dbd037e01fc090804d026500c654280291196041424c888f1cea11e4670832d0c0229f43fc822d01560d04089837905ba161c611803101b60c546fd812480af))) (q (q (ReplayFast.packedGroup 5 0x2a14543816d0006028c10780e305ea14f43718a89040a07740ed88671182117420c8a83088a10fc21980070522021c320878d03be18e45a6808105da029c45686cf00da0034051836f006e00d2006ca810f8e12f40f3800d0d6d001e0028a87014614f45448a8302da0814433841305ea1b8c10780e3000e002a006c513102229f2005ca8114461ff420a8a7d10be00340314007950e05b4002820506de0b943468a7c800b001c471800b000a2a1c5448007051e025a005c00714ee2a14005801108be2a0a008c0030016004400b894d150a280c0748501007e193421c88050ba6158c57e814e802329f40088dfb00062a145018ca7184604042a988bf000a001c00581611c6e383c24e80cd150639d400b8cf70032168436e87870c9a1d243ad81290d7a33843d0840701521a9403e81d901422f4c0d88c0d06762a2400982df150e280c04a837f041e00ec21a816d0dea17ac0ed8559113e0c240cd87d311f204c200cca850006193400587870dba001c0028a8314fa2a1c501820f007610d40b6802d0e662aa42888135003225bc542864d0f0e1b74544801305be280c04a800112ca1f6422b8a5103760cbc34c82e90bda00941e7809b0e8a138200cc5d300320e7c3fe891902b61b14232871f07e900665428a030c9a002c003800514fa1b745418aa1150e05b4544806505be0254147828917fa0bac20b822d113e027401c40179512001416f81d5093e17d2008c003150a280c0058a8314461a844db80110dba1e1c32680890e921d6c35e80c10bfa04f4094869d008e1acc13d87d30be21c242f34011950600645434005951200145438ae914f9003e5448a8703aa0f64223801105e2132a002ca8714fa2a0c0b68007086a00ec107800b1502000c04a800501d205ec43d87df0092106420f880906b225340bb84db126a034c3e8811506a6003c3ad86710eb20232007ca370a120f4c13d87c5002d001604a8a811506288c0b68007086a2a2401d820f0016000c00d84190932107c14782890b0e0d6417583bf01ee003c3a4875b00462a0451187870dba18ec4ec86b9003e09ec00283cb0765008e214802f12de0a8c011400f800e0a3c54483bf0502141404a816d05122ff41ac8a811506288c21a803b041e002c0018137001e001c21a803b041e19a43ac874508521b5c014400f80562a0451187870dba1d94399863b13b21ae44db801f04f61344007402b805e0a8c069831f01ca03b4038401b95022a0c001800b000e2a1400c87490eb629dc00d402992de008e3e8851a80372c845408a230f0e280c04481290bfa22142a0813d034209ec3e98237047623d447d84588033) (ReplayFast.packedGroup 4 0x38c1f283910c9a14f444787f9066e1b8c116855714ce0004136804d0be613fc05b8803056221ec1b84003800a001c0018391150e14e414a8a85088e00740518a89001e0bb424c85150c2613940a983650be602b40aa83730745001e53e80090e3a001c543816d000a2a0c010863915122ba41ca82ed001a2a0451187c7024e0134433829d040a161c36e82fc8013000c0038a030c9a2a1c0b680050146083c0718a8300121f7c54482ed14fa0e540058ae90ffa0034540868f14461f1c496801305360a7410282eb0dba00441f983f50266163c44d89c5026a04ac420889e8027000c54180090fbe29f40058007150e00141ca800d15022a24574816d0146083c07186fd011214f4371886700c5004638f818111ba1b145a68bb4801b2a24574800505da05b4051801312961a1410281db00ae17d2005ca87000a065c544400995062a1c0b680050146083c0718413151229f4574835b094e0e5443386e31296002a003c00d15022a145438a89000e1b74002816d0146083c0718a8314460044148871d0c82009c53e8ae901d21e3438b8b4d01020bb41ca87fd00e60f241ad886700121b3a008ca83001a2a145438a89000e1b74002841302da028c10780e314fa2ba41ad8867001500365448a87000a0b941b78a8514fa0d6c3464007800a)) (q (ReplayFast.packedGroup 2 0x5b400280a3041e038c00382950a722a04001864d15120bb426b8a830d1e288c37e800108be13345438a830f8e0dd414a83fb09b2219c11a812706e22e644b788830566067439280f9025900065438a8914fa2ba40028007052a23dc29c8a830dfa2a043e38a2300061a3c05182ed09ae0da41b9816d041e) (ReplayFast.packedGroup 0 0x29fc00a8005150e001c29c8a8102da00045448a8314461f1c0574001950e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080004000000004000014008000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080004000000004000014008000000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080004000000004000014008000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 87, 98, 100, 122, 158, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080004000000004000014008000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
