import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa33462845)) (.fork (leaf 0xf21a433849) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17a2744681d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x17e2ec578ab)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1822844f899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744888d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc33857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0x117197) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xb8d6a236)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0x18628c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda19416825)) (.fork (leaf 0x1622bc54831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1101a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12681c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2dc53837) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b45288d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1762744d81b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2022043e841) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc31833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2644a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1a233c668cb)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a23344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x116a2b)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5b036)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbdd742e6)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3345686d)) (.fork (leaf 0x1be27c4781f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b23544c859)) (.fork (leaf 0x13623445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19e32c6388f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2ec4e89b)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c4b857)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11f80e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a625c49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da374688cd)) (.fork (leaf 0xda1942682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2744680d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ea2d452895) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4e01c)) (.fork (leaf 0x1d62b45588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15226444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x104159) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x16e2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11018f) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ba3544e895)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d239c54869)) (.fork (leaf 0x1422744d88d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc357f2fc)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3184b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x105147) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844e821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x72064)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xbfd782ee)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbe15c27847)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x103175) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x139842))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xb6d66234)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x10616f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac71863)) (.fork (leaf 0x14224446889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c69857)) (.fork (leaf 0x1021f43a86d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x19222424809)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x1422744681d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc758723e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c437831) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a625449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba354668c5)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646a899)) (.fork (leaf 0x15224444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb1d5c2b6)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e434859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2b44682d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc2d7e23c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x20220438841) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1111f7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1de3ac678cb)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x202384688a1)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11d88a)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xb5d64234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de33c6584f)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x102a03) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1322240c809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc658523e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043f879) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc31833) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39452865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1de39c678c7)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3446688d)) (.fork (leaf 0x10616d) (leaf 0x12589a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c6785f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd219c32863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x5702e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x125643274))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbcd722e2)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac3184b) (leaf 0x123816))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3946686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a899)) (.fork (leaf 0x1922a444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11a804)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1d639c718a3)) (.fork (leaf 0x11318f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee35c5b897)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744d81d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4581300)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2582b) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f81f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c64859)) (.fork (leaf 0x14624c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1de3ac738e3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x10215d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x79072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xc0d7a2f2)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1141d3)) (.fork (leaf 0xf21dc39867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023c460881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x111197) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xb7d68236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10f1e3)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1622bc568ab)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3b47586b)) (.fork (leaf 0x13a2544681d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433829) (leaf 0x120890))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c63897)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a22c448889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722d452895) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x85)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x15a29416825)) (.fork (leaf 0x1822c457891) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1131a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c71867)) (.fork (leaf 0x16a2744a815) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb155b2b4)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x12689c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x134838))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11e88c)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e2844f897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043c841) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x16e2bc53827) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1da3ac668cb)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346288d)) (.fork (leaf 0xe21bc3384f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023846f8a1)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc33857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5582b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11d80a)) (leaf 0x1121bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb5563234)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de33c6588f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2d4568a5)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11f88e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21c434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c63857)) (.fork (leaf 0x2022043f87d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128820))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da394628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1be35c678c7)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3446688d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12581a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x5602c)) (.fork (leaf 0x1762bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d236464889)) (.fork (leaf 0xd618c2582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235464859)) (.fork (leaf 0x19226444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x1ae2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0xd219431825) (leaf 0xb355f2bc)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218f) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ea3545a895)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc3d802fe)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b435863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x18622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e4748d9)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744c895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1da3ac728e3)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x73066)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xc05792f0)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde19c27847)) (.fork (leaf 0x10e1b1) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x105175) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e460881)) (.fork (leaf 0x1762bc568ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11b806)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x10716f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x16224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021f43a85d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17a2844e81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xc758730c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021fc3783f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c434851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ca38c52865)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1da394668c5)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2d452895) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x87)) (.fork (leaf 0x1762b45582b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646a859)) (.fork (leaf 0x19224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c457891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744d895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f23c)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc3686b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x12622c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1b235c6a8d3)) (leaf 0x1f62fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x101147) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e27c4888f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6d05a)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xbf57723a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2444688b) (leaf 0x132834))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ae35469893)) (.fork (leaf 0x102175) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xb6565234)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de33c6388f)) (.fork (leaf 0x10416f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c69897)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2022043f841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea39462865)) (.fork (leaf 0x13a2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ee39c6b8c7)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3446684d)) (.fork (leaf 0x10a16d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x114a27)) (.fork (leaf 0x1c22844e899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5a034)) (.fork (leaf 0x1762bc5588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbd5732e4)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x123896))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a859)) (.fork (leaf 0x11e23445883) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e234466851)) (.fork (leaf 0x1ea1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb4561234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c4784f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1d639c71863)) (.fork (leaf 0x11518f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a472869)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4d82302)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0x122894))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646b899)) (.fork (leaf 0x18624c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10d1a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1f63cc758e3)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c629451883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xc157b2f4)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x124898))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2e45a895) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1181d3)) (.fork (leaf 0xf21dc39857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238460881)) (.fork (leaf 0x1762b4558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c63867)) (.fork (leaf 0x114197) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb8569236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10c16f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10f1a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1131e3)) (.fork (leaf 0x16228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec568ab)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f42e83d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc8589310)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x224c4468220872720fc51e887e870f24441c3438983da23641c3c91504410e1607b80f904390e0e2678496870322cc45b821a83db2b5446a81ed11b10dfe257874c86fb3d5c7b342ad855a37121b4c2ad1b850d761568dc086b70ab46df4357855a36f212bc25719b10d4612b8cd6866f095c66a432d84ae334a195c25719a1097612e8cca86530974664432784ba331a191c25d19890c6e12e8cc284c30984656431984c232aa18bc26119510bf61308ca685ef098465242f580163272179c289188d0bb61448c4485bb0a2462142db8512310216cc263184909a61348c1485af09a4609427b84f6301a145c27b1809097e5fb828b04be2fa216ac28b17c90b46561867a859f2b1c2b24255958a0952032cac100c90b361a88ad6859720544e242c580f20b061ba80e8857f0dac19942bd959a1c3c5b2870c85771a1c38642b98e2619bc37742b78c8e192457442b38ff6275c41642b19bae205c6ec42ad9b7200046dd42a9995e19dc65842a78ee21dcc3ba8777044222a44568ae8854b0d5419c42a1834a2b32015c0e9005603ba142c97512ee086a133cc1d183e09962d18ace84c332841138ca284bb32fc660869684b732bc5918cb084af33341168cce84a7178456940db991a322c6308b1c819b033463b400b8016321c63b811f00160a1c1448c8701b630dc6238c5900160a241318c8701b632246378c7118c2315462282a11869047e6258b1b1899036e63b8c2d161e30ba005c2a501b60a24624828718760a1461582691836047c12b825b04ba0984129800b1eca3d8c5d5400b80162ee2129c253178d09861328bd084bb09845ef425b84ba2fba12bc25717fd047e1338c0c81b70a24143826304d209ec62e8c5f189631346238c37187230b46138c15180e036c12f825b17ce2fa45f18bd7023e2f5206dcbf701b62fc2152c289050e098c6398c7518c20a5462c8c4718720a866128c1d1612307a14acc6118962c5c626428b85162f4c1118bd48517096c5eb4289987a08a461f428784c60a146144263850e0a24131825f04b62fe45fd8bf317ce2fa45f18bd7023a2f52144c27b18110a1e1348c16850b0a1413d826718150a161348c1884f730040018c0284d3303c1128c1084cf095c1318bfc84af097412b8bec84bb098412e8bdc84c309941308bce84cb09941338f631ec22ea2133c00b176d09961298bc484c7095c12f8bea84af097412b8bda84bb098412e8bcc84c309841318f611ebe2e9a131c00b176909861298bc284bf095c12d8bd884af097412b8bca84bb097412f8f5f1eba2e9212fc00b176509761298bc084b7095c5e4825b04ba3d6c7ac8ba084bb002c5d7425b84a62ef212bc25704b63d747ad8ba284b7002c5d84257977e094e5628bba80172b045d6400980122d6c005424780122d64005424580122d5c005424380122d54005423180122d2c005400780122cd40054005800a2be4003422d800a2bdc0034229800a2bd40034003800a2bcc003400180022bc4001422780022bbc001422580022bb4001422380022bac0014221958e2b0c572421d958a2b04571421b95862b1c570421995822b1456f421780162afc004421580162af4004420d80162aec004420580162ae400442039536002a0feca55001507ee529800a83f3294400541f792aa002a0fac953001507ce415800683e320a400341ef904a001a0f6c823000d07a6410800683c7207c00341e19036001a0efc819000d07563f5800283a31fa400141cd8fca000a0e5c7e3000507263ef800a83631f74005419f8d6e001a0cec6b5000d066e359800683331ac400341918d5e001a0c7c6ad000d0636355800683171aa400341898d4e001a0c3c6a5000d060e32f800282ff1974001417d8baa001a0b7c5d3000d05b62e8800682d7173c00341698b9a001a0a9c5cb000d05462e48006829f171c003414d8b8a001a0a5c58b000505262c48002828f161c00141458b0a000a0a1c583000d04fe2c08006826f15fc00341358afa001a099c57b000d04ae2bc8006824f15dc00341258aea001a091c573000d04862b88006823f14c4001411d8a5e000a08dc0070a5a001208cc0070a56001208bc0070a52001208ac0070a4e0012089c0070a4a0012088c0070a460012073c0030a420002072c0030a3e0002071c0030a3a0002070c0030a36000206fc0030a32000206ec0030a2e000206cc0090a1e002a06bc50700110356281800881a713fc00440d189f60022065c4f90011031e2728008818b138400440c389be0022060c483001102fe240800881730e0c00440ad87020022055c37f0011029e1348004814b098400240a384ba001204fc25b00090266114800081170894000408984460002043c219001102160a98004810705440024081829e001203fc14d000901f60a4800480e7049c000407182460002034c11f0001018e08d800080b702240024059810a001202bc0830009014e040800480a301f4002404f80b60002020c059000100f602b80008077014c002402d80a20012015c04f000900a60168000804f00ac0004025804e0002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b2a2ecc2270cc5087e003821e8bab265c56c45d393322b622e8c6ed1595170e3778aca8b1b1ba4565454b93362b62284ca6515b912663a68ace862f264456c42dd89322b7213dc2250b19061e3cf8ad280130024284417f95962b64098818702fe0b4208fcad9145613f427240398072152c5654093862e024c64a80db1916323464b863f18ee31ec633827b1896094c62640938b860b7463b811f0b86024c13d8c69189e0b6c297826705ae0a2c2b882d517c22bfc5f1411f98c2319c08f827a8127312c0498c4c897339e425c8e7a82e705cc56545cf813a026c10c45cd8f52168430445cb8416011407445c99a221c6c6894535844620cc2af85348b8f24944968ae88ae315c45fa42dd85ba31fa1f6c3ed1e5d17161f68f2c8b870b74640426784ce3082297c52f186117060dd872b159916fe567859f0b4916ae3838acc8b4b2b3c3ba87508b473c3c5208f10856b38a415a8e2a8b1f358c3bc8d648b172b3c3b9866f0ea9162673c89171cf5161e39481d704421616002821c8b07367c1098d9c8b0335c46b18d65166515fe71488951c5515f64938ae886672b5c1998b15067915ee56a834705cd15e62cf893d0a570e542958220835b06b456645778f862b322bac339167e0cca2b9c913121e2ba21b0cad9047a12ac1e3431195ae0d041b0833c85eb118c0ad843085db1b04364821a84272b4c10987cd15990b66566869109a10a56095813f10b50a2636c86db04350a1e111853484c71b54366821a84c30bfc732425d90622874432425b959e1d545ba875084af19b43a6409980e6026410c40f38d121dcc3b340cd81da2c3407940c986220c34573400b84b615cc12b825d04d232f413082ed05b2002c1318287051232746458c9f18960a540648c4d191a307c2f340c9984a30e40668c4b1916032461640cd988e30d46228c5b18de033464142d985b2315417a80db18d50bb617a80db05da31bc642800b193d15ce2a68ce684b733ec67c857319d2096c675457384d232e41948351063315346724269863215cc16e8c8504d20bb4638457399360b7463f8c771932323458f8c8a85bb09a46368c6b052a09ee12f8c5084d3097c16c8c5684bf0b742b9857504d209ec2b8825e8aeb099c61145738a5e30ca2b8cbf1009a2fca2b7cdab000e36b22b6cde5000a379a2b2cdf3106a37d22adcea906f23a9a2aacf07144a3c221f6c3ed1e5613f479443ed95b20fb479584ad1e510fb61f68adc8a9f3d1c1238f4885e73d3c0048f5085db0b6462d82f30a5e0a1c61b42d985da153c13382d88a9f14bc61a454d99b62b4c36e8cdc8a8319d43a645338d221f0c3b54531959a06dc01f83ac8a5f30b403d8c2e8353322c64686570ca208820d2ce231c6e38e47148e2b1c3a2d1470a407d959a069403e81a88a5b08a410e452b8ff22192294c93912662ba2293c4ad14b2127a292c7750ee60e52290c00104e61482291ca3514362852290c2350455147e3a98ace8a3b19d43a9451b93ce273a28cceed08163bba28bca1f142914564188a1d1429144e1d9821a8a232b34384818902860882287cad9132e2e244cc450d8a0e1e241e0450b91a62b520c4cacd09a2062438445078f1a1e441ca45059cf239ec18a892f15a912b625684fd15b1127624e8adc81470c0405183048a0725844b1821a89ff1bac56544fd94f22b3a27dc639044113e641d883d043501362b1804d15990fd61fa83f7043913de1d483a7043113d646a8ad489cb264c56c44e3948e1342270c6530caa2ba226fc9d913aa274c4eb82210c9a136e3278ae889b33bb44ed8eee89a724ac498822089a31c1456644cd8cb2196c57444cb8b2e1812263c7350e662ba2260c4f115ad0fb67948f2b07da29b456a44bb872a08843f788628973248448e8220896f27744f08ae8896b25b44b5821a896320dc42e44af872a217a250cd171a55126e2d68768891b2b4c35d879e890f237456a4485902a291c1dc4483871a100a0e5c1cb03a22172240c16d02d2180a23fc41115cd11de56681af164e0eb2239c9c9171a2732238c3c110bd1196335866288bf3c5c1218f1888b70e4424f43159cf20c5473d44599dda3bbc4f389e90441114e11087f911b9113e58580ec889b0ccc56b444b8d7a2852221ce4b1cc10ff635e8a4510620ff221bceb304623ad220dcf35083510d61998ad688670e6c24b441d872212621f3c3e71e7d106e1f38f3c85c70b8c56a440993aa274c57444078f922b4a201c4ab093d060e0ea8182831f2b2c3d7818e847f08fc20144058ee61db20c7c6c5031d100e4018ad8831f2b2c375818f0dd1100619a8ad687ff2a0457443e3951a0f8a171c2e3166e0b921fecb9f14290fee77683f91ddd0fb679484b31e550fae4448b65110d0fa642e8b9110b50f9e79c82451e750f9654283e38d221d921efc8911452217a1edc4ef15ad06be0d78acc87a305b40c8822087870ccc56b43c1911e224457443bf95961ba45be86e68307060c10d43bd87962cdc1e643bb95ae250c19a43b991022e4443f438987122b52138cacb0f5e1b1413843b789362b721dac7f310b909c6565854714461ba2135c27104d60862041cad9078e0f3c04183f504390ece566868d0e090ec611386690d82198a1d7c313061e08721d6c1a915990e963c38394873f220c5c68886873b25c44b9821a872b) (ReplayFast.packedGroup 6 0x1e461c382210ff217f23c7cad9143a25643bd478d88760bd23c5cad50ffe29dc27a47878a8e28ac42e47839276151c3c147858c720f423c1c5a10f6a181208fcad90ffe19d408f478195aa08841c3859f0bf912ce53d84b315a91dfe09f81350c0d1df624c81690a3d1dee56c87190e691d563d3848c8ea7025404b82188ea307740ed86fa8e9f1a243b5417b959605d4590817a8e972b5411d830f05cd1be61ca877f0df11d265668a4705b11d1e29e82868d971b3c365821a82bf057c10c433f86d6024419f47418a7e0a1a03bc6bf00ed1cfe2ce86370c11101634484048e7708841ca880b11111cd656c854b0ba61fec399c67304411cbe33986448e5b25744af821a8e571fd431145ad8b5a1dd40e1c76d16f61da20dec1bd03860eba38cc9d713b20882387c031012e0564017448389062b72386cadd099e125c385c1dd03b60862384c23704551c1e0d981b7075d04a609d812887470e8c1d082188e0b05c4594817289fb06cc0db821c896713f42598ad88e07178c13d435986b224f456a46fb85020a0c10c46f987821dec1ca46f1901e188a377ce851d0e0c547368e4f1cb11bb67678ee086b73b0c74f835a8dd739f474746e99caa39ba373ce551cd11b867178e428cfb0ac470c467b9c0a38622b7ce051c3d15962b785648cf335a46be46719ad2360a335c5691aa5198e69e8d528cc334f46ac454d8a9a34aa17bc2f71a11160e6778d088adb0bdc681435799de340a191c2d70b0638c216bc2b10ada386a158c2b105ae0c8c1ab8dce85630ac470342d78b7a0b5c33d8d948b7b161c33c8d7e8b0f15c43388d6a8ae315a43358d548ad315a43308d3e8ad315342b88d2c8a9b0cac2a68d1886570bdc1958d0485ef0c6c17b8cf08aab1c840e785868a9f1b2c4af82270d1a19b433144dd952e16f223ecaad0ad111ee555873a88bf2aac33e432988fa11ea12cc4dd04b1097e12f83288517097c63d828b0aaa324a18dc25f0636153c63e43ed88be0fb234ac45f0d291a4e34986948dbb3bac77d46d79dd23bea36aceeb1df11b1e7748ef88d833b2476d46b99d923b6235bce9706d11ad673b8e8a8d6739d474546b19cee3a22357ce751d111ab67258e628d57389471d46a99c4e38ea353ce271c791a9619b8e10855b362415646a39b160ab2350cd611ae91a7e6af8d748d3b35846bb469b9a6a352a005c00b1a490d460058d22865331ec18d425f8652097c6294329989e31a2179cf4105e50c667a08f448127024c68642d58126342a005c0930016343a134c2d519e5024e34d831906a20ca4049826919751a6e16a8cf68d330b5467a42f39e860bca1f3cf3707cd0fb679383ec8d2b3c941f645c59e46171222fcf0508bd1a4e781845e8a5f3c04297455b9dfe14ba1b4cea506d10d76751835c886f3a8421b855b1d5910de21b8eb88b07385c2b6c2b11c050cde6ea8336865b374c19643279ba20c9a2b2cdcd06450ac61ab85650ada372c1588dda8adb15b46f445658aca37da156cd9b05590bf66cc82fc85b7365c16d456f9b260b5a1abc67b06ae15bc6c885831b4115be2b78dae8cf735ec33ccd670ce33544335cd3b0cc334a42b8cd150a9b3404195c2f719d90c6e648828a85ef15542a6832b063632cc64782f68a9b153466f455598f2153e6278c6484cf2f8c133437d97c2099a179c37d05e6153c7a642f385e63d521bec37d0aaa153c7a5455585e63d4a22fc45f1e2a1554786445f88be3c72297c52f1e261554785452f88be3c6a1b4c3690ab63ac21b4c4371d790d761ae855b1d5d0d7621b8eba86b70d6c2ad8eaa86b710dc75b4337866e0d6c1588de286b715b46f843378aca37fa196c32d066e0ac46f043378ada37ba196c5651bf90c9e193832d0562377a196c56d1bd90c9e2b28dfa86470c8c19382b11bb90c9e2b68dea864715946fc42ad855a0c8c2c18da8864715bc6db42fd86d20bf42c18da685fb15bc6da42db86ba0b6c2c18da485b715bc6d942d786b60b5c2c18da285af15bc6d842d585aa0cdc0498cb7064d0b562a68ce285170a2c196832305fa32d2145c54d19c1099e16d852f04ce0b5c14582d50ae115f633c8ace83bf0e54110886303be22122b1ce791cf614142be451b9016146a271cad706d615d2270cad7068e0ce21b8c371067111960228acd0ac6138a22dcadd0956116a03bc22708c90176112807700b9137e4e989d509c2137a265c5dd09950ae615c8aca85670014159465f860a2cf4183465d86122c34181464b959e1d545b5875282ab08b41fb8139036604bc0aa444f889e03c21dec3bd15b119263848acc892f125c56e449f893e2b72323c751159d19163a78ace8c871d545674007800e1f8231ac70b159918ce3868acc8c4b1bc456542df85be2b52311c0010fd918761218a568c2f265456c4245848a2a7a280c0051059091e1238500867b0cf456b461186762b5a2ffc33915ad175e11485d68bfb236c56a45fb91ae2b52115c001045516ee03d8ac70b7517e646c8ad4846308c44ab43c7878e2b62094c22702510b861708ad485cf0b9c56a42e585ca2b522f0c22500b900be111802e835706ac56643cf879e2b621e2c3c515b10f2e1e58ad887930f2456c43cd879a2b62244c2430911069e0d38acc82f705ec565417582ea2b2a02ac00300a905c60b88aca82ef05dc565417982f2))) (q (q (ReplayFast.packedGroup 6 0x1d42f049c1882608744f389c094533a1477a8e931dca0d7450dc9991da9281e128865c9407118c15049f981d22c4c07549f78f4e12624facad505ce2c1c17049f38f8a1d924f8c9cf16f227224f7c079060927b63d485a10c092786498871913b7000c18f821c9383000c11046239026188a4c3c03f130d26f656681ab160206b24ddc7ad0ef926be565813102ed1eb63d387ad02e915f6076805101d104c6098857d15b126a64d4802b014608724d5c57f1c6526a607b806f01dd268e4a1833c83af344468981cf03ae08724bdc3750c6f01e418044fb8c6e13ea040c173010205d24adc0fb01fa2b9a053c0a7043925065658675143e163220ecadd09561072469c22d04411f9e12981868fbf24dc4a08ae88b471f7c2d188d28fbf2b642d18ee70dba25ec3ef437d8bb6061a154c5a312b60df471c8e491c661f9a134c2a919fe2b345658ceb117e09a46838d1a8d6f168c3ef469992b61ada1adc37d12b60d6a21bc95b086d1596154869885630fcc2b2426785520fcc13382b11c3d0c9e1f983268b0f0aa413385871b050cb61f9832c8d4b0fcc35242d585520b524cfc2a904d10bde13382a905ed024e154809285af0aa41f9826705ad19f613382a907e619f2335c2a904ce19aa2b8c2a904ce15c2191c26705520fcc1918e428adb099c154856c8b7b0aa413385bc8a9b0aa4133854c86570aa4133832a86370aa4133831a81b70aa413380da8ad30aa413385691ab11a6e005869a8d27168c34943ed8b460fb234ac5a30d2914be2d1852e8ab7168c2ad46c186fa1b0235cc37d0d710d764ad835c86d3256c74c836893370df4762499986fa3b1a400c5dd0bbe086a11fc801047e2b52142c5dd0bbe0a124cbc42f1df9265656789938eea096a4c8c2210e32202c4e548579022215a2fdc5fb170a17e24c6c45d027a0a824c3c1a7165606ba4c2cad5075e0b8a4c0c27304ee086219ccad706960ce24bfca850d221daa2bac57515ad18fe646863f191525f656a8e51062a232a4bdcef509b125e63da858c92ef099c154832b094215342e48cfe856b0ad470e8e011c11097e3e2825e92eb20bc419821a92cf13c456e8aa915a525964188a1492af2b5c13a834f06690d463d38ace80170aa41a8896519fa209c4ab800a92cb0b540054827917e33a21becebf12de3b02154ccaf06fa32bc658882705522b3a413c13115950df656c857d1961099e133854906f90fce1f9882715a9256e74e8e9b1285255e13480928f231e4456a49558b9233aa4a9cadd0992120a055c0ad01560c12187c88503120e52124c249061e19723f7c7ef100e188a0f1c1e313992546128836706111fa63f48acc8763086c25a868f076125365438a91093d24ce018802e8fe31fc456b492d84ca1684172492996ce181a492cad51002168427a492184ca1684171472f922e2d9c397473595b22b3c08981170ce61cd40cf851e923b1174218472f959e1dcc3974917959e1dcc339851e921720544e843bf959628ac33a83be83f728cc0fd89ce920b08dc476490390be07a442e41918932064432348ed849a08aa475ca1d15b104d609f81350c0501ae408821a80bf01ac02f41e383c62712471cad704fa23761b3833291b70a8403486fa8fdb0e543f682208e272b343898685057920861ca88208fcf391c72f8e710fcd23661ca82210ff6219246bca850e9d207e40f886485732b2c389866f05722d8431248d58e260882469cee70dba1f7c468cef51dee0fec76e8ee2838f34440e38d12919f1a5c3b548cd959e1dd42cf849a919739647368e8089372b3c3228b730c8d0a2e1ca85250935097e2d9876481b7097c06d828a807b00f416f48c983f62ba2320c641078123067048e1c8e6334443988d12917f34440dd8d12917b39e41928e7a91772b2c10e84fd006a05ea458c8930fa922b65668687139a067431948a99da23b8a412c07901d11fae4128acc8ba31fac2e848a786320bca411cacd05b21a4441148879a221ca468948819a72350243bcacd0d0a18cc0cd876c90e72b34342876b033618ca438c14f044121ae1b5886981e2028c1c244d39cf2134c73d416982fa05a42fc418b8ed2062c3b2416b890e05ac27a48578fe6188a235c46b1599214613f8279043120fe4c28498905b220c5c588849057155c44143fd94460ff2414cd110e42344a413cdc7047e37221f9cdc7100237221f8c3f307e120963488a3f05b2208e09286328fcf1ad437786b71d261ae41ae87e690331dc440c4821844214ac3fc881f96c2218a3a7c7730e9d09763ff825c903b066428f481b8a06145240cc77715d120167388e8480bf017c2f04511822a04440938510818303045734803872a088440488888fe30d2c20047ed8ff621823f5cb7309fd1fa651f82d88fcf1b1c76387df0fcb3b543f1cee51de91f8640a8a3d11111f7e349855b07ce171418c841b05e50fc61f88ae68fbb1dd411047d995ae17fc5a084008fab1f545c587d88fb7288c42f47d98ab2291444247d790be2e1443047d58ab2291444147d38b3209ea242c56109091f461ca82210ff609723e6c7750b621da23e0c54310be1dfc09f8b670c151efe2ca827a8287151442f814309fd14e629c82868f6f1a143b9876a8f67067c0c6876a8f3f28743cac7ff10ba04d4432445395aa0e241c3859f08a51e4e2a186390c15) (ReplayFast.packedGroup 6 0x2c6419e4b5d83da0f425adc68713b22be23eec7730fb92ae65468998808b191c32584b3157100ce0198044820304c424c406d840e04040364b598b9e0f0a062c36b086903061e580c1078e03141e540c395b22b74251849f01860f3a191cd271c7e2c5416b86e116aa0c8a300c60110b915462a8853896af19c416d437386e600222a2c54504412d563758e14969b3cc45478f328d37349c698869a8b0335742c04b4b959e223444983951693166c0dfcb3d168906f60de81bf01912d163048b5f0c19207656b825306da113214ac19f103904fe14a813f1726218a5a0cad7106a094c1b583c2967f1324547899887a31d0c2e6860502560f4259ec49907a2191a094c12d02512cee56a87f916192ce656e84ab05b92cde56e84cf15fd2cd656e84ef08392c7e06f855f16352bfe56e8aff092d00ee01d821c95e73b8c7408af28def2b5c1a78b1e8deb1bd437b81e29667286c772444b9446112a0b0cad913ae152a0afc16102bd2cbe33c82b09657157c4424b2790162212588c30716220c22592cb150b922b2c0eb8105149d2c8e56b8611168617fa30bc1310c2d2c7e56b836d163b02443084b1b89f220b258bc94306790c6e18d8b159896094c6264abf9a86355c55f4b138e4e3882586cad512762c32587cad5067a24f4586c5a10a152c2e2558391083a2cc424f4b0995ae0d2c583c0910bfd2c0e41b883904352c0656c8a1d0a952bfe5a7849c8c7f2b5c2778a9486370c6c06d863f18ed210e51f89591429210642088430c092bf636c85d895f3272c5c789cc95eb01bc57a48d3863e24ac469463789ae18da32fc31300de197a57bc2db1ada360257ac3250cbd2bce21b8ed095e31a444e84a598b4a2962577c12d078d011e02680471109016616f805905cd0b6e36082da85631b0415842fd8d820bf2351c6c10d450ab636082ac85af1b0416b467d8d8219f2191c6c106452bb656c84ab071a0f3a575cad514d613d2469c8d304392b9632384990c06048c1e84303860a0c0c1bc881711112b8e76e83371dca168c36e8ed10d6e3b3426c8ef4808b0274022802e894b12942548a9a80a70c24029830095c3151c565450995ba29ac45a850895bf258c53348819ae216042c7888095b7290c554849e95a32b3c292864a9593012c0664ac7872a14ac2a287d6958b2b34343871d0c652b0e43b8b6d10e52b063e1821b0d161db239bcd110e6e344a0c4cacd0ac21f240c448a19c5222847154abf9ade34dc3314abd938a2e644e34abb9dba0f5a376cef11de6136476686ec8d7f3bb477789e90d7d18963128b610b852ae61e3813182622b3a3d8c11502321e423d1c7a30f622ba23eac07b0ecd144628887d4956f1a3c2ec4ab595522b4a559c07906d60c02558c6550a86180a557c64d0ca61162360cd8f0f723632049c6c101262ab468340938126347a556cd111a2633fc5978cfc8d7f3bb435f8eee9557177c3a34171817a02ec0b84aa5959e29ac2d081310f521262550c4ef0fe12a7e56c86750ffe0c5e18b8b9909c92a765548ad28ba72b6430b8b870ba5178e2f185e504352a6e0dc81b515cd165e2cb827a95332ba43bb8a710c8d2a5e41a840080570dac0154a9595ae0d9c3e74a8199d6160c5658d1b1a3a22fc536ccfd06ad296e56b836d10a211323e7cad704da1f3a52cc1910441293654784c913891a8656685610d4126b67408e830b12399437349998d2228fc4e247cf868e0cf23c3c7f50f0d1a8656687cf05b10716778852e837f06fc0e283ae8d3b1a8434e8d631aca356c5998d4c82a7181c0a98604915f290c56e46f984960d9c18046b99c5222bc71543f38b5a0e7c1ca86f90d121dac4d889ad07710da61b483f2864f0da435c42db85b60c9a16ac2d51a3d1b060498d2087e72664360433793323b5a196c32d07e60cdc7094a35865a383a393c32d1c190d7674a835c8e470c5456a84d30e4e1c8c2b1446b949a11aa3dccacf0f7127062818a6c874700541d1498d81c628d2482c279120923ae49d8a8090af2964567437d95a61f241be482f905e215a397c163131908e63978ace846708cc11c823711d621923aac75515a51c0e2cc8702880725a456e895912de100c56c43b181ce0ec2499c04512651afe20a89c08bf717ec56a4521871e093c29045a78cd21afc2ec45918b4e164438144ad948612b452d849c80cb099403245838aca160a036c06d01dd2a4e511890295231ffc50e885c950316845404a898a86218a543c4f704552a063ff8a7711bd29ee749835c94f325bc4b482dc94db086c131868b14cd0e8e1d188ec9283151c42e453b959614ec4a04a678cda1762532c1e30441296633287730c85295e1e483cf026228942c64a558762086a529c3970732086229bc537050d0ec607180df076129460778b0101e11a6634c86b89267023c0ac8932949f0cac2a684a1117e33f24cdce81086f266c7488436949718245ae860a91ab1c5c46a4105991a041464546eb9c522d14715435b8dd60d6a521c4f115ad290640a839294731da45bb8766896712cc56742cb947a0b2a51ac3810fa528c66a6858f1aae35b24bccacb0a8e25e23f2c55b13321f92517cef50ab518d65668687148e16ac5c086348b172b3c3da858a8b0335cc2c08d4d1aad28b612587088cef14ec143447f9dda3bbc28c847e826304c433b8aca8bc3)) (q (ReplayFast.packedGroup 6 0x11c0744b3d896612ac59e4c638fba1d743ac81e298bf1ea462ecb83030d21c656686d10f861a444384c5b95522b7262cca8f150a2bfa62bc57f181d196656785a10cb2196c54cca99159d16ae09b81230b5531563ee8c53956220620b7cad90cca05bc4754c4398860ac2296ceed1dde116420a84130a59210e50e88428e67275c40589ce8253055c094450f8e66143a58ec36b163931461b589ee989f2b7459b870d03ba0262626c079041627e24c8c11b022a04644c848cb949e2e6c46584369897104c1e74b0786d62c1a5f5c1b517d53126129836b0ae90b3e02682ce913b38a444e8e2a988f294c59c4c4585623044621c8ab0cf130e61e58b4f07892b8e6308ceb187212840028ae2919338a471588a111912f165e28604818304bc0604c3399d62b2c5668cff117e30ca4d5c9ab1735310670e8c34981b0dac61743f79c2a15fc60640a787aa0f4c1fb80a6987f2b5c2e780c4987b361417e4c3b9a362e5261ccc6119d62b2c2508977105206a261bc5551a2530d67198b9a858b082c1624c3386ae128246ec8350303237456b4037807200dc42e4175830205d2618cad706ce0e5c1cc85cf07860a744288c2f80ea0c025d6c93b175930b66c082db1c1130ae5c18a14985328744ac8b831429309e5fe8eee984b0dac2e78574984729ec7408c1a9843173c2f04c1f94f62ffa605ce370d5e2e4434c8e5d0d8e39c46054c1d8942350a12ac0a30602205c12a4c1b886e293a237c47901af035c23748ab8942198a35cce291c561ae44558ae891a71a244f484728a2724c44694263959a098c2894c198cc62cba60bce331736396260ac7ff160122b641188ac98271c644e54c119a22344c0eb82290e41303e7328d5b1102361417e87271aae35b43548e211b0238dc16d8b911c121ab4606ce1d0551302e51486b6981300140d44871959a21c2603cd8105b5029e1848053014d301673884370d6a1bbc53d8369149d043e0878ae6980701e42e54a65849608aa2dec5bd056122b64568a649803026c03a80e897ff1b1c50d87e38fc61ada5fec413082a08725fdc9590a292fe640b8300975b0e545d64bf78a86217a5fac959170628f428a4bf392de2fc628a8ad897170e1c4018221072a2e2c3fc85008e272b343e18712866b0cd456b4bef95ae02444ab4bed8ab2192244cce5b1cda26b444c8e8097d707fc0ba4a678d1e299a5f4c06f14a12f9e2f1821b0aba0a1a5f2c96b105d2e8e32386450f722e8a341c20901d919965f28ad88b8719943418afc8253076c09445078cde1e9c2e1819b0c950e9628383a497cb29dc3c74be380f227e25f0ca7514e22ba25efc0b1015e05d25eec21b0b6b16d43814bdb95b21ffc50e8a7709c92f0e5e18ad897b319ec3604bd78fe6188a5eac9150bf52f4e5858adc8a832b3c53b854097a3358c3bc8d64979f3b9437386dd06b6106a5d8cbb10c052f3609b86028ddb2aa4569441b9dba3b4c3768ee308351bd637a88d4867f0d3c19f4bcb95522b4a20dcef7083504061e783cb096604025e4c7ff0a152f1e4f3850097732dec5dc4bc58256182256fc5a104af29dc12b46cd8d9a1a2c56f4bc38f3e1e3a55cc8151571165e2db85968de31fdc378478b8b421e2a5e0caa915a52efe4a7894708112ef645e821d063f39e418f8e7a90e321cc29981e310e21d925ddc93b072a09725dcc11502322ed24edce791cf622f44ed84d2976f044c08b8bb48e532b643fe81608e431c8439482208a6f154c144853704352ed638c89cf08e6202c344822097672a341654bb1824604dc3244baf8d1211ca5d6c7d70a8614aa5d5c229044105a60f6816904412e365c682209753208c52c45bb829a16ea5d3c1230c052e964ef89e515d12e165c2821a974704c40bc42bf857e2b4a5d0c7750ee61e425cfc7750a550a2e3a7828a96c722145b188888e8f15743a348c991360882453c1f71191128e56e84a3097a127a44cc3151c9d17163ba877310322264110441b8a5e1a542e283e70836229a5a6c1330b551bb676e8ee30dd92c962e2841a962b128c2538ae6818b031456b4ae39a4e2c92527cb4d15c525de6938b15149d168e5a685a2855338fc5a682a88dc3349c58a89768d6f2d3435b46c19c7e1b82133cd27162a1b041334587962a349c2c346ad9c7e1ab2221ce3f08850bde58a82f685af2c5469382d68cfb2c54693867c8cd72c54693866a8ae32c5469385708adb2c542b645bd962a349c2de454d962a349c2a6432b962a0caa06dcb1501b5128669384a08ad3349c58a85688017349c0058d331a950f9e5a683e688372d3420d4b9b9c7e391a5cccd271a612e566938d2e972338fc7244b8f92761524302478b92761e2a5c6c80b0e762d8c4424b899296155c4014b85896a2e0634789c4884f0e5441644239296157443f42bf8842105c212842315ae2b3c3d485a1008a109c12982be884f24ec3ba87730846108456b85a10f52105c2128427147a0dac1e183330c0a28342a1822117021f0c3ae8759159a24740f14b8194261f9a022c25b00892dfe56e84a3097e127a5bec4ab16f107a609a8387044207a42fe4b79879e0f4c24f4b77951a256440a89ce874b14341d283c095cb150c572882c96e72b7424f8b3105b92dc6302825307852dbe2ed84fb0c1d2da61b683c296cf06441c44b3d83da2cf25b0c4011633) (ReplayFast.packedGroup 6 0x1324615836b03120c045b1807b137e1d92245c3d5147a1a82237ca8117290f565c18ad2860738d45cd41c980522b4c0538ad7147a0722142c2a3030107263ff8a1d159e29dc26485a10f5224ec0e482390b4a25444188395060630ac433807b0a7a17d43e9850281af28f44b7838d15b228744188c2a814f2b4c62d8ad7005213245678ad301ae2b64237893b0f5216845658a3d06d60f545358aa50932191c053808b0796122c2558a2515d62d743f985dd16820a141448a1487ab2b4c0148ad701ae2b64567846f0992164449d87a90b422a8c553896715b6120c25984990c8e07b452c8b5d054e31542a18b411432217a053c3d5014e19740018a590ff224ac46f459180522b4c56b80d7159e2b642378acb08921ea42d08101008a2b641ea84490a421324237893b0b420dac617865d014e000c3ee87f9125617f41b0812d0b9e260419240d792762b3c3d485a1147a2aa453b81c9143a2b742648951106230ac4b189611002181429e850303222d2c06b87d28a2709b40c04479870a294212ac3f104a911be1c68c5a810703f456c838d162a020a1e7c58f1ad90ece5668cff117e0c8a192cad704b30d1c3084255962a022a0e4c78b168e23aa0b5cc8d0216322a06bc07b0605028e1ba8c2e8117022c56c40478d8239e473d88bd008e19f2045c3cf16420f22023cc8d1916195c085851280532b4c62d846f15a6011c56b8a3d106230a456c81c9099e00a41b5809100f22acc5548b37018a076c0ee88510116095462782590b96009423c80d713f100a60e484cf15ae011c2378a3d15a620c46148ad915522a8c5c18aa7166e076c0ee8613005225bc5b984b306d6100c5f2896d0bc620c40518acf0b321c0c2c885fb00f60c041828817125e2d8c1e083b30729028e25a8746805328f4567836b106230ac5548b8318522b6459b81db03ba184c0b58be5099e1c3c1998acb0b321c0c2c8807b01460c04182881701162d8c3a982191126211444a8849072a17fc19c8029006200942fe822d064a144c45d84fd01620152387c70f0b3e01e41998301060a205c045893116c61d4c4228849067217f2387cc2b03122d8c40b8ab28ca7167c49885fa87671e840c84189909a0e542e18be682d72f946148ad9166e07742678acd0f9215841d984d102d60dac56685610f921c0c2c8807b0ca505ae1318be702d62f9456687c90ac20ecc2f1818904c62f9c111855110aa21344298a53171a2dcc2cf870e82d7088c6158a53080626d45b98b63061e12cc425884702d51c3e25984ab09e9194e5fc830e8c2721440c041c9947a2b4c237804715ae20c46148ceb133e024c34d8b991a6e351434e8acf1dfa35342c78d5b1ae21a8c5548f211d1a072463b836b01222c2406280db0aea393c5408e01172a1a941518e150afe35e41a941c9959e2b4c3e281c886a71aac2218d4d1ab6163c6b88ecd15b23b747328d411462361c17e87271c4238dc5c88e5d1ce21ad434c8c0f1b023bb477782db13d2105470489db1c3a3a147198a7b1195091e1ca88848403111c25383530402091a2d9c39914a6214438740c195b203ec07e80c1070911be4b38ad68393176c62f416f8b661c0a087cad914ee2f0a06ac7f9111a218a023cad7159e24ec2d08ad30f52011c4b7896912b225ac4b68add15b23b3440085cd0c0a150c29e84b504f62cf406a84cf15b50356567893b0b9a1ea462e861318ee16843028543029a11647908ceb133e024c34d8b991a6e351434e8c6106362a045ca8d410b021a8c6bc8d8505fa0cb476e8e6515963bf46a68a310b1e1d6c3e18d81008a2b3467f8c3305b6112405f8447117e198c51a8e010cf2382415881a51c4615bc5c886a70d5a31a45cd8e5f1ce21ad437783270d8e259c5bf849f0d6e035477a8ee514360d7444c810d0645011e6bc8ad315ae316c02385db021e0dac1298a3d099e01e45598aa912ce2d040628c2901160a7456c8c4f04aa172c012825908de03a2087c5db06d631dc7468253159e33ac4cf80930d362e6469b8d450d3a318418d8a81172a35042c086a31b0a0bf419687a90b4224ec7328acb147a3bf46a68a310b1e2aa46c08f2105b628d45518aa712ce1e6c6248b41018a38046148c2b1c123b340d28e2317221a9c356810f147a2d046158a19159e1ea42d0893b02de2ac43298a9882df28f45a08c2b14322b3c3d4865918523b3456c8aa91e42163c6a68e8d18b634dc6a085a112763b7477e8b3d02de2a3c24f8c311c2a15fc6078aaf18ca11620b7c5db04a621c4528807b0eca1da434787dd0fde2002087cc8d0c0625dc42686631c5619e4158856f1c662e6c72f8e710d6a1bbc34c8a7b149e10dc44c86c118ce19ea023cad315ae011c4b38ad6808f2b3c49d85cd0f521684302854302de316c630831b147a043c2678c5d0426011c567893b0c361732023cab3102e20c4615884d167a2aa403c836b166e07740ed8b73072e294c2e78046821f150c675899f01261a6c5cc8d371a8a1a745408b951a8216043518d791b0a0bf41968acf0f52168476e8e651dfa3534518858f1552360479082db146a317c3e181c90f8e30cc33186790562382c0d28e2317221a9c3568831185230ac7668a211432213442c8a991c5638042b7864f08b23a34154410d991604340874c698afe38ca633c2a31c2931963278a98808f)))) (q (q (ReplayFast.packedGroup 6 0x165c400821b15fa2b3a38ec71d0e3e2ba257ec93b0a7a27b257dc59f0b62175a57ccb5105b92b7e56787a915bd2bce06d8c7715d71ea41be45118a222b32562c0db06ad2a967108aa19c6e2262540c34708451a0604884008ccf258c333868115f9299e264849694af2b3c69b858f183127e6700898c93e701d407840c181822b624efca8d102a2af212ac25515b1270e7398e84937f20b409087d6936f01e452849998b9e172a01ac03500a9074e68881d31a2526362b7857f1869020e07b80fb01f2020a4afcb6b0bf9165e2ee859692a330dc688490d95e63bc233dcc450cf51c8668887211a251cf656b836708691a8e56a873d16b914de2ef80dd0a6d0b361668ad68b8725b42e1432d8d460cb2156c2ad06591a9635186a487cf0ab4352431987ce0c62356cb910d5924165c88e5e91332e4472e42d585aa2e62049c09317310bf66c382fc90e334745ca41e983d22b521e8c73d07a1219e0458a569097311c56e47c9984a2b5a309c61315ad1ec61298b688f17126c5d144878db6121a289c51315ad1cbe5838ad68e07317c56946f191661bc237bcb0b15b91a3608d87b08ce32a8456b464181ba26321d1c011074518d61c5815b087624722ecc6f715ad04a61cc81288403139c10045b592be299a2d7cc5d15a514363c58ad488472d8456b413f825604fa011c02306f20094226438f871e2412168c72f159901de4af868f00ed0aae09882d0832f22644be412595a6065c09285de84c700d407c81b7007e01520cdc6b10d32066a092cacf15a6065c51e802915ae21c45fa8ad90e06259c554879b154e2e0c5518be5024a094c155814704c62b4c0cb85dc84c712d41ae85c306d612d44b28a2515b220c42d78acd04c61a340268af90bb2113c09880f901ee2ff428642ab84a628f421182a305560f0a0a3cad7030209fc4334125959e00a45468a3d15a6065c56b8253106220545f28b85028e03cc5518aa712ce1e6c3e687650ed20e542da87e1105a251440c8a19185626845c581250c3916d615180c486bb12d41ae4197832e2b3a243cacd0abe06763e187e8833739647398e850dd2308a0cbcad706d628f40148ad30e06254456b89670c822c240ce8ad712ce28f45518aa708462e0c0cd809117ea2b6410585ff00f22f8c5288185032e121a29aca530ce1121e05780b102f506765518aa712ce20544188a8d0a6a27fc2da819d0e9e1a243dd84868b6b20b408e87d7069e19e229ac83118562ecc34485b517661a244188c2b143228945468815139e2a9c5518aa915ba2fd43f0882d128a154c40c85350a3612dc28687a10262192a29ac2210f9a167c3cb87bb1531121e4e389e3078106764468893070e08843e6859f0f7617ec53883c08337037440a8831159a22c458f855f0a6a223444883b91096211c1bc8b090f02232c31a83c10ae6066c0ce8a7d090d190651e802917ca20543e445af961216bc026882d0b6b224c4468849108a1e022d7c20b17c5143661c8ad888472f9440a883112962d8c21185b5133221fc44984b50b862e241c385af0b3e143448685d714fa19024ccc42317b9254656b87030546259c0c0468392b61a0c573440d8ff2140407ec8a511462062060c0fb01fa256c0608b15081a022a497c5b70f860f8a475c7c318b9232e56687bd15890a6e4f18244852f0a5c14d833290e32aa456e486784f2313a381cad300521c0c2ee85df096a0d743f74703947a00a4569870290b70f043f0470397ca205449d87030a7a27b45674859974a3bba42ac5b913e5090626f87190b3a2d12115c2410455214e41687e1009a0de4074403384ee00ca12bc257159d1fbe3478bb28fc7076c0ee89808f932a345c287ad8b6e1f4a381ca8d0e051d6e0ac815704311bde13686f680670564019440f881e103410e4747984e3bb2387c9df1ddd1c0e2cb8b84867735e460340a7951a1f0c05342cd859a0cea34dcacd0da22a343e186910fd21d942af867d8b6e12d233ccb0715ad096612c8ad689b73bb477789e51dde116455789df09b5161e5b983970b9d0b6e2c382da8ce312ac5b9465390c62e4c42d45918d1e1d9a245ce85183d121e538824487ab1b1c3f1435d96062f5c10d42b194a62dca152c38711d50a2e48a85fc8393128433041a181fe03320b7c95915b1035e546881312d62662053c6910ec900a65698c5b15a62aa4675899f01261a6c5cc8d371a8a1a740b78c7701b62a045ca8d410b021a8c56b836b014e02440e48ecd15b200a456980d709922b3c565828b08aa11a42338e150afe290c1008b7f0906256c7278a5100f23534518858f1b0e0bf419686ab0886068461986630ce20b6c51a8e210992120c72784690afe38dc5c88e5d1cca39c435a8acf01220dac2c78e151e423bf474685751af21a6470086791c120ac470e867b18d21b045cd889905490a2e56b80a703922b640148ad301ae13245678a43093e120c2598acd0da20dac04884c9147a0f74559865d060201ec3e1887705150a96377835d034710dc50d8ed10b4506860d181a101990a2e32987eb04421fe449582a5090d05be0b7802909922b5c1ee8ab282f305e457d8176807300e43d6416f959e00a45698ad710620f54245846902dd09a61348b9482df1f140b78a3d07ba2f9414587c50b5a30ac0c4859113862d8a145c9b713660a2c5b145918f8a) (q (ReplayFast.packedGroup 6 0x2b9c54d81ff0412087c12f80f481632b5c1b58ac307ae1cbc04880c506c62b64565820114c6068c29c8b0508ae11b413f868316fe294c0468c01016202bc0c981748a732b5c04880c507ae20c45678539172e2a3448088f90fc229040798525009a0e543b4859f0bae084c0d045398afe2b5c56183d70e5e0d2c727809109c60afc5318f2103462b3c77e8d3705ad047654687cd0e9e0e5441687e1023a154c1bc82210aea17fc3fc893d10c50fce4ad8ae7041203d212fc779039b01ec0e141898312189c2ab41898f8a16b45538aa3170606244a3862d0c6210141ca8b63171a14e412f8c2b14322df20c4cb8315462a9c3e285ad16da052431483b911060fcc0e681891855097e25a89b1136a097a16bce151c023534675899f0126002c2c7869f159622fc63b80db0b0630ec6a38d5b1ae21a947468d7906a5069670481a504ce1ab416b4b7d9032070a2abc7c50b5a2db42ab861f0b860ee40e685e296db10142ab43d787ca2b0c38f8acf15a62b641c687a90b4204041eb4b6797ce2b3a5b0c5430c0d2b0e56e8aa915a529266a0831e91e729ec2c48e848cd722cc45b8a8d102a2e1200dc01b0cd522ee5cb8b0c8cd7006400e88ba860738dc35642d786460b5c1818b60886b38044c68897120a065c73884370d6a1bbc768869914f6286c2d143e5857e04921f1cacf0cd6163c59743599c0215fc7048e370d5a0fda18fce151a9a380462b430f8ffe21720d1cacd0346292456987c30da20f9456e8a4315863b3456c835903462b4c15f8acd0f8610d456b8acd14920dac1878acd0f860f8c732857f1c2a3804675899f0126002c67e8d07159a1b443508c7701b60d5c4388d470d3a35346ad88810d4a1aac77e87c307ca3c847468acb1af230f43938e211c6e1ab418f443591e62b3a187c7c3159e0a8c1878434863f2b3c69b8511063d2b0e56982bf159a29244188c2887cb25a41f24a8583062d7218fce01185a0c7a513cacd0d22208c0f1c76503c61daa1f1c90107c525fe13c8a64863f15fc71b8e151c3a30d44828e710d6a1bbc1938e011dba29ec1fb8a4f1dda3bbc21b89e70826065c608831f112f38542bf8bd887cb2a14566869107ca25fc41181e3829e078a0d1cb671486068a2e2cacf14ee16843d48a5904b6225c2e241a383462b3456987c311e62b3a47dcad706da2e842ba48f5869e108a479c4e3061d0cfe13a833e8d0b2004381446b90a230fa0d1cacd15a6068c1518acf0f861cf4187c2530e05068e4188ad3159a1b443e1846b06b22b3c0d188b3116e0c3a0d1c57f1c2a38046bc8ceb133e33f46838ad3159a0afc3688acf15e60d5c6a680931a6e3514005858f0d3e0f9c2358b67144e3bf45be8f211596132424f84b31d1a2fd476683d31c9e068c3d485a116762ea2187cac3061e23ec5b688f517220ee43ba8b92861f2b3434287cd11e623dc18787650abe1a2c1c04ba18f521f9a513c96f144d0d8e56b834506c617fa5cdcb3b18312df61ac8a6316cf2b745548ad295cb24ec29e83e895832bfc5f98496944f0e345f8431f894219ea0d1ce650d56110c2c78d4d1ab635c461e87271c4238dc44c8e710d661a644388d411462301c70483dd1c3a197461a892b1cb21bbc7368a7b063e068a3c0c92b16751a6e2698e808a233504518435995ca2b3456987c30da21a6c2358ac3159e2b4c34d859715962b0456e871f12762b3436887c314860f4c23587a906b21684381868d144e177c5d087810f221fcc2884ae5857e0492560caa915a5295e4188bac944f150c5d843d395b20e34255848307a6022a476cad9071a2df23d9c27911d91a163428b9a8d830dac0488b2283c727340f187b304411a6e15f80288cf7353452b431f9d0226b418f867b0d810d6615f8359144a2b343688a3d0052259434d435986b22b5a288c5b115810d66569883101220d6452180c486b30afc0148a3d0e3e04941518acd0f861b442888acf17ba290c1ac8ad9071a19e45bc834b08a50d6652183590cf107b603780f083d32b3c51385a1127607b43d48b1516ce07a45724c19959e1ea452c889315c9301603d8a5097f316e43e28b630a4a1da25d4cacd0f862ea2514c6c71cb21adc7398a289727157c5604af395e62b4a58acb15159d113e1ca8b92804f0094013844e97cf16843d480448b57150c2d5860297cb12cc5358b7297bb1f0c3424b79896629ac5bc4bd5912620b4090886297871bec3a9805c821b043464644859296121238fc2bf0e3d2ee62af8aaa974b205c40a8ab297470dac4f74b9b8f9a2e42513c59f17a9164e48a85930bf5155e1ca873b0aae0e7a4e9ca2713a6152a5ccc7a50c112e5651a8e20972715644424b158b421ea40c846858d0a1dcc58a4b91872a200c2ac882c8b3b2db43b6415182fa05443b6428b8b3a0a2a5c4cacd0d22208c319871d04412dae64684cd1915237e2ce891511bd2da65478a4d102e1d9403d830693df133c4f744e584361cb433684e496c324140cb8c048c971f743254b5d8b421ea424c49f38cc20f3a046c08d13e51fde3fb86228eaf1f743ab4b5185920c1218cc69103c50bce18c82f2968f1a444ef4b21935e12624c8cbb913212c7e56987c3030d1c7e5218029143a2b4c56b8831147a30ac4b089630e3e2c7c1a5872e963f2b3c2864b158eda2db43db4b0b9c122c1e5188c068e3f) (ReplayFast.packedGroup 6 0xd6512844902de30aa014c035148600a2058c105081e0432041c9cf16f6272a01acad315522b72014c83100520afc01a8a25147a2b4c0d18c2b010611a4092896d070202c45658035147a0afc5128ad31856068c041846912b22b640148125116e25ac1448aa3154e25b41c08447172e25a42368b05017e2b5c4b78acf028a2a343e285b90b5a178c42a855103861d3c11089a1136a10320a2c36d01220d8c5bf86828163030c5674083857e00d456980290162020c56c8144823b2b5c08e828d05262c620a2ca3d144a30ac45b850311662e5c0ba411d851a0a4c2004083959600d42248029016222dc51e82bf144a2b4c6158acf028a28f40d18ad3006a02fc01480b11596111c2248acf057e289408e8467116a30ac4b784a301050516061893b0f5216840c18ad10932230c432408395ae23f447c808307720134048836b06c61a0a08ecacf15462a9c56b866b151a030c048811d0f761e5c48088f90e5e03cc3f088931122223c2bc8a9881f71b4457940cb8e4e2a92058c2bf07ca2b0c2648a3d15a600d4512802915961c7c0d18467185625bc05f8acf01962b6456b836b088e2894615896f0e5e02441a28255036a07fc07d8209043e1de405840cb95520f4c24f84b303d102c6546881513722fe46028766805320c40d180b115860afc0148035144a02fc77e8a3d15a62b2c5318c2b12b22b64224844712de11a44ac8ad916fe3c842368e65159622fc5678d37021a38046a68ceb133e024c005858f0d3e35146ad8d710d4a3a3456582a30dd60a14065873d18c231dc1298d790e0625dc19582f7187a1f0c438872719fe2afc35482db0349032e3e285ad050a030c52b84b502921012058c831006a28f456982bf144a30ac4ac8a3d15a60afc01a8a25005230ac5618a6312de0624264849f019612cc56780bf1596068c0588acb006a2b642248a3d15a62b0c15f802914c62894615896f0312132424f84b3159e05140ea87730eea295a058c2d715ae0dac56c80b112de132456784670122256c1b18255153607fc104821f0ef2097a16bc0c31509097e1ee89b913661f5418041d5959e191c3d44189857e00a451e8035144a2b4c6158ac314c63c8456581a3117e3b744ac8ad90892075451e8c2b12b234dc5678ad70afe28f45318f211dfa19e40c4834b1c9e0b5a0eace150afe3804675899f0126002c630831b0b0630ec6a3869d1a9a356c44086a50d5624ec615896d03aa200474689591dfa2b3c69b858f01861f042e68d41096a28c40a482fd03121c9c63b8e211c6e097c3e181c3080a2e7a14ece2104b90a5e08986730ead05d656787a90b4229dc32387710b7e2c5456f84f90a6e08845538aa30ffa20242e288890a0225144f58a9882972bd427e412b92b2264207ac943084500d656982bf17ea20c401a40c786ce052a01acad30346031c5678b0515862b6456b8367006a0e641cb80f502961c0a01aca3d15a600d40d180c708d22b3c2d087a912762b5c0808b6701ea17344f6812b0fba279c38187590eba202c4e3414b84261f14600846a81eb0a8c3d840c7959e2b0c51e8ad3006a1ea42d08175034603d474682bf07ae298c063814b15a62b0c15f83d7006a298c0638d4d1dfa3c8474680f50afe385456581a3117e33ac630831b0b0630ec4cf80931a8e356c440800b0d3a3804352858f0f5216840ba8d371a823b3456c83fb1af2303a0a5c14b031231da0a5c57f1c2a380456588bf19d6318418d8583187635344cf80931a8e356c4408d371a8228c417e87271c4238dc3d4858f00161a7435286ab127628f45318f211dfa0a5c2bf8e151a9a33ac4cf80931a8e356c440800b0d3a38043528d371a82030c2d087a90b1e24ec7668efd029612d46158a2114322a9c6bc831f06a63bb47778e4f13ce231c62a8646852f17344f6812b04be1b4458f425f9cca1ab47008ecd18c20c6c6758cff1866198c5ab8e0904ba10d422c85bd0ca2322a063c0c3147a031a12ece6506b105d656c8edd15760e3408040f5959e28f45698ac3057e0f5c5318f211c2a15fc01a893b01ea2b2c0d188bf19d600d4630831b0b0630ec6a6899f0126351c6ad888100161a7469b8d4114620bf419686ab0b422b4c3d4858f15ae00cc7468ecd15b20f5c15f8efd15861b4436c86db18660e043318e6516ae31242718a350b9a27b46bc809b1c4204ac33d8a531c6e382c0808b670d5a387455d877508b20aa207acacb034622fc6758c610636160c61d8d4d133e024c6a38d5b1102002c34e8d371a8228c417e832d0d5616843d48ad700663a347668ad91dfa312427185cd13da35e458f809b0256301c6198a53146a19ec0808b671c42382c55d87730eea38dc70e84590d5a0aa473288f91005031e5cb866b0b4224ec56c8a3d071a23b45bc8b9a8187177c57e40c18bb61c0a01aca3d15a60afc01a8ad71062024433c84e306aa1e7c12e8a1d111a30ac4b78acf0fba2d9a058c38d16fd020e47e88ff17f100d60d1803515862b3c5658ad315b20e3423383d715ae02441b1820108aa09541048a6309462a6c0ff8083043e1de45b3403595860f5c56b809106c60afc4188ad91596080451e8ad314c6068c56780c506d602c43e28189160a115c236829704fe0a740608b4f14a601d41f984bf06160c8418e80c709fa0f14097821d070a00d2060c0c30182))) (q (q (ReplayFast.packedGroup 6 0xe0a4e4c9c9173a271a549c54715252bee56987c50b5d2be66ad8d70888f288c2234af59c2a15fc6204af3959e1ea42ca8673093126ce39b89b28c1f16843074029847e00a2578c4fb15752bbe51f8af095d71c64041443388662b72561c1310e092afe1c18adc95771ea43984aab84362a963fa87568b1b16345654a9f95522b72543c7a9128d2a1611087dd0b621dba533c68913b225644e4422f959a012c566813d08d20a82115c22f045529965468a6386e22e122eac46d0011152e2a58b750ba91bce33a86f28b6b1b642da43b592760ed2016c02d04391cc62cd8b44838f04143988c09038d247621c891c8af708f42bd497f846e25fa52ec439057e10c22c6c5470b1927ce1b3833c87af2b3c3d383d693d7086c4ba86ce825f2b642558bfd13d60ef4097821c93d72b6411d8c4a93a72e1c42f49cb89de2b5a4dcca53043208d45324433899210ca0a7c76b029e1d9229fcaa915a50c3e29f830e877f2b2c2a383be8a8b2b2c2a285d08b3b1f741c38afb044102164b5859c8077021401d49b5951a20544e341ad959a06b458281ae93671cc45d581c691ab28f427c8a148a232b3c69b85108e671a2c3e187dd0b2d1af651e87328ba32b2c35e88d50ba10c9656b836b064926c654786910ec926a6140860093071f341ca483f930620fa124c4c904910a961c082a4807f00fc06649a18966297424f49798442001427e4863970e218a4b8c25315ae0dac226495f88a21184573495b890212ea4a3cacf0b362652480cad704fa1cf247fc863026217bc32148ed8d1e2adc3a2876a9057224c41546b79cb219ee73986b50d321b1c33d86b691bf10dc467c3151d011d063618740918f1d5c2cd839491872b7457c849c91732abc2a848a38f86123244bc3591595008e026802310fd220e2ca8b449103165410d47578eae2192430c25306d62c8a42cc1991399215656e84ef0ded0b5e25f82d6909b2b2c09781b302f11ce60ad891c8dc31b844bb8aca8e3f151c3d7860e85ab0b546888093133e33ac6748b2d1a251a8e5668acb03761ce2063c0c715ad1a063408ad68a9b1d14351437386e62b2a0b2c16515a90f3e2a683ce8aaf044c2ab414382862b2a342c68515a5113e089844e852f046c14b464b8c962b3a29bcc2515ad0bb6070853681cf039c17640dd81ba1c7a424c39112de28fc22546cf8d9e2ee241ccaeb15a50a161378284806b10fc01a47ad916e1eb2404c9d315b10a2e1458ad48b27164c56a47fd94ce2b723d9ca8115ad16764598bd688eb28f423a45978b3a1daa283c2130a0d05be45c816e87430e843d94371916e165a010c94306e1007656b84ef04ea2a0200cc01d0032071a00fc021003e071a31dc63b17311c163828aca8a4f2a3c29347f7847e0fa2334c3910f19063e5658a230a8e063a176cacb05da288c33447d586920d0454d47d1909a0e5442481528b4b169456746698cd225e2213ca45084d1da61ca883117ee1f423abcb5f10c116962cd85a48e3f20e41448aaa8abf157c52283b883c307840f788648183030456942fd95ae0db417e402d835a00b415042f785ee069e59481a68e3725bc1c88a3d12c918263d486070c12150c2cd87188e1f1a5c15046fd950e086237cca8115ad1b4e0ba8ad28d0720640e1467b9dea3b9450d8a7b0cdf0c5474243d787ae2b3a335c4cf060118de2598a6916e518c63698ad2879f0f3c6034455902e1c221a8c26506a2126209ccacd09fa087409c89bc860b2b6421d81ed95de2b6207bc0f703d90a9e27e89bc83c307840f889c881fb115445182a680b72b3c32380fd14b1014602d8051060918ae6a08d5d1101189e00f801900de0ebc1824615948e2d1a0e0c71b03822b32308c8350899180612983c280a709440294569982a2b621e7c31b0aca341c61d8d430ad20f3c56745c597d62b2a127c24f0c6d0ae656586bb057116f649d88de853b385451a829c8b730dac37d832f00eb01d452845a791262a222abc1150a862dba2a9c0f717d1154642c8eec82f305e456543f79cca0fda2a0c93b099514e61bc807b0c2a024407f8a50863b380444b41d78d2a2c940ba82f2838f344468981d71596172456681c70639141e03d862b01d114063d48ace87eb20c451e83f489cb2a6c0bb4471919e06aa1f2c3e515ad0fd640a894b10fd0fc61fa83f1007e082408380ec88cf2b5c13e881c86430c8456c445590322294153430f94560c3a223c54709fd10d64a1842286bb0e041ae440f9dca106a206c83108e10bde10982f6834b069456b440180de03aa1f9c21100110f963a9840087af16642a043d38e621cdc11043c58b3e1d5a1acc35915ad0e164ae87f686e7141c567435984fa05d4471873d04a61e0c567432194ee0c821aac66f0c950d4e34785a6868b16842a0432195b228ac54f431d8382087217ec5cf0c210596229838712bd058e0b2816280ff01fc04289bc85ef1a5c37e82a085eb209c61d425f8096082c12f42db834a2b5a16bc4c515cd0a4e2628372851b29dc2724285887e0bd212fc37517c507a63878eec83ab012c26782c500f21be42e741a586da2d620b1c1630431068e025836d112a0aba0c4cd371a8227cc567417594862aa456e416f92e220ba0a2c091041601e41b589a8824b2d74567410d9ada0bf2085ca5315b102fe49d860081633234645810b0161) (ReplayFast.packedGroup 6 0x7b238ac9430bfd1bc656b836b06711aa66248ad68d4f11841bb80088d431184004466b8dd226b2162c04b058919764b78969157d02fe05f8acc8c5b29dc5e44629831a067c3b644ff89fe04c451283c68c2f39944be460b9ca22b5437488ce8bef2b3c4d789ba83a3257437881d1105d04fe2a1813f0c0517ce2a381528b5b1f142d645ed96061f6a2f5c697027a2eca2dec893137d0b7e16f8acf0f522b4a207c3810b790b7e2078acf14ee191c16f85248b8f2a9c55183a4881f2b3c2d042df942209d450287ff0ead085e1b483370d8e103a10acadd09de127a106cacf0c8a12643d583a480271ea42d08b6e801f005c007801315ba13dc57e406580b2019416f420592b2145a030c217042a083410287150f46001a02ec2810df61d4c030805c8b4f24ec2d345c1872a0e7c52385590e7516767658ed102ea168a2b8c27509de10c228ec01500263082288c9290c15140641c8ace896339e44938e7a89432b3c3da851c892322d416e446f92762a4a0d3c1a705410a46148842288db0ea42168c3e876f0dac1e14393860e197403d8a8f0ec905ce5668cfd0b922d5a040cad9010205cc4f0861686af28743fa84b0852f0f043ab4293959e29cc48b425592861f62125c49d16a60eda111c15b140507ae69b8570836711b414941898c5218b41c940d58d4e1aa45aa8e20803734dc315400d81aa31dc06d846f031230cc006801b19d62b2c0f58ceb01aa31dc06d846f15a6062456588bf094230cc5238a43044631844bb8c8d1916194432b8acf0f861b443d487e7036614446bc8c0683d733f41ab84a115c634446898887159e2b4c36887c30fd201345218ad7012207ac0f3825483d71b443e187e9009a28fc52187a915ae07ac4b5896d0d0907ae048869103c60dac07b85270b4a15520d9c7a915ae07ac38185e70bd217ac1b581b284472b5c04880d518ee036c237818918662b4c00d822306d62b5a111c57516122b5456b80910f861a4433c80bd017602cc4db8a5100f6070c3b28527162a049456781310eea1c145128a5683b320c440a808514c9074e1b8835c81ab2b4c3e285db159e1ea42d740bf948e1a82047c37500f2092c335402586360d5a006cacf001a036c63b802515a6176c57d408981fa096a012c7a915a5007e3d485a114ee0a5a006ca3d003633ac565846f031230cc05f8cfd06ae12842808c7715c602240068223011e2134012883515a6221c5678a430f86344468985c10e4a07640e98829003e124456b83e513022aa4368870315462a9c2ee85ed0bee17d42f9881b15b2080406a8ad716120d8c251836f15cd035656a80d50e421f742ce85c70bae01ec3fd484d9486023c062408988de0cec5698189186633ac05f8cfd06ae1284567850118ee2b8c565801b01111fee264886a84ab19e40efc0b3019902266888d130b821c940ec81d3110e1fec00080891552077c56b80910f522b64100817515462a9c1b1825506de130c584849f15aa12cc2d086cc8ff7130456b809101891b3652c85cb9532248c59d41df8f861b443d481df030d1406237818918662b4c56786d1107112460078017067502fe23780bf1af2144460344658a4e245a1f2c28105060cea1d5c5270b49077e2ef85dd138102fe2378189159622fc2508c3315a628f46758acf03d61b443d4883918ee2b5c0ef846f15a606246198ad703d6082c04880bf0da22b3c41c80ef0166290c2ff41df98c21b846468c8b0ca2195c3e18703098217a42f585e70fce0dac0d9cacf0e06082c07485cb009a012c38580010c0215d4342883510ae077a07dc7c30d9a1a1205fc36b15ad00c648b8027872a2fdc46c401b81f600340398acb004e2b3413481891866036c18d8c6112662b5c4288c7715a612441f2801b0bb60fd431785010b5d006e00680731596036c18d8c6112662b5c428857f1c2a1bec77e8e8d1c0220d4047803118ee176c675899f0126002c6a3869d02b212445a3896f1cca0dac19c872f1c9e02f405f838d02f6006c76e81b3177a28f45fa8c2b1d9a28940b983ab1a6e3bb43158b4f0d4a119205fc491011e2b5c1b5833915aa2b6450e87ff017e2bea232c7270d5638842218c0a87cb004400683e4880f2b643fd89d70a95051629281c2804f009c2038ad30bb62c62013cacf16b22b6463b80db08de2b4c0c480fb091e12440a286910da21f0c2328c7701b633ac5658d111a2622fc67e835715c6023c56b884d0eea2b5c04780c50e5e0dac05980f1004e0732426c55506d603da0a2c4a118ee33ac34883910da228fc1c6896f159620c450a8aa3154e289450c89cd15ae2b2c63b80db19d60d5c67e8159071a11bc4b7884d1a6e2ae46a08145146235e460349cd98c225dc6468c8b099a194432b8a7f139a0c644f1822093a7169c449854313a52d6656980fb092201cc5ac842d002230fa5aec7f50a952d6641886d1108503ee5698b59074e03ea5acc0fb072e2fd456c48f591ea2b5a304c4df0c1103ee19d8acf15a611bc07d826894db2b5c37d833286772d6419d45cb98ee172c06d8a6c8613027c052830896b31c2c2884b579a0e30ea1f2cad713020d3c1f24b4f9af230f22a5c54b15b106260c48d79180d2d1e79084951e3d0e0e2778382965b1f1c40c4b198b5e2b3c3d44317862e2b62360c6c115ad2c1656e84ef15fd2bf656e84ef0e16)) (q (ReplayFast.packedGroup 6 0x764631817f01c616ec2c8429194ea16843d4821301522d1456b87c703420dac0668825018a20c442c86590a4e2864519896f085a30aa133caa915b9077e35c82a90ade099c7008c8b10f61124136865b03be0a445b348598b421ea45a287c70f76084c06685070d4e196407986a304421876452861c82ff318c321817f10b20aaa4cec069034d215e554821315ae16843d480a90f8e1eec56c81a1037e12643238b150d460aac4b68aa300b618743068a3d18c5187650c8a3313ba1872366c4c9071a127a306c5a112a61b322c9c8451855100612984e2879f22244ce43af9276164a091c00302460ebc30641a18a8e24ec3c1859301220682054c0a90cf1015e02b8400871739442bf8e151c022c4c550800b0e861a741f386ab08863b7456a83150a8e1ea467480f91d9a0e2c7768eef0826279c4f489b303520f3c1f18e09063a215a4bcceed1dde07a417789e50fbd249e56b84ef0189248612988010e2a1e1a3b7c06905411836490860c8ec72a0456b46b795aa394435b471f9ca22c4c33dcaa107172b5418a86b10956394433d86991cb20f5461a8a1b1c3a29ec7048e85067639c411b8e6505e21dba177c55108b2166c327871e81f303e456542eb8ec61d8455e40598ec61d841c58abc80772b5411e84ab124e01643a582eb05de00ec07540f98cea03e2090c1230242164a353c651157501be56e8943042601344a984eb15b212cc3e28947122e02a4037854b12f1077e3ee875d0eb22cb44ee89c8805f152401740a98152077a2a5c12316c107b61cc81ec89d72b74264839b093d0d9626f854a820726bc321406f895206d40dc806f094a0b5c27586a680df01bc081836501d5249e56a823d09560b9a322c7c701f90f862ca825a87bb0f741f081a68a2f2aa4790410b94ee042c5f240a58f8e1eec5f0409f813e0294183449b959e29dc12d849b0a2e1912068c0d10679163667e8acd123a15b42c6491187220e6c6098ad8913313bc5e94655955e116432a8550856b2a8415a8898897b130c25e8ae68edf0b9c4fa82e104ca250c3d4860480ab38042b7898d11321ada021c1b700860152310c7fb1a7218aa03acad706ce0b6c2e7807510a1183e5548add09922b6a2c9c7a90c1d15162558b728407282c4ff885e833f013449340d795522a8c5538175157227fc06b861515b22ae44b7896d137e2b5451f8691136a2a343e18ad715ba1b444e68b7309662b3c4eb82250b3222dc2db87ad0b2617ec3b7825304062444487819f0e7a15143108b8893af185456c8ab912de2b3c06b896d137e2b5425a8147018527364b6892f13d526fe56e84ab16e624bc4f549bb950e2b3a246c2530919263e10d8289156d240656b84ef120126264c4898f10c926e6301814d14712506328859b0c0511e61b5847885c70b8c4a189408c6b1bec31a42b985722b2a389c6bb0e250ae63d382b8895f17cc25749b795522b4a335c66b0c1526c631188ab020a25423c2ca47165518c632384990f0a2d120b3c1670c622b324d4c43f0ae1014e26480528d5b0c0c4c286ac82e70c6c0b98cea923b33f448e499d954222644c2cb551c3923ce34c82a907aa39944798a1a90eb2f6442bce0110ae2a844c6819a8b1b30744aa858281f32b2c515858c807f03e401f486d90ea21b4432487192de0e343f7431b863630ec4388aad0049069e0d38acc8f732b3c57b858e8a2f1ee4561449795fe125c56c896f0a2d1f264b382730f9125de2598a69093925d661d882701b524ce45588270c4524a65678d370b1e29220decacd037a26f2493c04b09a1247e26482510145246e24f8acf096619d44fb43c3848a247c48d822082c72b5c277816301360f0a1dfc7b5077d248e09e83e1185e0862160c04b05811d963e187648e5725d43954057930a1d2c02b821c821b355c08640db81b630ec4388aad1589247640d8d0710e205cc6758ac48a1b2b543ff8a7711761432482c81b11b331dc3ed482f8cc61b8434e87fb105d226671c8898919f38e448246ad9c721ab244bce371209035651a80d4911328d471147278e4e035242bc7271c450b5616a8d448e870b546a3400b85aa002a049c0931a891b860498d468cc7024c00546618dc21982311c6e10cc5160e3708d4286370c6c2c145658636159206dc0db0b051536515885687272c441c9446d8e861532214c42908d903ee07d8ad28717133c5d2404987162472011c049004509ae13589b8868b0d14567437792d6188a004c377001118b63168ad4876f0edc56b422384462b321c1c38315b9221e26789b0906726a456b444f8222113a176c0df05d9092e1258adc810b20dc04240dd81c20372073c0e301cd0e1645983848d9f20cc3674867869e1cba42bc6750e321ffc53b899c909b08fc52e433f89de0cfa41dc36b189920be61e82ac8a2b291428a481b81b6159239cc39b0e711fee6a6858f15f11fa656987db8f8a0302028c06f00a203aa3d5cacb0be6063c54982208c4b189456547a381162b84433475387822ba451b88888c4720ec311467182422e9a17bcacd04261a5c17b46218252214212ccad704da0962030c7bd00c117563c6889686f708441bd85d48c3f28ec07e44ed8c42187c43f405d95ae19c43a8805c8013084426284ed00111cee56b84e7069217fa2c2c10502d616140d4472595b209fc428872194a6) (ReplayFast.packedGroup 6 0x2c5415242ef896606e656a893b047e22ec49241a188ba2b740d081b9036a0e6c39c8423087a0d0425e84a5093d0b462cd8abb02da096a0e2c4371dca3b4477a8ee3038a075a15ac2a305b50a461b6885101360a4200bc017002a260437c42b1847e08f43ab42a1926e223c42f4291808203a2146cad90ffe0a3212cc27d0ba9087656e84ab0561080e69b862a83bf0db412c412191ea04820e3cad70f6204820ddc8350fc6125a0d0c4c306de0fca0bfc52d091505765ca82b4824738241e74121886a1812075cbe50c8d035660e81c70b0502967148e2b113a228444d889f014a2962063c8b306ed01f64dd8aea80df24d454c403b82ea00ea02bc74b06d614c403e8057043900ee317803a80b321041b2403b97060134109870101aa2b5406380cd155203ac765857f1e422b7445f8a1d0076380467f800b18ee206c68389750e861a7456b836b1612318460083151ca23a343d48bf512b2136451e8407154e2a8c3cd8d7907ce01bc76e80590ff630f439384430246035456a80c7155201341098701019a03ac3cd87a915ae0dac5fa87bb15462a9c0ad8a1d00762c242a386f303760eb4090842514de268c20641218f5201341d68417084a268c2a5878f0be604842fb412399d62b1460e8b071c120f3c35886990d8e048c43d827d0106268c30441239ca238043a187fb187a38545898aa11a9a3b7426c8ad5158a30745838e091c3a30d472c8e730cde29ec50d8ee51dea075c2978ef11dc63b4421b86170c162a3418e8bb705dd04862a4815280b328f456b805880df056c3808213009a11dc56b870104260134168806f0df6108a075cbf5147a056c0ef40cd959619d413840c795b2035456a8aa912a62b742558f211d9a00ec700870119fe002c63b881b1a0e25d43a1869d15ae0dac5848c61009a084c60083151ca23a342bf817f117e080c6a687fb0d4a031c0ae815b02b21d6c6bc8efd1096038c61e8e150e4e2c4c2218aa1024633ac0068e090335031e3808cff001631dc40d8d0712ea1d0c34e803b1c0201341098ad701aa2b5456c8aa915ba12ac1b58c0102fe080c3fd86a51a9a22fc4a98a3d0afe3b747908ecd1612318418a8e511d1a0a443cc86c51af233ac61e8ac50e4e30742218b071c120f3c0908efd019a066c4b7840314f2038c0638b7f00d206840754291809a084c56b80d515aa2b645548add09561c0463b836b180233fc40d8d0712ea00ec0bf82031a9a22fc4a98a3d0afe3b747908ecd1c02002c3a1869d1612318418a8e511d1a1e6c6bc83e703be3bf40918ceb158a30742c08c3d0e4e110c5838e09079e03344b7840314f22dfc07582910335068615182a08243254c56e8ad706d63004507812083373b747288e151c3a30d435b819b1dda3bbc18e89e913ce0bba075c4c515ae0dac5848e8d0e02084c3d4804d084603144d187d50a9606bc03485cf145a1c2417d82f9053a03ac3538458819b22fc63b870119fe206c6838975158a3074026821315ae2b5456e84ab04062c1c72887430b0230f47008e09079e002c34e83e70e4e110c6a6857f12a63b74790836b1612318460083151d1a06841cb83990b9e296c066857d065a1a9c54686bf053906867288e010e0233fc005881b1a0e25d43a1869d07ce22fc5628c1d0b0230f4393844315aa254c56e84ab1e422b5c1b58b0918c20c547468213009a2dfc16e849f151e13140d0832d10f60a8c17b8a4c865b3b747288e151c3a30d435b819b1dda0c74469851b05df06a41f141a183422b5a101cadd06d62094094858682473bf47008cff00161d0c34e8d7907ce1e6c5518aa715aa254c51e857f10623b7456e84ab1e422b5c1b58b091ca23a3410987a9009a151c511871b12ca0b7424f8b73151e1fec3dd8b4f0e4e110c10182ef013a0cbc19685470f523bb4777812312f10cb638f82911c290bbe28385ff01e6250c25742038a8e2a8c553857f1c022b5c56a836b16123a343d480c5134602742a5820305de21bc70a871e85230a8c4ce88508247105409141df92a62b7456b836b18022834090c45b083a0e440908a8f098a12fc0d0c423018a1f540d7869700d2271422a85ce82ff20c456a895315ba12ac7908cff0e862b5c1b58b0918c23a3410987a91596063c2a386c514461c6c16e849f16e635343fd8b4f0f3612bc6bc8943134617fc04e817f132e01c4428838a82ff2b2c3628cff02423bf41c582a30ede2142090c42511b5038e1cb897e80772b5c06a8ad50ec609d45fa8ad7009a084c1b58c0101aa2b543b1898104ee1c0456a8ad9047a0dac60083470dda2b7442584ab14a601c4034806307922b6c01d81ae81ab18bc38082130f52013449d879b024203544ac8a770ffe1f1c05480c3059e159c23d80e304262b5c0d0801f0f761a8c2d087a914ee02a455487c712b2096c0df875d0c3a2a8c30686bc81c72c04551824081ab099c3808cff18ee206c68389750e8601341098ad70f3606846758ac5159622fc60e858100161a746bc8c3d065a2b64554893b024202a406182cf0ace117c23d885709661b3476e87c70b421ea45a28a7509b629c4790856b09ba31843dd858f1d9a0dac6008e8d1a6e07243dc80d505220274529810b0a4e35344558b2f1c16222435680e3141a12d477e87ad07ee39940ef40e38b421ea45a280c3042606842d087a9147a))))) (q (q (q (ReplayFast.packedGroup 6 0xaac3f988110cfe2c342d3847d0442183416781f315162bba0accad90ffe29dc50e883102c21aa43cf8a58824f1aa4067c03b0f5216ba035cad5008613242018ad700d62b6406782530d522d041b58417143a1c54203845f13760882067c03b0f5216ba035cad500860e34255860e80ab0824148404382ea316c06785db0bbe094c02a803b009a010c03540d395ba2a0c284406b95b22b5c49d883109c6059c4e9806a817317742ef8ad90e5a29dc3ff8ad70bb6094c49d8aa3143a2c041468837120210040b38c29032a26944d3876a808705640678ad70bba177c02a893b00761ea425a81931596010c0ad843b072228f441881d908020dac50283cf033220042e1868f14ae0eac0f1404382b2033c2ed8c77103601540c98ceb01b61b843fd85dd0bbe12d45518e8d15ae145c129893b0b4200ec3d4804d1dfa28f44188bf503b230ac7668a251af210041b580c5105e30f470085ff0e4e05c406785db18ee01540ac819319d6036c40d88310bba177c25a8a3d1af220bc0ec84011c021b843fd8c3d0e4e2b5c1b582530bfe30ac5128bf51d9a3bf45658e8d0a2e24ec76e803b009a1fcc093819b147a056406785dd0bbe12d4408808300aa176c0ec8401127620c43f9812718ee064c67580db103635e44178e010dc21fec61e872715ae0dac12985ff018a30ac5128e6517ea3b342bf8efd0b1e353474685171dba1ea443782990546194c00485490bea17a46308c8d0b062c1c70488890d5a33ac5658d370c462cbc2b782a91dda14b44f38043020e192c05c847f0262034c382419b8356066c054820106c60844104847f1251066e70a85db18ee33ac06d881b105e2b5c1b584010dc217742ef84b50b1e3534746851704a6168476e87a918c2066c08c87750352070c2c1807b029a0c7c07480f10c06084410480b90a9211fc0698ac30c9505c6400898f044e1a3c0988aa7014605c433880bd01761c120b8c36b15963b740f18a8f18b2003414e84590a5a136c3ba81b7038605c403d860301d202ac2a4821104121c14069847e833320c451e893b0f521fcc4088757013e020c0cc8ad0813f2b2c2d087a907d2295c2a482290eea040c0e18b6709fa01ec04f40a390f60a7c4288a4d014506ae08b874f08b23164006829c8337380440d80db0dc23b7422c82211192201c60780830b0607c464685e90ca50656615861f10c9064e2ee85df0a8e288c52a88370d520ed20acc0cf15ae176c129804d02cd033e01d87a90b5d015602a8aa915b901560ba804d08ee094c2ed8ad702ce0dac41885df0076312438a805508be01aa04cc5df15ae01ae03589bb0e31021e3d4854706a6086c25d895b128230140e1405595b22b5423b8aa900aa116c2628a8f07222dfc56b82530bb60dac2ff83410de21c544b88c49009a059c39d88310bba177c01d8a3d096a10bc20f842507ee2a6c04382cb03c611cc1898003025d021e02686970dfe06aa02acad515b212ac766847715ae094c2ed836b0bfe0d043788c611892380438a8971009a059c6a68c771036198c2c7869f0e7620c47468aa90a2e17742ef857f062a394401d8efd147a12d41fb8c2b117e28945118d7919d60f9c06d86e10ff630f43938443010e39447008d4d18ee206c331858f0d3e0f9c67580db0dc21fec61e8727088622fc56a8ad909563b341b58edd009a055c0ac8b2900aa31dc40d80db0dc238046a686630b1e1a7c1f384b5147a3b3456c8c6106d62b5476e8a8f08f612fc2628e511c02353463b881b0cc6163c34f83e701b61b843fd8c3d0e4e110c7668ad906d62b5418a804d0dfe1a3c67f821b158a00044088c1d0432020c5838c011c12048c104819303362b9c14c830080ab2bfc24f800d013238246008d3711120824108819508fe33fc2448054810f021c40d80db0dc238046a686630b1e1a7c1f388bf147a3bf47668ad915aa0d04630836b062a3b7454784c5097e1f5423d874f1036036c3708e011a9a198c2c7869f07ce3bf47668ad90afe3b7402686970dfe06ac0d78cff054608245628e1508fe307460787cd06dd021e57f849f001a0e641cb8e0902461ac434c83c915ae0dac026887b00ea0dec148829f056a0a640418087019e0c2c064870706010f2670a819b1c3a33fc61a8ab91cb2185c73983c889132b14621447b8596053c526831310f61afc494430188161222035ca3d12b216d45bb8083060201aa23bc03b0e0508e624f84b3137608e43bd822113fa26421e4ce8514f6306a0e4c1c90f71059e1b583c881f3059c0ad80f888bf0f3c5c3812688ab1ea42ee85ae8627189c1898b6887ef1ea4565818f1446151c54983cf0fba08840e1859b029a180a1b7ce511192206c3318d4d0b1e1a7c70083e70d56110c77e8edd1a0e30ec37087fb187a2c4c55083f7022a0f3c0d48a230ada0dbc6758b0707c6382443a43f79192380477e845904421adc5498c3519d6387401283f6887b341c4ba441d951a1d3a20bc959143a170c4ec8b5d1001103608c8af087ef307458543f39032165a093c12715110f3e0938bf68793082c412412b825608821c5c815147a273c0c682ca86df160c4138c1c86cb08fc5b3430193221f740e1807b0b522bac5da8817151e0dac180432f8eea16a40e1407d8f52264403e87dd10222204321432d84fa13bc33442fb82020ef40dc42f995be) (q (ReplayFast.packedGroup 6 0x2b64224826d068e12ac071823d03da0bf2009caa915ba011c26780650f4e042c4188a23147a30ac56b8a4312de197456d840303ba12cc56a80cf0a8e2c5449d846f0b42004c033410b95522b745218aa915ba042c56a80650d8a011c2678a3d15ae0d1c0dd842282172aa456e8a4300ca042c56c87a70689042e2d08aa915ba1aa402380650d8a1e9c2678a3d15ae06ec2d782350216219c56b4235808e2aa456e84cf00ca2b5c57f87a703ba168406780668217108c30d8943149501960328ad917e901965658aa915ba011c267812900ca12ac5218adb15ae2bfc1cb870b0fb6029603c836b13310196032857f1c0233ac4cf86631af22aa456e8047099e38547908efd1cca2b547278ad70f52168449d8bf51d9a290c5c18e8d15fe033c00681dd1a6e38240498e1d0d3a30d41f38e590d5639b422180670aae1404134828d059639c435986ef0d3229ec0c38a1b071a0c045f28ed1162a1a6c21b4067948628f441884cf174a0dac44285c70c8e042c04e8c0280cb2aa456e8047099e2b5c5218b8315fe033c3f1806709560d1c56d833d0e360de4418806480cf011c5548add099e2b5c5218aff0fc6029456a85a10f522aa456e80470d52133c57f81dd0fc62b2c2248129174600cc211853714a6042c4a18235008a12641e8892b16750196427839e808f0eb402387a71d1a35342c789050cc61a7c6bc83b10d8a2aa456e8ad7147a38547908efd04ba12ac1e48aa915ba097425580470f4e1b1456b8a3d068e08f4032825d008e2aa456e8ad706a6290c624878280cb15ec1b78a4312a631241b58763163e138441a827304ee026c102853714a6212c0388adb00d2018c03284c506c2019c2208445065211d40de43c99c022fd42bf883114460f9c76686ab09e225945538aa312a625ac2018a791dba0c4c63b836b1612151c035868510020a1c15087c30f761e0c25a855119fe39442ca8d07088618144ba8943051a17fc589809d0cf50eb65fa8ad886df0d1c521872e86a70d1c521872e84bb011c1d887a7147a2b5412e8831144630ac5538aa312d624ec2d085470d0a0f7c15087bb15310c4e2f18afa84bb2aa456e8ad7008e2b5452186a906de1e0a0b5c395164e0882023c25d15962aa456b8ceb117e011c18a8e650afe38546bc8d4d0b1e267c331869f1c020f9c35587db18ee036c37087fb187a2c4c18186af06d61ea45fa8ecd15b228f47908add1dfa34dc6a08b071c12387461a88971ce23a141938e8d14f6286c1808ed1086e065c18e8b2f11562b1467f86d10f861a443678b1f0fce13042ee89530de212d476e8c61062624a4311816b0e8d0c0652185a284bb09745fa8ad884bb011c5548add15962b5c019836b17ea08f42558449068e290c2ff801701361c842e74047808e2fd47668ad915aa2a8c2d087a91c9e33ac56588bf15522b747908efd1af21f6c63b8e8d148601ac5c18a43154e399470a857f1c0235342c7899f0cc61a7c1f386ab0886036c37087fb187a2c4c5508e710d661a6451e8d371a822c1c7048e1d186a39643778e6d14f6286c2d18ed1086e3a044d68e791cf622f418e89310d7e2cbc12e88ab1dba2b141c6860f19fe12cc3e186910e22064439141879dba399472c86ef1cda29ec50d8a4f07aa10dc7768eef1d0227a420a89da814b0d3c1a940479af233ac4cf87db18ee036c37087fb187a20bc5658ad50b421ea472788bf15522b742c78d4d1c2a3c8477e8e651d1a2fd4766804715ae2aa41b78adc808f31845218b830d52061c58f8cff158a307469b80a5160e22ac35582cb165e110c73883010d66396437786991cda29ec50d85a31da210dc740804713590d5638e872282371e9c089811b06a90dbe1a78a430e5d0b2e70a8b95059505563bc815484a3135c128897a831b22144e789c5031a1f421a9cb1d15ad0c7e0488478861716540e3405795aa015c1d643098cae144202bc7d500ad0c067058e1d13550bee18484fc85eb2b5c19c809514d90b3e56a838702b10b2e2bf8aa0832b29dc3d3867507ae1df40ca42b585ea0c6a155cc1d1af22c1a154ce0113f215bc467429d883a141c07942999e422b5430b8437066e293c4a9859c851b1b8400d8b4e8407110c09186b10d3228a20f9ca7b1e422ffa0d5cad7069e1f243404161943e05820cdc45d0736049a0cac72d0a9905c629781d715523c820b3ca3d16ed001e3d087bb0ee2001a0b0c7a70d8a1bca0acc599116e17ea093c15b1351033e56b804d019e094c2ed8166819f00ec38140a388ba10e42b8406b819e17742ef806b0b421ea425a893b02b201ac2d087a9024e028c50e801f132a295a051c8310afe28f40938e0100860e3406785db18ee206c331806b032633ac06d86e10d3a2b2c2ef85dd096a3a34554851704a62b5c2d087a91d9a028c4188a3d024e010c1c680cf0bbe177425a8ad700d6168401d87a9009a074c5468085102a1b642e1868f131e274409883f902c2176c129816682c31f344768bad144a0bea051ce65018a1ff43668953040600345a784b31c9e1a947048727162a1694323812311121ab45d687791ce2055435a89db0d323a1453d8a1b02c2089c34780a31c2a387461a8e591cda3a0421b8ed10b46281477e416190622aa436684b3162a1ea42d28bad1432168432387710932254c0c98aa30bbe177425a85db1002) (ReplayFast.packedGroup 6 0x14bc18e8ef1165e3bb428c80b10c4500662c78d791c0231842b2866319d60c6c370869d07ce004c56588bf1dba2b5c1b58add09de3c8474687a91cca284c506870314122a9c5518a0514222bec58f8c7719fe009460e8581187a1c9c00c8a051412380476e8add09de3c84732827d05060a04216841f1c2a1c342bf8b131a9a2c1c1818e09017a387461a80c914f60da40bd8ad91d96136416f8a1b0d8e05fa00cc9271346027404d87c109ee014c0098add15ae249c04e809b09ee13bc1b589a31c0231842b2866319d60c6c370869d07ce2b2c45f8025183a160461e87270f76163c0ad8edd1e423a343d48e650f1a02ac21d80471c2a3534583857f00ca2c4c7048ad51ca20c0c70e8019062a1abc61a831d019225f43738a7b086e0d6c10b405395b23b2c203805309b22b54728831500ae110c0918e090d5e39c434c8e850d8e29ec50d8ee51dea075c2978ef11dc63b4421b897d13f22cbc0f581a9176e2a3c11c417f92fa07120bdc7bb0b1e3b7479080651a6e2b54728897d11560c5421b8b2f066e0c745e740d195b201dc4904051836a061416b805105f502ae56b836b15ba13bc59b80ab0ea21802055cadd099e2b5c1b584ef04161a8403c8acb02b60e445bf843b17a62cdc10a8ad50ea212cc05584e901a102ae2d08b8f08462c840558a9a81c72b742778391147a251c0b584651769019656e839110621f1c3d485a1154624ec5e28c630b421ea45b38647047e29c414b40579a6e0722023c4590eea011a029cad914ee09042b44047959614b422c81b70b36054c2a48102803300945978d371155004e009805315522b7451f86c50f4e0ec458f87c30d0a290c5a0896b0895004e00c8ad715522b7426780530d8a1e9c00987db058a07540ba87e703b62bfc3af84ad09422b6200cc05300322aa456e8ad7002602441b3804715aa290c3ec87a70fb6064c05985af04262b22023ca43067100665548add00a6006456a8a4302ad00666bc890519fe341c63082b50dc21fec61e882f0fb631dc746805300262aa47908add1dfa399418a817b1c021c9c5538aa31486055c72884430d5e006402980470d8a20c41028a3c808f2b645548add15ae004c07187db00a60ec436287a7008e288c2a38aa71546290c032806b151e12fc26280dd02ae015c4188a3d142a12d42ca82a3038d015e02b875b044a12d446a40578a8e12ac0258ad707621b143d3805704261f9c22a82550fb217b43ea80fd08e101965548add00a6288c25586c50e362b6a00ccce9019a009456c8ecd01aa254c34c8b071dba019409180190e6e39c40bf417b82ea2a520abc1930f05014e02987da8277176c08b840c80a72b5c0bd8ad515962aa456e805300260dd44f78707058a094c105804b03aa04ec0ab87030f8606ba064ce650191061e56b834d09ce0cf20bdcaa915ba290c009805302f6051c5fa8ad882f72e0c5548add14862a9c0bd80530f52176c2d0893b019e2d1431d85af0c3224ec39f85a10f2619945a2863d147a20c40c38be517c2286438d41878c6206445a5880b111505ee5548add00a6133c5658013058a094c56b825103aa2acc09488170e062b6451e82ea80a7014c3ed410b86d20a62064c6ef015a39c205ece650d661abc73883151c9e048a05cca3f063102b644b8985119d014e0298bf515b1014e5fa801315522b74521805315aa2a541ba8b0912a6010c06e84ab0f52318456b8e8d17062a8c5538d79009631dc56588bf19d63bf47668a3d00ca33fc3e18691163e1f9c22a86010bfe1cec25a82a3053e25940048393144a0b0c16387250a3a30046068209151e123c064847308161e8a032cad5062a3994728899f01b620bc37087fb187a380439384430d5e1a6476e8d4d1e422b1460e8b071c12048c7388e8514f6286c14c83d513f23bb477781e907c627945b5405395522b7456b8b831486004c1ba804b1596014c2ec88fb0aea00cc13682130f2e1e6c04d833d0b4206cc4a18343069a04845e2854901722b2c56e844904d6294c0ab812d16fe1392029caa915ba290c49d801300961ea42d0817b1552004c56e8a43015231843d48ad71d1a2e0c5518aa71af20dd456588bf19d63bf451e806b17ea0374766819719fe1f0c58f86910e221f9c2ee86010bfe12d413c827f05460a7c4b280090726286416480ad1c9e02ec08584c9071a019402980bc821733ac4cf8c7701b620bc37087fb187a380439384431cca1abc34c858f15ba061c583800d0b06316408581e2830f3b747008c771a9a3c847328e09024639c4742818714f627e450d8b2f07aa3bb477789e516d60cac69b8932832f267c63b80db105e1b843fd8c3d1c021c9c5628c1d160e382444486ad106216843d48add1276163c6a68c61032e1b3425986470b4a2c543b88bad1432314c30641979c0238244448c77158a1bac0cb89f9165e34dc45541979dba3a3463b8f211cca225c73886b30dde1a6453d8a1b149e0f5421b8eed1dde07a40cb89e516d634dc191417b95b21ffc0dd813f01732b6453b87a914862a8c55389590ad209043cd80b8817b248c1f883ee81771414258835481532b7456b837500962b2c05481810cf202441008363016602f405d821104f202343ad85b302f62dfc54d41bb927602a446e8213152217d4381410b991a195c645406595ba139c25386cc808f))) (q (q (ReplayFast.packedGroup 6 0x1fc016404595ae0a041db40378d8619da009c80b111a0aca005c00b0d3a34dc16a40079c0238542bf80ca80072aa400380450006004c56b809112ad001e022800715aa00e40014007802600dc02284eb000e12cc3d385bf023624ec4188a23158d01160098add09de2b5a01bc045006e000c0098ad70122255a022cadd002613bc56b4037800e2b740018013008a01440298ad9064219d45158ad515ae003c1a582f500ba025c04a833109ee18dc18b8351047e00dc1724053808a014456b8003002600c41b5833280a32b7400984ef15ad0116003804500a60142023c9f9008d014e0018add0026272c47140518f8a1e9c51e83b115f620c4189881109da05145b1404580060144022803915a901160288d791c02163c6a6804519d2267c331869f07ce31dc06d86e10ff630f43938edd000e1e9c00180131cca0d64190893b1c2a15fc589830315ae3a3401c803f1c9e20c45508e710d6634dc08d8d41160e382457a80c91cb229ec73683690d8e014c7668a1b1dca1b145118ef5028605c4269890c80a728ac3ca830f032900fe1b580910aa63bb477787470d7e104c20a803f0eea0c7c10981cc80a32b740288012808b014c001804500722b52022c013000e2b74190893b072210ec4188a2302361e9c56381110232167c3ba864b008a1b8c3fb40579c122bd2029cadd002613bc56b405189de2b5a018cadd0ea22cda003c0310006001c56a803995ae0244378400795ba004c0038ad900062b5c04882df124d001e3ed80070062004c56e839b00062b5c25180188063004c56e84ef15ad002603d8682800f001c56a800300262b5c1a586c0800f2b5c56e8013000e0cfc00140078026000c01c800715ae002456b8add0ea210b41c1400986d60cca003c831000600e400988e3001200c40288939000d014601885ad0012043a003c5ad15b21ffc53b8959143a19942b48a3d1012224c41589d5177e1f5c4a782b70266001a01cc01315ba13bc56b400995ae004c565843b15ba0e440ad800309de08045bf8009001e2cdc0f3875103ca0774218846114da0d7c4af8a9b03fe171410f80a1015e0cd2004c01315ba0e442778b7f00620dac00180910b5a004c565815b087613bc1968831147a08041998363084a002454d8179026204b437d822500a2037c07085e50aba1b6c1438039062501463e284b5131e20445b18083031218a41ca403180622b5a01bc2e90df900c6018801315ba000c1b584ef006e2c2456a403795b2004c001833f12b2287420384ef10620dac565893b0ffe29dc3cf80370f1e1f742cf849b083e0cca018c01300062b74277839116fe0066565820108760dac04884ef02b61b041998363084a002454d8179025a2f7c2dc40039552000a002cad914ee1ca438c850e800700640018ad700262b74277839b09920dac00e819b04ea2b5456585a112362b6429081630145000e56b801315ba13bc00c87a909d612cc2d2836b0006094c38a8831000a2b740098ad7003220c427787a909d612cc2d2895315aa2c545028bac800b2b6450e80308007004c56b801915ba13bc1cd84c90f5213ac25985a508ba00241b58003002613ac25987a912a62b542d08783171e24ec0928bc5037e2b2c09880051676056c21d814b02ed000e56c80f9143a245c4188395004e2eb43ab894316be2c5c56a823f0fea2c8c3f682810cbe12a400185cf027a0144451891b037a24b2028cadd15aa092456580fb027100663d48ad700262b7427780190d520dac00e8ad504ea061c2ba809d013613dc2118343128616845e281210a92151c2d08acb02b610fc0938a3d141a1c0c57d8451057e084c63180510205006600c8ad706d6004c56e84ef00a61e6c2ed82530bbe177438a8601106620d40688013050620d456e84ef189e151c56e8013076212d40ab8a0914aa17b456a88111126116c5268689010d014e00c854700862b5c1b5801315ba13bc3d4805313462dc42ca805700262b743c18ad5008612ac56b8927013a026c27b836b09de151c4d187a916e216545118a1101ba295442e87c100021e1c11f87ab060a30fa02bcad90a8e03741ab8a5480a7151c0218013106a1d04029878315aa0c54732801315ae09f42bf8e511c2a38046bc8add09de0a041418c4f18c2159469b80930ff630f45898aa11ce23a14331858f1a9a1a7c1f386ab08861abc7468a7b06d2116c5478b35106a151c76e8f210f521b145118a0d0e0628245538aa315f6107c58f82a10f7631dc67f85511a0e1b1c15a83e51c12387461a897d086e0cdc7728ef503ae14bc7788ee31da23b3435e80cd176e22fc0d4856d02f5014e56c8675145601dc0b08a0d0e0628245538aa3054206c4204807d0ba629bc263404794f6042a00ccd7918c22b5c1b5801315ba13bc746801904a61804419890100260a0c41a825315ba0dac27787150f362814216841f084a1c3400480530afe385470085650cc633ac18d86e10d3a0f9c355801315ba13bc38687fb187a2c4c1818d4d0bba177c25a85db18ee094c1b5871510c2163c0218f210f52399469b8d41160e382405e8e1d186a032453d8369008e17742ef84b500262b2c0ad81991002170c52b809f0eea0d92023cad51ca225f418a8349086e011c76689d301c5014e56c89d30131011e76e8a1b1dca1b74768841b11a23b8c1ad81d70dce) (ReplayFast.packedGroup 6 0x63213dcacd147e289a139c1530f820882135ca190fad08d64438afe83e32b6450e8a7703e102560e485c917a233ac04a41f192761ffc548879517b615a43ab853d03e208d2134c7c311ad098e2d887751471097e446839509f61cc212ec4b31629094654686910f862a12124cad5070e08845f28b3a82cb2b541c3816507021244399824189662cea11cc81515aa030c49d85a10f5228f42e18085105a0ee41c0835d1002132c3e9884711ce17f20dcc5c303a5040659a8ad506e22b3c061893b0b4214341c887a9037e10ec16e84b3037216940808395175a0fe44fe8b8b0ce220b2009ca47102a113c2a786cf0b82088411c801312ba1cb447388e110021efa11cca47102a113c2e08719044227c4472801282cb2b542d0893b0d1a2f74399837102ca1fcc4f540979c2a025a11ac7ff14ee19b4339840f0441087e7468170837f2b2c2a380e7144606fc10d421797c217e2108cc6102e6163460e8105991a322c082865112a1071e73281c6841316d440041959596151c5498194829305240c1420383d629ea100c59b0eea26e20ffc5430f821dfc43141f3877e2b2a076ca9303510146076803f0d4e014411041ed8dd2237a0f5c3151385079e18a86b083cb10d401341e38d2e08a415341df93b22eba0ebc2ff05ae082416041d58f861a4452381e2839b288c035410982120b820e3ce59019239b40ac417789de0e445b9409780ae025a0accedd1d9a2b6453d8b330dae05640bb41c584361a2c2cb41a595ae09b40d241bf906e0ed2084c23f05c5041e7768eef0a321d1c2088107021101fe1388acb00fe1b7c52186110206050c3d541bd95522b4a0c4c4ff0c4905ee1b685cf089905163e587bd0ac504260848ae681772b3426980bb0575025e7668ad915aa393c04b8e59027a39b434c814514f6052c599899b0dae056673c8e7b117a0484498818905e5055e768815902ae048417984d902f506ee455895518c222ac4148623136204640d4415782ae13620d9c55100ca24dc30341ab801a05c20d0c1ef103d05ce2b28172815f252c057419995961ed403f41778d62266c34c8ed10dae3b8c77b8176812b025457b419383260c6a0c3cefd0ab5046e08d818682e32e5470480bd1c3a1a6461a86c7019205c20cbc8051cb229ec736899b0295065651185d082973b340a54193904e2d5a0c4c10f0d7e28ba0bbc12102ed061e08782f282973b440a541858d5e201434c81f282ef05dc179417f85021d445e14171824229ec0b882f282f728bc08741778ab6043a0b8c7e5021d052e7668ad9029623442ad810f05e60fb40b0c6d702ae0fec76e415d9da2052a0acc3371dcd055e50d86d48297286c77341459ce63a1a09ece710d6504e6331869e8253198c34e41219e421a4a08dcf210d29043e7908b24821b0ff4457410b84ca09ea081c94312ce17fa07cc1a115ad03ae4b7891081cb12d44c7409f8222027a06dc0e50e55032e0658ad280632d0c01840a58022029200bc01715ad035606d80d481c7056456a40d183be2b5a067c6cd15b903061d384288163034456940378bbe00da055c11b159d02a63898acc812b025433040a1907a0bb204cc967152d025e0ae82ca812b0c6c2c1401980322aa456e407f888e2b2a035ca3d12c9006600c87c50181019e46688208033006412f8a4300322b5c0338d7901422b640948003102a28f441880e3155231dc0d58e01154601ac56e800315ae226456a8aa30b420cb441880cf0f5228f440a882d077225241d2809480d702c40678efd1c9e0374416887f112622544a48263074a14b403f8003010a28f43628a230a8e25944b684b5100201ac03e407f80fe0e343d485a117ca191a03fce150afe206c3318ceb01b61b8434e83e70d563c842c48e8d1d9a2b6476e8097166d01ae29c83ae80cf2b2c51186c501c60dcc0338ad709e2219a033c8310006288c0718a3d0b7a028456c8ad709e21e9c55480190cf220ec59b8579009a0774033401980d6028456c801915ae2aa44b380a880d7038c56b89670762040a01fca8d0539006607c80eb1c9e2aa456b896701c63a340508ad90216043401f80191c2a15fc6a68c771036198c2c7869f1c0233ac06d86e10ff61a943558443117e028469b8d4100fe02640038e0915ea387472c8e731d9a000c2c486b10d32380470a8c771036036c37087fb1a6e350403f8b130afe2aa4790858f15b23bf44798edd0d9a0174259831d021e34dc4188d4d000622ac56287a900d616940558cfe821f35e4597401995ae0e445bf8018821b2b5c4b380e30762040a085c0e315ae259c56583b10207000c03580dd03a503e656b8967069e19e2075cad712ce024437840b195ae0d2c00180b100d6290421140e395ae259c56a834b0cf102860508bf481c3256450b8a3318550346675826901b61f0c0608c7681972b1446c40b186f22c2202bce0100ad02be415880281572f7421340a3951a10744c140a195ae0244279800301420b7c3f8850c81432b5c279803915a9027e08c83c4812f206c675800d01b638241468096813335e4583409795ea080a04acadd11322b54277839101d5021e0f68ad880ff35342c7810c80fb17743204077851e0aba032c8b90c9e195202ececd15b23c8456e8e5b1ce63a1453d8a1b06023b4421b866b12a6393a029c54515b901462a18308805b)) (q (ReplayFast.packedGroup 6 0x1fa400a82130e0626ec1b687a917061f9c38a81010cce1dcc342825b0bde0d5a065cacf0fd231dc63080cb0ada03b46758c8d0bce162a00acacd08d2012c56b81a700d20a440bd801501f504d65698aa915b904960ab814a822b12dc57740ed98c200942b680ed19d5040650e876881eb04541ed810115a6119c5658547159e1ea40c78a2315ae284413e80f500b504065678ad30f52045456a805115ae13bc23385af0426046c5668101009601a4111410195ae2b341968acd159e2b4c028810715ae13bc56c836d04fa1134027810115ae13bc07d411b959e2b4c3d485af0f85041e56987a900062b3436889010fce1f0a077ce65062a2012036c47f00da081c08380ee822b2ad456e41058ab605d408d40fb95ae20c4428846901f504065468815020a20545468acd08c62b5c277846706da05ec58b83a70456045456b836d162e1ebc51585f302010456565815b143a256408081e31765041656a893b06e21ffc0e88a1d15ca21b410d872d17010406533876881f70db40bd8b17074209340d1823281d328f4041405195a601445548adc80fb2aa456e406595ba2b540b785a114d624ec36787a9102a034c45a8973073a13d42fd880101d201f4420884711ce0faa030c5470f523bb477781e900ca11644f2859b0c061f7c3c4806081d305bc2a089ea8173318406a8c1d18ee04ec1e9409598c2025408281c880a302e40288ad301d2290c5548b3901f62b52074c05101d202e45698a43159e25bc5548b8302022cdc5ee4101966e0a3a074c0b900a22b4c0748a4315522ce456a80fb84ba0b72074c0b915a62b3c0288acd12de0e340018689176502e6567805115a6290c0748ad9159e0144339896f01720e6c4ec85d3095a2a3c0ef40e9822e044c55482dd09661e3a05ccad915a62fd202dc90304e5014656b8ad31552016c5218b3700a102c65028a5680a32b3c569805100b602c459a8ad5018624ec2d083910f52290c07487c302ca15642a18bc50c061e7409b80b881d32b4c567805b00a22cd456a80c31276168405883910f52290c566825901d2016c0288b35159e2b345218ad307222b5412c80b10f3603ec02d805114860e443fe40fb8086284414340e993da2f145a2824102da053441880e900a2016c1c88a4315a62cd456a825910622b3c08080b081d3010c5468815147a16444428381108e0a2a05cc691148e1c42058caa900062b3452183910f522cd459b8b0508660b7456a8a8f0966168449d80c30b7e04943e18533046a291c0588acd0d221f0c2ee879d104622b40c1816881632f14236814903a902be08881191691016e56c805115a62b3c5c18aa3154e2844504805b00a228345088a0515a62b6456787a9148609f41b6840708ce2c5c4dd81ff0441016e02d8ad300a22aa4521843280b7016c5088a050f5208243fa8757118e171c12d405b80b618540b38815159a137c0218abb048d016e3d48003163e2b32028cad314862aa40288b3700b501d609d80ae80b72b4c56c8bf480b32b6450e87a91086153c581859500b22d12028cad317062aa45678a43052e2b3c2c78c610aca353409c8ad31d1a2e0c5548efd0f52290c7008d790fd20f9c07d826b167212ac4b7838d072e0e6424e8edd0b9e2a3c418805104d6290c56787e901f62b4c5548b3907320e5c2e7883109561274547838d12de2e0c3cd828104f6010c1438255026a2b3c07d8a4315a62aa41358b39071a2e0c255849d151e25bc3cd827b008622fc14087cd0bbe1fa41cc83970b9e20c42c78c610aca353409c8e011af20f9c5538aa31dfa088454980b919d602c467f86e101961fec60e8c3d160e1c9c70488890d5a0784728812302d6296c02d82650bc1016e0f384ab093a2a3c3e68b39071a116445f88311dba163c6a68e8d0f52016c03a898901fa096a03acecd0d321b1c0908d370405016e59c8399072e173c3ec834106da1cec255849d00ea075c323805b04861ddc40c84cd1232251411840518e062c7c1098acd19fe000c45f803b0326063406e86e106da095402587fb00a203a461e811502322a4c0f082610e4e12e422c8ceb1ca2032c2218c1d160e048c0c28ecd147a30a214bcacb019a288c56c81bf15aa1c6c59c428f800615dc14041bf9596151c3d4893b0186132c0df4287947a028c40a8884826b2b4c5c18acf14862aa4255849d151e2ce41c6896f0f3609ec1cc83970b9e20c45538aa306da296c025800904ca1782004c5430f5204d4558860310be195c50c800901e105ae51e816a84070bcc455810f165e156c4fc8ef51cb2080c59941e1901a02140e98a630d1e27ec0f089c884d72b3c5698b830f522b54061826b050e2b4c5678ad50186177425a4287963e2b340018371096909ae5698acf15aa030c07d8b8315521ea4521828715a62b3c56a80c317062aa4521879b050209ac3f781d2850f2c7c5668003050e1fbc0e94287871a1ff2135c38d15aa24ec56785a115a62a9c5518aa90f52290c41888c30966169432382410eee1dc407e8543156209ac574421795aa15cc10b428180062bfc54784c904f503ee5698acf15462aa43d48a4315b22874140896f1416258c4b082dd0d0a03ec2598acd0076037428185950c8e20fc322875685032b4c5c18ad9143a01aa120cad5070e24ec2d0879104420904248418d871a20c438d8a3d102a) (ReplayFast.packedGroup 6 0x3b41088d790b5e2c1c2ee8e0900ae05c425a80c908b2136c13d8a7b0b361dd40a885d7151e0a6403d8b5080d301745678ad300061ea401f8acd0f86291c36887eb025501765678ad3000601545218bcb0f5213242418ad917ea0e6c10a84b3007e016e56687c30da21fac3c7405995aa16843d48647127618b40be8bbb15a9015656e8aa915a500ae56985db00a9004603680d9041e00ac00840558012291c5678ad30f5204ec1be825f16c62e34408863911061b2a027c689151a276451e89591215011e0f58a7b03ce0c9c0f68124807f166c4c94015959a06dc4c3401188fe1d1c26a8626801300240088acf037e2b4a004c03f148600fc0288ad7001207740ed8851002a094c39e4015807e011c569801515ae002402881db03ba21440088aa9009e010416d404f80a60e5c0bd4041959e168449d87a9178a0e5c5f28b15015e0922004cad3002a2b5c0088acf154600fc06187a90b4224ec3f4837106da013c3688bdd0f861f9c5538055106a09f406b8041010a28fc25a80e50d2207140cf8c2b0e8a03f40048a2514b20e1c3ec87f9101a2f1c59d82d315d901565698acf0f52013c36887c30fce1cf2027cad3002a2b5c56787e906da00441b88aa30186168449d8051159a012c027825300aa20d402c8ad3009e3a340088015007e014456b805504f209fc0208ecd0b1231842b28acf0b1e2b3467f8193051a0cec7008e09111235e46a6813907ce1c9c35688351276032c45f8d3711562cbc15486b10d3227e4023832d1dfa1fa40258c7706e22aa4061805d010a06e40e98a55044e1a3c67582910766084c2c281550b2d016654681d3096a089c34782910426165c55381e100121f7202ac04f04a61cf2027cacf0fd22b34025801515a600441b88ad701861ea402885af0426013c148822706b9013e567801115a6030c00a803f008e1ea42d78acd00761f1c3dd821306e2015456b8acd065a012c1b88aa30f5216842348085096a0f7440a8289034601ac4188a3d1432013c445405583a612d43f7404f928a2a62020cacf01861ea42d0893b0ffe04fc020404780222b643ff8acf14ee005456980c30f52168449d813f162a095c152404194ee0be201fcc5b15a5005601f84c1007e014456b804700a22b3c008893b15a6030c551803f002a000c5668a43154e1b443d48b1f0bba2d0402740159d9a2b640838efd15ae000c56686d1107231dc1b38e8d18c215940b986e1025238046bc83e719fa1ea46a686210b1e1f0c55a8b1f187a1f9c2ee87b116821c9c2ff827f04f20cec7048d370196222435681bb017a2cbc34c89f90552005456780110b4224ec4a984c9019e247c50384b304321e041138a590d0a1fcc09f4015838e28fc25a8e4f185612ac00a82d3144a0104392404783ba076c047846a807f2a7456e401585922d441838817167d0046008817515a5004656a8acf00a22b4c01f80cd15b22b5c02381bd002a07740ed821d10a200440bd401595a600fc0238015159e033456c8acb0a8e1ea43e1848d04aa20c40ca884907560802023cad315522b7201fcad301ea00543688acf0f522b54028803f008e07740ed8a5b15ae094c04e87e717821f2c10e8aa315b21b44567895900b1011e01f8ad301ea00543688acf0f523bf456a8c610aca35343e18ad70fce0db46bc8ab5163e1134308825515462a9c2ee85df04fe09e469b80930ff630f4023804f15b2254c06b40479ca231842b28acf0b1e04e47008d7907ce1c9c22180511a6e1b4441c8c770f522c7c55a8e8d15aa3994001831519fa05cc35780cb067606ec7048123165e03bc023404f943a27043fa83570eae17bc044403f95a62aa456e401595a62b54567805115ae04d400a80cd15b200fc0ee81db10a21bb410e801102f500fe00a8acf15a62b2c36281991446151c0c780e7159a000c56b87a906da00fc12985dd0e2a20c42f68143152607f4110859b15462a9c3cd86030f9a193432783fe807f2b3c07a8ad3002a03347668e8d1ca238046308565159a33fc0c986e1025218843528051026a2d3c393844315aa33a4565802515ae00fc63b80d51af22c1c09181e70d3238241b68aa90b1e3534362819915b2151c0c787a91dfa16bc109803b03621f1c551807f01ba013c02a8edd03661b1c0828ef5166629ec0f58e59131a2cbc02d885100d201c469b81ad0c4607042c2405b9446151c56787a9162e040441b805a80ab0e3c2e78071045d00fe56787e8802b04d45698ad715aa014400a81dd03b6296c04e803f01ea2b4c5fa403f95b22aa429a401595a603d45678acd00062b5c1b6804b18c2159467f81930dc204a47008d7907ce22fc56a81351d1a3bf472880511a9a18842c787e9169e31dc3938443002a3b7407d8ad91d9a12ac09b8253103a1c5455487d910621cec01f827f04f20d04076833b1a6e382409188ab03ce2cbc34c89f91cb207ac53d8b330dae041477a851903ae0dec24f847f00e6015209bcad3159e2b3402887e915ae012c3d485af042604dc14880690546069a09bcad3026a2b3c07d8aa90f5201442d7821315b22b5c1b68ad5084611341a4804f013a294c4bf84ab14a6127c1888acd00960b6c3ad8069034e06bc22b81b505ad040656787a90a8e0c2c52a40fb81ea2fd4569401595aa005456c895315522b4a00ac051026a2b4c5678ad715aa)))) (q (q (ReplayFast.packedGroup 6 0x15fc70a8b13060620c47468815151a28f441683b9111a14941ca81a90b6215b42c882ab03a6382402b8e51015a3964023831d007a33ac3628a2300d61c6c56d879b05e223e425a810b0211016641683b90b6e23dc10d84b50b260dda02ac4ab159a20c43d480a3050e1f840218379129225141c6848307b2022c11f82b10e06289450c8a2104a61c541de881911fd00fe5548ad2807b35e41f1402d802a2b4c5fa4027802a2b4c56c8bf4802b20c456980090022006c01080150f862b3c0538815014624241f5402189de2b5a00ac8310029007e69b8011151a002440a857f1c022b3c2c78c610aca353409c81930dc21884352828d0e4e3854589830315a61ea408c813b0f9a16940d48c770f761f1c499803d165e0e7c442831d128a28dc72d8be11ca2011a00ac0151596151c5668021003e009c5698acf0086006c1c884ab00222a340048815147a09c40c78287105a0ee40988395042614941bc82290b3616c43b38697007e109420f83bd078e08ec217802c807f2b3c56987a9162e2dc200acacd0042007c0138ad3159e010c00d8011001228f4418882d0146084c2928acd00862a3406e803f08760e445468815045216c43b38697002a04bc50680e8807f0e541c5867d01e500f669b800911222234447857f1c022b3c2c78c610aca353409c81930dc21884352828d0e4e3854589830315a61ea41ca81a90b4a15b44998be1165e394418e8e59008d009e5698acf008600240088ad3147a20c44ef882d0d1226ec1ca401f803e254c010c01100122b3c028801b15a600842ef85dd0f522b644188a1d0a0607c401f80270ee6199c12d88010bde17c440781cb01b5009e56b87a9072a009c0f28757128617c411f87f51002089c33686fb06fe00f2010cacd0f522b644188a1d0e061eec3e3803b01ba00fc0108395141220b2010c7a90ee6245c149866704b629bc2ca83c11555007e5548ad2803701f4569401195a62b3c008802100a2006c00f8acf15a6000c566801103e62b6456580550926043442a8ad680ab2b5c00f801b159e2b4c0018acd002207cc56c8acb00aa006c5678ad300062b340088acb0d76014400f836b03e62b6425581db0a8e1ea424a83fd0ea225c461f89a30eaa054c127823714be298437a818880ab014c4188848804306fc56a401f959e2b4c0088ad7003e2b3c5698003159a00440f98ad9003612ac0048acb0f521f0c2468a430d760ae40108aa915a500864a98a470d22208c4188849093e2a3c299814f0a4a1f742e0880b004206844e3401f837e2b5200dcad315522b72008cc610aca2b3c569800302e61b8409480090afe38540288e0100aa004400d828d0d4a1c9c5898303003e016456b8ad302ea01445678ad300062b3402a801f0f522fd43a889710da22c7a02ccad71d9a2b640018acd1cca3854700805902ea12ac089811708b22cc40018acd0afe2aa4241845b16e63b7477e896f148e20c42258e8d0355016656a8aa9162a12cc0bb8efd10623a340ba84b315aa2b645f280cf10923b740068096805725641cd86370ba5007e732800900a201545698011159e000c054800d00ae3804630856502e60a342bf86e10252006c35287271c2a2c4c1818acd0f861edc05e8e09015a032400f8ad91d9a044c08b84590056393c72c8e6d15aa1684554832714861ea4746805b071a016202dc1591dfa0e442938b1480b3149c0c8402b951e290c2bf8e1514be116c4a98efd1dba087a00fc003159a1f0c3db8a8f1486045c00f8ad504d22fd422d805b0182149a008cad715a605d40158acf00222b545698a7700b100ae7668ad9001215fc70a8c610aca2b3c569800302e61b840948e0100a2015402e8d7907ce1aac69b862b169e2c4c1818e650022393c003813d15aa24ec6a08b3117962b345238cfd00562b3c56a85a11276014402a8b3115a61ea43a881770966191c24c8c5106d61e0430083d080573bf4418802b1d1a31dc34c8ba501da113c04a84d300ae065a008c0090afe38546308565159e2b4c00181730dc204a4700805100aa01746bc83e70d5634dc3158b4f16260c0c0ed8b3117962b340088ad300a2015402e8bf50ea22b4c5fa84ef159e000c56689710235004656c8ecd10aa12ac77e8adb1062290c1c6839706d600ac4248e8d1dba003403c8c510b9e05c4186873b002101765e58acf15a6000c5668009148e0154630856502e61b840948e650afe38540288e010c42290c3e186910d4a2d3c3558b130606017456a8e4f1276168400380691dba01b426980731d9a3a340308ad915aa0e445678ad300062b3434887c314861ea4058814f0a4e1692030cefd1546025c0c28aa700c20032039cacf15a6000c02a805d15aa2b343e18a4315a62fd456787a90b5e0dac16f860080db2b3c56987a90b5501a6567805d15aa16845698003159a1f0c02a8a4317961ea40348ad9019e12cc2d286470ee21b443f58aa314ae2a9c52c8a190b9501a65678ad300ba2b543d48a770b4a2eea02ec0090afe38547008c610aca2b3c569800302e61b8409486210d4a1aac02a8b4f16260c0c56686910f86290c5e586cf19fa39943d483150d5e017476e80691d9a01b40348ad900ba2b3c569800300aa290c5e5845b151e2b343e186d1141a09ea036cefd10621b443f58aa3154e0dac05f8e8d18ee1a643f381030bfe) (q (ReplayFast.packedGroup 6 0x262c1bb821a804300243d9802514820de400fcad7013615d2009cad30026030c56a401395a6004c00481750d51004e569800300462b541b884b500121c0c3dd87c70076007c0238ad300062b5400986d903a5004e004801f15aa290c009893d0081004e5698ad513da2b4c56b8a430006008c00f804b001209b438187c3042600f456a8371096a2a345548a3d102a004c01087ef1766298c46a82f7018e1b94014404795960ec452a817515460e04023893d0081011e001881307622b4c3628ad506e216842e68a3d09f2148c10b81f703ea222a010c04b08d2069c2f58020803f2b4c001802315aa011c49e8815147a1c0c01d87c70f760dc425a87a91486108c41a8885185607e400f404795aa168456987a90006205451e80230e0600ec3e387bb06e212d45518047106a29044428c2b128a0142023cad30006008c3818ad50b422a341b884b50f761f1c01d8a3d102a17343d48bc51546011c521805306d62b5a029cad3000628f401e8ad915aa0dc425a8a8d0b421ea41c6860f09662cf43238a59172e1d6458781ef121501460fc8a98808f2b543f7808307160e0458d838914e2229a009ca3d15b22b542d087a90ec21d7c4e284cf071a004c4d08646807b2b541b885b509f200f2011cacd0982008a009caff03ba2b54004803314a62f94009403d8b6a00be1c2821a802b0054338864880072b4c0ba8ad300062b34011400595b22564002402d95b23b340ae8161005a0bcc087802f007a0fec76e88a880832b5c13689f2807f247440d843c807b3bdc0c3402f9dea061a016cefd024100ae221813c804f2b5c1b687ce804b2b5c4c087b28047002456987c30d521c0a010cad706da09b40d2842308d2012c1d1824d00ed007e56785a1127e01ba00dc00915a61ea400186a911d62b3200ac1331799004e3d48ad50b42191c24c843508d9004656587b50d9214ea004cad302ea004c00a8011159e2b4c3d4800900a2006c5988815147a008c3438aa70da22a8c012802700a2006c5698023003e00440048bf5155200542428ad915ae076c0ee8021014a14d2013c8cb004e20c453e890710b5009e4e4838b052a25bc2598ada804b014400a801b00262b3c5698023003e2aa400886cf17ea2b64598848315aa06e2011c051159e00245698011002a006c00f8bf515b22b5c0ed81dd16622b340118aa915a5008e01084830a6a010c1fa80a480432b4c56780130b86002441880110f522b5411c8085007620042d7401f8022205400a801b0026045c0898acf15a62f2c00f8a470d0e03ac010805315aa2f9458a4021948e205408b81130d0e03ac3678ad90ce62764015863716b62bcc396401f959a0144567800915a6004400a801300362f2c0ed81dd15ae20c40c7820b003e0e440298635008608e200fcacd031e056c51e8831102a045c089801f084213dc07580230e1d007e3d48ad9143a18dc5068734803701f4569401395a605d40098ad3003e004456a8a470d9e0764009801115a6002440a801f148e20c42278015159e01942868ad9071a092408c82508027014400a8ad3003e004c5548add17ea2b640088a431662120c2018ab88027007c00a8acf00a200945988021005a20c45678ad3003e002400880250042014400a8b311796116c56c854f03ba291c3d4801b0026166c12d816d1576094c4008ad700021d44385815f004e0eec026802f090100b60f98ad9136e116a00dc0251796007c1cd801a804b2b4c5548adc803f00445678ad300122b3400f8025106228f403a817515aa0044569800900a22b3c3d4801515ba082c51e88310a1a2b6456b85a103b6077403c80a50e16294c0208be504a6191c2e38852804b014400a801f15ba2cc45698025159600b40128ad3003e2b74028801516622b3c010845b019a2b62016cad70d8a07342788402804b00245668051002a007c0088ad3159e00945fa8ad7106228f403a817515b22b740ed81dd014a14d2012cad7002a2b34569801f15ba00840288b3108b60094567804315b21d4451e8831004f00240088acf15a61ea4416836b072a1804168402595ae2b340ad845d002a05044de801f15ba0084028875101f1007e5548ad280372b4c00a8051159e2cc44188ad70f521d4401086f70846127c56c8943096628743b4811b0efa166c336825b1002171c55240159062004456780150a1a2b645698ad506e2030c00d8025151a28f40e98085096a0764438868f01ca30ac4858131144a007a012cacf15a6005456a81bf0022143456c83710186006c1c8843b151a28f40e98085096a076434780e5121604c400fc3f907960bbc1e6401595a605d4004883100222b4c567801517ba1b3c3e188b1102a2a34497853301462a9c12883eb096a2a8c3b8894502290056004801510623bf4569801b159e31842b28011159a33fc0c9828d004e2b2c67480cd037e063c3628a23004a2b647668e8d1ca21c6c2558007129a00b401e81190f9a02e401d8d79160e015c00f403d95b212ac38d849f0a8e0e54158885f12860bc4173402d95522b4a013cacf159a006c0048015106200445698027005a00fc02a803b01ba00f440a8a8d147a03cc2e18058807b2b4c00a8acf159a0024008801b1dfa31842b2858f19fe064c1468e011a9a04e437086210d4a1c9c013802d007e015401d80dd0f8a31dc76684ab117e) (ReplayFast.packedGroup 6 0x2456686d11af2001c61e801118ee20e2003ce65001600e47278d790afe3854003800d055a1aac0154011801233f448e801b1a6e18aa005c00919fa002a006c01115a60024566896d12d600a400687551001003600b8e8d15a6003c5fa8ecd0d322b6456b8011000219e41a78e0100722b5449d80071cca2a8c0048acd0da220c45228e4f0afe38544ff8aa7003a201453d8015133639b460b88c1001a00cc0108a8f10e61a4401f402995a6002456687c28023005c56b80010cf20d3c70080071cca3a34569803915aa003c5518009159a1b444188a451c9e15fc70a8a15089614545538a1915b23b3434c8029100a29ec00a899b1cda305c460800d0066008454784c900aa1f0c0084029959a051400ec0bb02260102003cad70072393c0008007069e19e200bc01d15a5003e01b804500022b5c0488ad300122b3400b8acb0d760ae401c8ad5127603145f78031106a003c3e182bd0e2e2084014814f15b20e442938066808b002456686908063002400b800115ae0244062803915aa24ec5668ad3057200c201dc891111e0e941e08be10ae6012a00bc05b15ae000404880c5050620d4022803915aa24ec5698009159a005c5238815089e00c408b8bdd0d0e03ac01d403180122b3441a8a47102a113c56b803915aa0e1c01e803100a62b64132862c807b00e45698009159a1f0c01e404391fa23e41f54035807200d40048acd17aa2e4447c8452802f00e4000805b001e002456680430ac2013456987c315ae0dac04880c50d2210b400b822d0f6e1014547807b00a1005e02d803915aa24ec0008bef15ae02440628835001e002456680430ab22d9400b803900122b4c56687c315aa2a3c26481d5140200fa00bc0190966005a021cad300122b343e18a470da20b6200bc0390002016c5f78ad7012203140078ad5127600245668b6515a61f0c41a86d1083e10bc15e804315a6002456687c30b3e1dd43b6878b00f6073c00b4043940a008a007cad7000202440628283008a0dac56a893b0cf200c4267800f0ea2014c4f7803b15b21bec021897700be099405b80b512de10ac20c87ff0c5a047c040405b953e2b4a02cc009159a291c40a844f00722b5456980e3059e23a4487891311961d4a02acad300122b343e1805480731b4c01c8000808f2b5402c800315ae0d2c0234059953e2b4a02bca3d0409015656686911159009e56686d10339005e013801680a7003c0bf800480a321a400b401391de004a027c2530e2900b643c887b09a1005600a802c806300540184049802a033a007c015001d010e00a824a8077005457e40378a7e2b72019c015158100be00a81468043005459b401f95522b7200ecaa915b9006624f801595522b4a009c8f103160e1a008c691029d0026000801915a500165678001800a2b54010800104a6000c0048ad704ea249a002c0010012000c56b827504a60c92000cad300022aa456e400180022b343d486d1163d00060028a3d0012000c56b801303362b2c00e8ad509de09d400b88150f5a0ec427c801115b2012400a887f006e0de452a800102c5004e01780050006002456b827509de007c56c8a3d0722010c00e8ad50b421ea400b881502b6297411f80c7151a1eb45538a6301be20f458d887f128a004c5068aa303f62a62017c0050006002456b827509de007c56c8a3d0722010c00e8ad5002e205456587ad076213e443f803706f2295400080c702c6213200fc003005e005c00e8ad5000a28f453b804315ae13bc0048275102a00cc508887f06f2007c27b8127057e08fc1bc88e9161d00be00e8ad514ee16843d48acb0cea1d3200ec003003a002200acad30f5200ec2d7400595a6001400a8acd002e044408c811704a10056004800300a21b4c0278285074e0ea40d2400595a600bc0028ad70006284c5048ad50b42002413787a900a60db402a800904a61e6c166801480ab00bc00287a900062b542d086d3001209bc5e2893d0845014e0278051000600243698285074e0ea40d240058006002413786d315ae1ec4001800904de1b4c502802f15aa0014028804f07221e345098acd15a61ea458f402f8006013c31f80088023005c008802e80a30144001804f003a0022028cad315aa2b2c1ac8002809f2b745548ad2809729f414d402994ee00a2023c4c10e5d010656684d30e462fb201fc14f004500f656a8a470d222a3440a80a70b2e028c131844f0ee21ddc1f58a85171625144a488f713ba2f842948452806b2b542cf89150a1500a633a87a7013d009e026856110d5009643e874880472b341ca852b0fae15645a6402195ba005c4b480d2802f005c5e58adc803700fc3a14017959e2b5c00184ef0035004e56987bb0f4a16ba001cacf15a6000c5548adc8007000c009800915a6005c12980d1147a177c2ee84b515ae0d1c0ba8b83013215d450a8379109e1f8200bc00315ae004c56980090e061f0c566803b002e0084381401795961b141d886ed02ea2a8c3d98017004e008c13b8a4115b20de42ba809b0b9e212c5298063023a0d82010cad30f862b3401d8013000600240ba8b8315461ecc0138021106a089c51e803500462b6411e84ab010d008e0048013004e28f40018ad30f862b3401d87b31482251441a87c70f762a343d4895901c2013c2048a15165a2ba453782450786147c47080a107c2))) (q (q (ReplayFast.packedGroup 3 0x3dc41887c30d2218cc02381c310ee1d943ba8c59004615540388a2502f1001e4188ad3000e121c0048ace800f28fc56986d11446285425a8ad715a61b4c368805715b21f0c0238003159e02ac000875506d600bc289804f065e2b1a000c6d3000e005c4188ad300122b3400084cf001500060078009159a001c5698bf515b200042598019009225bc55c400180122b345698007154e20543688a4500722b54551883100b200042e188cb00761e141ae400b97ba00f2000cad7000219e41a7803915aa24ec0048acd001e20c400388b1148a2b4c167803508a623f402188f9118a21142af8c2b03062a9c106400795a6) (ReplayFast.packedGroup 2 0x94016804d10de2b6455386d3030224ec0178007053e089404684b501fe25945268a19181a0fcc0098230800f2b5c0038acf0002000c56986d1001202fc2ec8047147e02441b58027009a2fec56c87d9127600bc309800b00f603c4059400b947e1b445fd8ad9159604b400480bf000602441b58027009a)) (q (ReplayFast.packedGroup 1 0x1456788e30001000e0018acd00122b3a001c00304ce2b4a001cad715a61f0c3688691147e011c0018acf0012000455180bf004e121c3f5836b17f6) (ReplayFast.packedGroup 0 0x15a6007c56b800309de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008800400a000008400002000000000000000008400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008800400a000008400002000000000000000008400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008800400a000008400002000000000000000008400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 157, 178, 183, 205, 207, 218, 231, 235, 251] 0x80008800400a000008400002000000000000000008400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
