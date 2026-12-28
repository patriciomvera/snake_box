import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021e43a839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1722dc1c837)) (.fork (leaf 0x10d1a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0xf61742d853) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5d03a)) (.fork (leaf 0x17e27c4781f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a626c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c234466851)) (.fork (leaf 0x1de1bc35867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xc21642a849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1121ed)) (.fork (leaf 0x16224446889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61dc39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xa213c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde13c1780f)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xb614c2581b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2744c895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2fc588af) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b235c6a8d3)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023f4768bd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619c32863) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1181e9)) (.fork (leaf 0x13623c45883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b43284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xde1a433847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2dc53897)) (.fork (leaf 0xf617c2d853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea39452865)) (.fork (leaf 0x20220430841) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1b23542c855)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2d81f) (leaf 0x121812))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1941a825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be35c678c7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f42e83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x87)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1141bf)) (.fork (leaf 0xe619431823) (leaf 0x124898))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a22c448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a2344580d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b232463889)) (.fork (leaf 0xee19c31847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15224444809) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1021842f851) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433829) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744a88d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21842c857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e434839) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10218428821) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742d855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca33462845)) (.fork (leaf 0xd219c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4778b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x130830))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda19416825)) (.fork (leaf 0x15a29451825) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d234464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1da394668c5)) (.fork (leaf 0x1622b448831) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc59837)) (.fork (leaf 0x1b21842c855) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x85)) (.fork (leaf 0x14227c4d897) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x16228448889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61cc31853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45282d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x10615d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629c51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde19c31847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc56891) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf616c2581b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d439835) (leaf 0x134838))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1d239434865)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x10aa13) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635469853)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x1111a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1c237c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1a224447889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19626c45883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x10e1c5)) (.fork (leaf 0xee1a433847) (leaf 0x12789e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf617c2d81b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x20238440861)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xbe15c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c2782f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3ac668cb)) (leaf 0x1101b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe1742d84b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5602c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045f8b1)) (.fork (leaf 0xd619c31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f45682d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822c457891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842e851) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c434851) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x106a0b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb155b2b4)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e434859) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744a88d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c821) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61dc3a873) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x20230440841)) (.fork (leaf 0x1131a7) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12222408809)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xba16c2981b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x6604c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x114a27)) (.fork (leaf 0x1a62cc49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622b454831) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642a819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e63ac71863)) (.fork (leaf 0x104a07) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224446889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615429843) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x1c629451883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b839)) (.fork (leaf 0xf616c2981b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2c45782f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda1ac1682b)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc59893)) (.fork (leaf 0xf21642b819) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619c32863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1171b9)) (.fork (leaf 0xfa1742d855) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0x19623c45883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1341680d)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xde1a433827) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x114197) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0xf617c2d84b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12622c41803) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x72064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16a2744a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2444788b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19e334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1a233c668cb)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf21642a819) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x4f01e)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x118a2f)) (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc29833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45282d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xce18c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f22e45b839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12681c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1021842e859) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437831) (leaf 0x131832))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2844e895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b849) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a432829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda19426845)) (.fork (leaf 0x1d22a453889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742d84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19623445883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1942682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x15222414809)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca35462845)) (.fork (leaf 0xee1bc34867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf61742d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ea394628a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac31843) (leaf 0x12589a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2d84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744680d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xf21642a849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da39471865)) (.fork (leaf 0x1021f43685d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be344678cb)) (.fork (leaf 0x1d61bc35863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7)) (.fork (leaf 0x17e2844f88f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe619431843) (leaf 0x124818))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c69857)) (.fork (leaf 0xf61cc31833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2d857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a232463889)) (.fork (leaf 0xde19c31827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22844c889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca334628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc578a7) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1021842f85d) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e23c4580f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c437869) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d63346584b)) (.fork (leaf 0xe21a433849) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da3ac728e3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc778bf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xce19431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x10e1ed)) (.fork (leaf 0x14224446889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22e454889) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc35867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x10f1c5)) (.fork (leaf 0xee1a433827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c634c61883)) (.fork (leaf 0xea1a432845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd219c32863)) (.fork (leaf 0x17e2c45788f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac678cb)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2cc53837)) (.fork (leaf 0xf617c2e85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3446784f)) (.fork (leaf 0xf61ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023045e8b1)) (.fork (leaf 0xd619c31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16625c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1822e45a899)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e821) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea35469895)) (.fork (leaf 0x1021c428831) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1722d41c835)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a869) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1e7528eba868b3c6c0ab8f1c86773ecc19d434396520e6421b4305860a3ef219dc3051f750ce64ff846f16490b5624582d4866f16c45bd85a6866b1ca45e2872a864b1bcc37d8728825f2c743d1812f0f410c8e36e86a4864310e4594431f8b820c760ec85ac862f17042d642d5965a17a416a43159eba13d47af43099f4e174c7d4430783b216ca182cfb702b63ee217fcba7087d0ba633d82e885ef203c406813885bb25e416e42f58e462f4439242e9910e1b8439142e1974610e216fcb2110d2221c370885485bb25dc09c42db886e2ca216cc43b16510b5e25b8b8909710b5659681d905a904d609a8b2685ab16f42d742d3964a0b445c6835085a30d54592411982321dc459542cf8b562cb2166cb2b096612ec04184f102750ad6094855f03390a5617a8294856704a426f42b187fa0fe409d42af891616ca151c5e90b4d0a861d283a7026d04d609a898b138a04f214ac2ed026d0a4e2f4809d046d0a462f580a1046d0a3e5bf8812851725a44b68138851309045b7823c850f24ec5924135964e261c09a898a850b2ca4140828387220e3409b428196520bbc0e7427d872a0e4c09b426986b60d8409d425f9fb23fa20e1c1c31c3109660e18e1684a7070c70a42518386384a127c1c31c2105860b08d2e846b0584696423382c234aa117c1611a5108b60b08d2682cb0594690422982ca347a113c1651a3908960b28d1a8447059468c417982f2340a110c1791a0108760bc8cfe843705e467e421182f233ea106c1bd194108260de8c9e83e706f464e41f1837a326a0f7c17d18fd06a60d48c6e83db06a463641b5836a31820dfc1b518bd05d662881bf02ea310a0f4c1bf187d077e2278b2883a70abc4638b2a839f112421c41cd873604da0e5cb250aba071e164834c838b1cfc3a08b38838738340008e0e836f283c508813880832c8c19480410661064e58e87a7177e1e920c6cc7718f2024635c8091164d05e667b815119f1059668a812b1a2d058e6828b671a0d058669181551a4904063748b208187332c061400b80163374665815f001606ec0de8cdd020232446508cb30016337c65d8cc482bf32945af8ca68203332c6438b591911002e0e18101037a328c0dd8c95036e32140d48c7502c605840b28179031a057c0058fe71fca3012005c00b1825057e0af8c20831b0634615417982f230e20b2c165189105860b08c5882c7064c6334101837a06ec0be81a9036a32dc65c8ca7194232446498c89190231bc63081c502ea058c6208c43187a30c40808c2e838b31446268718838732ec66441bf837e30b409f8c2e837f058c61841bd992e054c64c41bb82fa06dc641417d837606f40be817502c6314c62a8c4d1882310c61e8c3101fe30ba0dec1b518c506ee0d48c70836f06dc0da819318c906de0d48c72836b316c0018c5c835331a40a58c6a832705840be8c5682c305940b08c4682cb05e40b28c3682f306340bc8c28831b06340c98fe51fc6300a0c9c00b182106360af8c1e82fb05840ba8c4482c305940b08c3482cb05e40b28c2682f305e40be8fe31fc230020bec00b181d05e60af8c1c82eb05840b18c3282c305940b08c2482cb05940ba8fe11fbe2ffa0bac00b181905960af8c1a82c70584611816302ca3f747ed8bfa82cb002c604416382be305a0b0c16102c63f7c7ee8bfc82c7002c60541619832057e58b8c1480172c4c603400980122ef4005415d80122eec005415b80122ee4005415980122edc005415780122eb4005400780122e0c0054005800a2d240034155800a2d1c0034153800a2d140034003800a2d0c003400180022d04001415180022cfc001414b80022cf4001413f80022cec001413d96322c5459a413b962e2c4c5994139962a2c64598413796262c5c597413591be001a099c78d000d04c63c58006825f1e24003412d8eaa000a089c6cf000d042e34880068207191c00141018c8a000a07fc643000503f60038641000903ee003863f000903e6003863d000903de003863b000903d60038639000903ce0038637000903be0018635000103b60018633000103ae0018631000103a6001862f0001039e001862d00010396001862b0001038e00486290015038630e800881bf180c00440dd8af2002206dc5750011035e240800881ab11f400440d188f20022067c2df0009032616e8004818f0b6c00240c585b2001205cc2d7000902de16a8004816b0b4c00240b385a20012058c2cf000902be1668004815b0a5400040ab851e0002054c2830011029e09f8004811704f4002408582760012041c1390009020609a800480ff04cc002407d8262001203dc12f000901de096800480eb03e4000407381720012038c0b7000901be05a800480db02cc002406b815e0012034c0ad0009019e055800480cb02a40024063814e0012030c0850001017e041800080bb0204000405980fe000202bc07d0001014603d8000808b01dc002404180e2001201fc06f000900ce0358004806301a4002402f80660002016c031000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xef22dbc13f08890d960a883648b63052c1dc42d7965613cc16b43ab823a0eaa004c00916210c8e0a583228b5f338c39c8ce08a731c2c5e6871082df11340ae85390c16186a0a0c15509e6047c0d58111028105b658e816d16c605ba2d5cb2d0b5e2e9c2d545ad90aa2c8205dc153017516a62d78b2c8b4f169c59643cb87962c9a2d2c001116116865178b2a8b2324d4592458f82ba186a220c441165110fe21f8b28887b10f4594458990ae2c822c2c8531641160e0a986da8b032624593457f80020a5a2bec937164915ee49c8b24896712cc595457982a204121e6c3cd164d0f3e1e78b2687a70f4c59343d187a22c9a043c14b010d0ca61948b22806b04fc01a4327864e2c8a25dc4bb165512c62588b2a896f12dc59544b5896a2caa25cc4b9165515de0aa814082e705cc58e457582da2c7203cc00300f105a60b48b1c8ad305bc58e417182e22c72146c1510eb1001e003828c869f0d3c592456386622c8a197c32f16450cae1958b228ac31e9c58e455b8f422c722aaca351655154e0ae8b0a86af0d5c592434d869a2c922a8cac91659153e0048b108a932b0c596454590b22c822a0ca2b165514fe5658b2c8a672b1c5964531958a2cb2297c5a91659142e0a586a489fb216c59044f790aa2c8210ec851164107ce0048626836b13dc27e8b3682bf08740af8ceb19c2338c39c415f8a1607cc6658cbb197e057c0da439b9da60e6c76a452b90a62c8201bcb2110d200da0b5c16b1639149e2fa812902c5148e05f80bd026d147e0a68123033914766b287d91acd146e24a81368a2f274c4ec8b38890b121462741f383e63352184c3091f59144e1848faa8a1707cc66b418d831a31ea23ac47519151426591803b008a0caa20cc2ef05e60b9420c8a5689f7028c13b823686c73a041b18e8288df052c1c8846e89eb36d44188db689bb3b4c4e38ed4816f2c8c19480b7065513663f081d1027a135e002813a89ab37cc0f78df089a3370c6e28db51b6e36a45c08da08993275459c432d865a2c8a257c88710a112b616484e8895704a427344a98bea026c11b44a794de114a248cb270562121e593838508920f4a21bc43d172610da20ecb2505ca119420e4467953a0edc52b4419953a2c92203cb2b0556174425943e7938626fc59c42a385462cb21ebcb2b054e13c425b435396560aac2dd84b2866f17d411b4209848a08fa0f7cb21111d06f6232846703771b1c391417d866e2cb20bcc419138e2c9a0b2c3531649058e2b68406823304fc3274117822e046458e416187ce3afa0adc3fb07ee2cda061c15b16b60f5c303400b82c6121c0b081650352344c0bc820903de002c0be81bb037a33cc6708cf5194a32ec0618ca719c61bbc63c40c398fe324c0618ca719c6322438a40c39942323c64f8cb5198a030c66c41ef83de32bc65d8cc2841332ec1048cc519b6002c67a44879a6234ea0b1cd4f1a9a121c69e81631a7d121e0d48d0f045208d4110cd311a7106a6110848703e6336c0d48209198d121e67881f319aa332c6778ce316c233820f9c1a91976330a0dac175195506a60ba81ef196105d60f98487092206a40da848502e912460c68c7c890f11d46464485890a312c33f8c4c890b2c94626805b1895120e6ff80071c01120671c80051c7511fe5918e471c920bcc594447d9e1a0ce478743eb964611f41f58b2b1efa2a247bf447d963a3df42a68f7e87d73df41d28f7e86130c247d483eb1f4d0c2659583091f5210947d3430986122cb223dcfc902ba3f2a106cfd100123f4a104c1ef196a083423a81bb192107be104847b031a07ba23dc475191d11e671682cb1c5511de08f81ab034911d664380a5191111ce73d8e8f1d223a047418e75173639aa237c08d010d11a632e87a888ab0004175845488b729cc52c4455853e0a5a229ca5f17de2962227ca6f14b9111636f86550c9d0e061c08b2288773d7427d8f5e87072614593437987060de409d44398bea10bc219c07d0863026c09d442f82420eaa215ced31daa0d544ed8b2688532cb45618bf3159107361cb81cc884b16fc211c3eb165510862d68b2c883f221c391441d964a09a409d804905a510561f480b307dd101e16484de8803281c504813887ff1e8c58e43eb95be170c59643df8e4e044c1ecc73302790f260ea81d7026d020e591833100822cac25d84b30192020c09d43c790da09bc58e43c5816204ea1e1cb53042d0f0658e8147077f2c7408781ab02e10ef6123810f04310eee2e4824b04290ee60eb8086876f23e447d8138876b13c4279813a87672c9c4c58be71319044e39381130e450ec6134832a875f261c59343ad945a2caa1d5c247047d01f611b823d00fa0ea6124813a874f275c4ee813c874b152459142d782220b5a1d1cb2b09e6044425c4395858213c4183c4e916da138a13dc5eb060d01ee03d813a806f2c844068852804b00dc58e802500532c844348394804b00dc58e803f00520094590886904f50c267d38fa906122b8c59343a19642220c4038856873f21a4429439b93a2273409e439596421b844438854871717441e5437396d6068a1a8c35116490dc66b58d8086df36d41268db686db2f1c396436b90b62c821b4c98f164d0d9e2b6835286cb1d8c3ac41599f2205647c943559da60ffc76a427b8252069c13d8b210dc221521a5c3890b55)) (q (ReplayFast.packedGroup 6 0x7046b346ef9b6a20dc6db46e98a3a354c26c46e39d661b7e7638edc82eb32ec0ba46dd9d161b6e72f8e748db335943f18d668daf3d745228f5e8dab35940d98d66881f3b4c2078ed489c7138c5c684e68da73d047a846d19aca1f846b346cf9b1a3652366cdb5107236da1d3ced3074e3b52004ca99001115ee16384de850f2c942bd8be9050d13b627784ec8d970a3409c46c9858e0c1a35dc56b03e51ae67658ee08d6b386c0e98e1c8217156c085856082f305e409d46b19f0e15c47c446ab8c5611f418285df04420cec11a44ed89da2cda21ecb29087a2e5c19046a99b2a36a2353c6af0a151556276855709cd04c61d681310aa91a963968bcf0e4d1a8e39886bf0e511a862e0852e8d3f1b0c28545d590d22172211c5d508451a4e2fa812909f508c64ab8953167108ae115823103390ab634983e883a7074c1568b268d3b08ec5b5823c8d37046409c4699963a15d45b28172863f2cb42f5831e884b2b6c596842503b2108234bc6bd0e621cba34ac247023a0dca349c0a501461c8a348c8b311a21692344c13707921a22252ca13094a2cb2347c1ef014a1c8a346ca050bce05f2345c109024a15e2344c109028615e2343c32b170e0cba342c249013608ea341c6b30e621c32340c147073e2c7233ec1ef0b1119c658e81af007605b21b9c23f16b609020d0c3730341146e5378a628927124c28d466984e209e459b4407965604542a382ab080e2ebc258466790fa21842d64663853a15fa330c2c70afd197e0888170863f0c7c596465b83ca078c09b465983de087232bc1ab035e0ac2329c4a3094204da327cb1d0a8e0454326c16916e205aa325c1ab035e04ea324cb230556151c19443a184de0e82323cb1d007606bc2b44645965a2b6c502853086071bac285430186020c0c09b46439416283409c4641941618fe46a85a483a7074c591463d9dc23b8c1aa8ec71d523aca31dcf3d1ea518e679e8f4e84a33cbc78182508c6f3b64776463588f23b22319ceaf1d9118c67578ec28c5f3a1c74e462d83da39c22edce5b1ce1120e72d8e7688ff120c23f45d39b7637422e6cdbb1bad172e2228da48b8f36446d245c59b2236aa1f5c3eb1b0108461088d5c8b87350c6ae45bf8422355a26ccd431aad135626485db1ddd132624085d31db5120623c85cd1d8911e623c85cb1d6111e612785c71d3d093e11284d51d1108960f684811ce507b623c81ed044a093c711447988f239720f6c48503da17146f4448588f6170c6e9447b88ea16fc6de4475888a13246d34445888a12146c9444587d611ec6c143eb845a11d46b6422d842208b46ac4211844608446a243098fb6072426c41bf9642221c376885082eb05d466881bf088a33a2111c17504460fac669415982b20c222eec5dd061117860ac85e08c5717742f046299eb63db2313cf591ed918967ad8f6a8c473d647b546219e6e3d2a30fcf371e91187677c82588c373b4477346199d9e3b9a30bced11dc918567678ee48c273a9475e46079cfa3a4a302ce7f1d25180e73f8e948c0308cc73341c39bba070a2ffcddf038517f66d98dc68be736cc6e445f19b1236722f7cd8b1b3d002e0058d788bdb002c6bb41758bda05d465645ed99523302106cfc1041908d67df820c84533f047e242219f7e3f120afc15f1ac107a60af8d5e8017057c0058d62835307a46a3415f8bda088411a822902be06a468845ed83d2352a2f2c1e91a9108367e1820c860b3ed418243099f4a0c222f0cfa30611144e7d085128bbf3e7c28941599ef605622eecf7902b10f167bb83c488fb3dd41e243319ee20cc212ccf0b04b1094e7848252868b3c1c1a2847d1e290d161a28f228bb73b5c2e9cec10b9b3ab42e5ce9b0b8f3a1426ace6f090311e472c42339c5208ca117ce27045d089e712822688ff38841124479849e11fc2408e1f08f238ba240c4811c7911fe23f8e4a838737bc0e1421b9bda086a0f8cdeb03e1120e6f381ec849f171412784831bca13546fa44838906380a2e2cdcf0b8736e42dfcda30993363c242cd7f08f735a423acd55045b08446a0422399ce06fa108c44508ea08b41118d0919ca084223acd311a65111666783eb995232f20c6cc3d0319097e61d818c841b097c106847b1f9d08361068fd684bf097c1f5847b1f990fae1068fd482b305647c783eb1f0905660ac8f98878b0f147c683eb1f050f160ac8f9686630cc47c583eb1f010cc60ac8f9484b3096423e8f1884b30d14793425384a611f478b4253868a3c92128c25108fa3c4a128c3451e4108ce119825108f238da128c4811c8908ce23f8e52845f08bc11984791c6908ce2408e42845f11fc7284227844e08bc23c8e32845f1204720422788fe393a112c225044e11e47184227890238fa112c47f1c99070e0e1822509aa37f2112c4831c15086e12c821b09aa37ea10dc4831c1107c612981f109aa37e20f8c4831c0d07b612881ed09aa37da0f6c4831c0907a60f4823302be343411341e99a6234da0dfc1bf045e089410d8d0a837f34c469a418d83e211d40c681ed037e07a4242429780022c8c1988041078a0a5a1dcc3b7027219d42224123829602741dc410582a20534091810488573b4c76a842b099105760ae8b0a895b179c256456f88a6297c2b78b2488d32c743ea846887872c7453787710f4d0ef6123810f0786) (q (ReplayFast.packedGroup 6 0x94435a818d04be1352117c22f0d6a08cc73446a7845e39922d2c22f1cc50d161a2878c84a73bdc129426f84de21dc58e40eb81d61a9a077c0ef141e0edc38985a48e3f1c7c59547738dc21dca346c4a50d190fb62fa809b051201cc1f647cb87322ca2358cb21110e1ac22fccaf90bf21e0232fc65f16391da607a87688edb2ca422e82e5087d1c260a6876c8d5f1b8443e87350e4d1a2e29a83a508a519064bb864086071fe435783028ccf050c34544ab8cce2c821c3c5e909550be617c870885c7128417142ed85da12741c3448d929e0de44ac8722872f3d747af843b0f9500264fb8008819312341cb82c708a902c605880c909c11a1e3438b228b8717942e1481b95f214ca40cc0dd166d205624e849f026d1c2624e870890233bd4129480b876e2c92404c053006920065028adb0a7d12664b584988feb199419447b38ece0a3224cc1b715c21fd43d94497892e126409b461d8c3a187a3ffce571cbd0e061be8381166d1ff611683710da9018e0318067042918ee79c863b1ed2178418287210676177c1e28f651e9a18e23f9cedd0fdb1e3477883448fd7008400c83a9012e1a723eaca3b1ebd0f861f08ebe80df01b4039821480d701ac03782148de71f5437947e9900a200c09c4133826604f23aacf391e823d5c314862b060a1c8419d85df0eaa11f22a9cae90aa50f1e59083c70fcf13dc5ef858487033a041c08e8286fb3a0c740837d16450c3e740830f16451f867408b9b1d0518de31b825082e72c740b98b4b02e11f7e2248b268fbb2c8410e8bd30a891a9e14586a685e70bcc59147db818e04ea3a3cda91b7d11ce23987468753091c1d447d9871e17042d944e789be02d42734393965a17a40ec85aa85c70e4c14e82e30e111f5e592816517160d423e9c4c109860fa2199c29d06651f3633c86ef8caa0462366c6ef0d9a04f23e5c501166d1dd66da87751b6d1f26591832d170a0caa284c0b70a1204ea3e3cee11ece3bd47aa82530f8b1e2c7a247c1970a0f3a3dec6b302791eee2af84de8f73157c27347b7822e15023dac8070f672be456647b18d5a1ebe45c813883a7074c59147a9873e2c820abc15716711e9e38d800302750ec6001840902750b9e59182e70761049609284de81072c8c59582ab01051e4e59087930a8a201c3d2c23f16aa08ea3d1c1ef1102028c11b47a1816604ea3cec27703391e6e14e81368f33023c1e741d19cd63a3472b85da839335946b381c903a204ea1ecc73107b11e5e0b580810ae91e5659182a50ac5046e33d8726820f041c08d8578870f0e1c16386628cff033c09d405b80b619fc59246f58b7a1bd23c9c1ef110208fa39dc11f0356068a391c15502791c4e0e98b228b032c9c38985808d631b8427e41a984be354c58e8d3f0daa06a46ad8d6e8d571ac435545dd8d62177230ec7230c39094639d872304a10cc63588330868b1c8c1a245e584be179223fc6b508fd07b612f86b5031a07b473b42278d6a089a23dc25f031a11ec6eb422f8d6a08ba300c6b50c0107a612f81e88f23097c0d44211831a097c108415f84be057a23cc18d0d6a097c23c8ec2844b097c35a818d044918b60c6825f0d6a18b22e5c25f031a172a23ac25f031a11d2240c18d0d6a097c240424f831a097c35a824f1d3916fe0c6825f0b7d121612f818d09091e3e0c6825f08f637421f5c25f031a0faa116c25f031a08b2111c25f031a088a0bac25f031a05d2222c25f031a11146d545f1801617c22f7c00b0bdd18d612f86b5031a18d2315c6b10c55056635881588bc31ac42f043c58d620f1223ec6b108f9188639d86208c3f1cec30f42538e46094a12cc7231df609623c6c73b1e651e2e39d8f348f131b9437381388f0f1b9437381b6824f049c2bc477390ce1dca3c2cb21037e221c09c86eb04391e0e59382ab08920e141e544af895e2c823c0c129047d1dfe1b78dc28ef729945358b388ed303dc33683de88d32c74234865d0faa1da23bac847108604f23b9c88710b91dc64b8897302711db62af812503391da65eb83fe8ecb36d41338db68807100c2058b368ec30bac17881368ebb2cb44038af90a910c7659685eb063910de21b8b288eb7338c39c8ce08dc72c9c75583550dc51d662fa812904711d5e59088071642220c428471f8c861c7c09c47559ed23d347a84753963a1954438855a8ea33d7438d8f5e8a3b063412f822d06e20fac28e8d528e9f0d741af8b368e9b09a415f83568e9704a40d24749964213dc2a286ed05ed1d1e7368b251d1e3a443a2c3631cea1d0e72a8e5e8e833a2c74683631caa176a39fc3050bbe0cec39042e185c20b6238fcb2b15b617b645c83ac8017097c2f6873d0e3e002a39ec6d51a791cee79484a51e55097e68281171a0d063639d818d0cca097a39dcb1d1646097c01e818c8d6b1ad459147239dfe114477e47219f8e083238fc1a902bd1c7628e8d3e8e372914521813c8cbf06ac32f4367964a0b241b34719859211741f947178e6a1cdc59c47158e621af43964713979a0da2388c13d0cde0f7a386c7310d7a1ca2360c55f0a590c8e36083228e172c9454e867b0b211c26162857e88a31c242288b228e1327ac5934707807200d2382c6c705e91c0639e873b16711bde26f84e70582022c09d46f58bd216ca004caf500111bce3e8813c8de33d447b141c19aca) (ReplayFast.packedGroup 6 0x114416c463f917218fa475c3c50e7d1d0642d823e88133b4c2048ed48e2339b45928e611cea1d022a7c9fb0a9d1c36386871091d303dc38843b19da63b5420783b1074d0c8e3568322826b20b409a48e78212211a463c8b90c8123162fd85e90a7d1ede44387b68ed309a4396c26f10d21c6a07dc0fb01f20f643968bc70e19098e6da82631b6d19b61ec87690cda2f3c39648a7873205f2350cb2d071e1a8235ac1210aed00d608a86b4804b009401a484b9da6101476a4819929e04f23fec637031a1c861aa8ea88e2719e440e45df8bbe0cea06ac329065a035440c46b588462b6c259463b84de1612316c8c5114e32ec665875b0c591326463872084bf231445387fc84a3231c31d42339096229c4628232831b212c45388c50e26094435a818d04be13247764755918e1d5228ec8c5114e1472355c8c70d5518be425862e83db2314453871303d911ee45388c508f5184e4258612868f212c1a34211914e084223cc84b114e23143898478844b229c462822491cb229c462862c8b97229c46285ca88eb229c46284748903212c46288a70e2612022dfc8a70b7d121645388c509091e3e45388c50f1d0fae45388c507d508b6453822c82eb229c0ba4371918a0dc2222c8c5114e11122f8c8c50be1002e462800b1b12367a31ac84b118a229c3898634860b231c182433b918e0cea471c84b1d4123864628d8691bf23146c248db90963a8a30fcb2910562cdc22b8440896f12dc46d861e91bb108c2de853091b7132c342479f807a1e7c0b5436d822a16f425e404386da1ca201ac04300690c861908b5d088115e62bc852291b300e405f48d7822a16f4259470b93f21c2a3dbc6e113f21a8c388424f918a212c45382250c5e2324127473f918e178439f471b963a043c0b98085042d1a3e28181530e3510be0908247085e1a3c11d45a1822e16845fb87b691a729bc52c47bb8bea1eea468c8c5114e16fc1b8873d07d517362e681f0919f194c2d948cd814e04ea235c46b03e5232e0948372919339ac3f08e6c918f3ebc2fb8fb08bdf23146c385ee84cf36bc268426384ce098c09d48c59af6076c6be477f9b4236b43bf48c380760caa460c0e7164a19e414348bd964213dc44348a1965a22842d348bb89762da425b48b784de16b245ac03b06c21f22459c03b05cd22c63e28f54915f176c332c5d308fd00f6332803d1639202e3a7835680ff01fc05383728e8f0ea409d808f04310fc61f88b5b07e515a66c6836f1b2a1d1a088c64b022215a2143c80b050d13ee2f584fa8fbf0e744b587df087d22b608681049157229c665875b045922a61d482408447088c453cca50202329a2b0cd971b521582452c5a51cf1228e09b80a107d122865d88420913f1fdc3fc813884bb09a412e874e8447088c3ad47b1964e16043d883b2824b194c164812487af2cac15383d716d212ea415c44710551c8e20489d70e45227659088670a55226e59087fb0a55226674083791d05225e0f88dbf1ba91236740848d1d052256042813a912700e409b488f8dc61fb2036c3cb00da0f4a0f8c71303e108ce389823288ff1c4c23f421b8e26086a2ffc7130bfd070e38981c2844b1c4c112462d8e2618b2127c713049d222e56787168e471c8c09d470f8e1e2c8a15cc2b90afd21fe54e8a6290f314d429640bf817e013401a4877859212b403f84de90e7016402f823689d704a4275406180b201841f4487187e601a41f4486d88920e1422144739cf611ca435ca090f651c867598ecd0c361874311862b060a1c8419d85df08fa3d9c7aa87c510223b8431e84dd1d7d1b3e6e184d109ea1b3a430ca09094d140e281850502750e961d28a17094a12ca42fcd650fca359a3d3ce8112b23a0a2b0c36f1b7d04ce28287a68217042c099856090bb16e42c74135826a2c9a3dec00502791e9e28187a6826b1ef409a482d964e27044164365941a0d923ddc1290f75216e1258245166d216612381210f49215e2ae856e82cb2c941ab8b4f02c92156592856d00aa0d32286c5710a1a297a429c56d1085214621185bb0aa11c3e1d2854d165629bc58e46838e1e2efc341484f814611841f447139bc609bc6f0415f8e26057c4268d5a82bf057c6b9484d9aca359c6a98b7690973a641ce8e968d97190c3654103964600f4081832d0a9a14f452c484988462b6c1e7484783aa127c0934845940a2caa15dc2bb0afd210e2f482b290831bac3768138835b06c40d68b3680df281417b8acc80d71ab4285406382760ea4047806b00de018c05d483f82c615b41648baf09c120f6591844905560102414cb29070a1174414483b9a7e170c58e8d6f0da920e60ef8b2290532ca41728828906f220c370885c906b1b8442e48339dba3b7c26e8ebf0c6120c654e8a628fa32c743e8876b0ac1207608c881c905f21fc39a872c873b0e74594482d917e16023e6c3b70f9919de33b8675069920ae2268b3690531124220470f8d661cc4387482593f21c12410c21716a6086240fc08f02750f4659383d116a60f4a40ec03d164517f6441821c8be717f42f98db51b6e36b45c08da08f1b2cb42988be10a7d1e2e37586ed036d188608085848c3f2cac25b817102d600fc1da425984b21882113c2590c3d07c60f8822683d307a46b9471382be35d2310c78b0c4113563c58f46868b0d1476c8ef28467)))) (q (q (ReplayFast.packedGroup 6 0x22f62a28bd50b09145e28b8582914f3a34471485d8dc2220c06a48198dc22412402c8810fb91f8626b8dbe8fb7354c36a824e8f4f1f6c1f9478b96520e143bac449087d144e164890a8677056419883050a2608a419d820c8d13115c59b44bb965612ec5b284b48bdf21f42c4450390ce1e242c244fb908217f226bc4f51b4112de25b847e84af32ec69f8b1d19961d6c12f42559b6a36dc3ba825704aa135a269c4d51ea9132e1db8948896f1c8c2e944b19cae2c8c5928e6d06c62402206ce811d061e9c40c44059a7e2c746a986d51009074647187e103a10fc673a8936874b252452d870f127d09c61b78dbe84133b4c76a8405081a2cda0e4cb2d0bce229a0a5c38502b60fca06dc2710411030e6ec821a806b2c8c59481c91656032458e811501b6134c01a80c3165a2c842b88a5714b612945088a0f0f160e9445d84cb02962cb444188070439052e0a581db0d0a0ed401d84b10312193c0fb8372829722ec2658b2b163a18ec1f8856d028a193c3448b25007a052a258c8bb1656134c2658685076a19c20a5c14b1211072601a8571129105ee7ae85031ebd00d658e80db1652030c5968b2116461b840bd8b2b019207242b68b2511f223ec17b80350c7612940db88bb0296132c1f8842f828a1a221f8cb1d16560454269816b096e00e41e441c9965a220c40387dc82f72c840618b2d0c8a203c40683b7164a15b201acb2b022a2cb429888dd006a12fc25840c3963a036c2b8893f0186252206ac7ef10ce1622061c56d164a15ac5b685570bce036c5908b23163a0bcc47c88fb16520e6406a84570a160764356892310b60284465817b0cd216d406184bf0cc21a240c4889a81ab2c8c59080db163a0bcc2b68b2516520e6447d88f90ad62db42ab85e70392062428581d907e2232c104803b0082092c22680d48393395c69f879102be17bc4708b1d01b60bcc2b68b25165232ec111883b11be366c2f98b231642372c0e1860107323ba447d88f91cd615ac36a8b6d0aae179c75f8f6f0ce207243f487dd110507266d0877f06de076427d8dd90d0a1054455821b06da028437083710b4a3ce42b08e791baa180c0f88e5f08e639d446d861303922db40ec85e7163a066c0c0842f095e08fc0b6817105ee07f401c84c88393354c48885d308fe07444718eb91d96186c31e861d10221f141f8817b0cb205b417b80390ca60722356c609089a2172285c7e911061f721f8cb23087208fc10482c104960fc441580c7065d1326329839286db122c1da836c86472204191442f84de22f2191c7e90fb9036e5918b1d0ae2036c4228b2c8607216421740db8e1e15c452d81d90ae22c843878b1d1646151c595894d11f6253c35686e51dd20bcc69f879102be17bc4708cbb044620ec46f8d9b0be62ca41cc85e70a96036c72b8f6f06061c3c2b884a514bd0c0e1918da10efe0dbc2ff86010ada2db436a856b0d2639ac4558dcb06e237642b0821b1baa16940f88e791cbe180c2398e7511b6184c49180a50606142c6c6880f0b8e3e741a585d31d5211fc75b81d111c63d34264495188c210fa491c9230476115c42d41c99cae2c8c75f8f9d06961d5475487ed1d661c8476381c91db90c8e387854716560c8c4a7c40114bd2536592856c8fb721c402287da929735bc46f494994b62fdc52b49478802297a422c70f0a8e211452f49458ec21982451c1cd1145250e1ad879489a7134c26388ba89933ce475f8ecb0c3618745958eb30c7a3b1c4088f3909921f147ae8f5f0dae1d54282894187621fca49fcb2b0916235a49ec109024d24ee30e88111dba1f143f68754869717041a543098612359a49cc54706d924de74588e286eb0dd442d480589b20dc22cdc1dd03c204da161c1dd0b360b0a179c2f316510c8e402832284732de411c493588c2148c21b4931900e1f72497c21316c60852496c3711b2d105634e84150751248e591869d07de0914125892310b524ae415832e9253332c3ad8444924720ac06b832e8e470dc42e34431856210c235eced31daa103c39140fb8d7a03ea48fc331115f144c19d462f915e18ba0e4cd3f163a3b4c76a840f081227740e489110ba611fc2ed848d0c5d24767308e748e472774391491b8b8e199248bce8b11c63aca388c71111c5226e01c816c8d9b219c44d400584c60014366491591021f72487c7c51f3a243a218c3f307de0af421849139baa07c2044c089010d19fe1f988710cfd244665d8ccb0eb6172a487cf551ece15fe23e873e865f0cbc59142c383c2165c09b82c30afd17662ec80df07e524362ec85b50841242e438826890bb09b442e46dd8dba238a197c56316960cba259cb2b0b7a04542a3849709651216242847e85c30b8459448339eba1a3c7af47a383de22043d18b79014608e2390ceb51d8e20cc3908edc9213210409c86750231241e4208905910e12bc5ed84f691cb2394127862f12070d8c72a48d791ae2caa480c5db0c5d23fe4fc86c70e5106360c684811d7e137431b48fd8d2a10ca47bc097027523d674082311d0514e632e87330a7123ce4788138906f201c41b48f1827e0ee23e8cb1d14de1f4245dc8bb16551f3607287cc91df0f6429c406b900a01aa3bec1db0b091b767368b251646395c1b186dc8d8b1df4435406b8d8a01aa386c33908c21c32189c31302d923b633c811885b3) (q (ReplayFast.packedGroup 6 0x98409d466784ee1e020eec1dd0ccd13ce279873d12951f5e2f388768fab1f547ae44fd83b613f22e5ceb51e721c8476387ed1dc6204411385ca88d7178c23547818bd204a411b46e98bd21e022a0c865113e1612279c5c312961ba446f41bb910606ea007c5e7001d138e08f84f309c5094e75f87210c7a1fb412988e2821710cc02583610fad03f659580f901fa1dac08585409007053409b444388ba110a3feca050f691ece3fd88650f4d0a3e57687670f661adc433812b051e08fa3d3c58517aa15123d2cdbf0435125e24b8b2a8ef306ac3d3475f928a04da3aac4a514ad079e0f381fd059d035637080d48e0f2af452b46b19d1e184a27ac66509ea097223cc4790ff91aae596848b0bce0b3a350c8d50e150fc65928e6d06c60fc212bc28304ad12f60448136845314dc08a85d109790836114820c89af103c31b41f18b9a135c0f840f781ea03da31fcedd04a5175e3908252820b042408242358d4e39e20a4c14911cd00d62af80348443088411a431787120c5a268c6a1176601ba1d2cbb30a5d0cf6503863e8663219c358431f82ea1362151ce8f11c109c61c7825788920c820cac3990bad034615082a280df0e3c18b4035806a2c740688b2100de2c942b6406f95b628143da81d916462ca42a581950bd215c44a482f311f60bdc03785570ad62db406d82570bf207bc3ee42579646092c1ba892a832b23e446340d19642395c69f879102be002c65d82230b860cc445588df1b3617cc12b8d971b5e13443008b29006a13742b88f6f01a22c7435584a51766122c25f8f4d1e723d742b68b251cd63ba413881d90b6a0652138cd530daa24a4138821b0b4a39e4301831f13f21b841d288830d8e0cf441288ff124a1cd439b8a5f0ef6270c383431f9b420dbc48885cd1cbe11cc73a8613063e229c2ed8dcb0cc91aae59480d103910c7e7ce893d0c2e187431186ab1ece3d543e288111dc23b347598399063e3aa2383caf3137906564fc82e9014a066c0ca82368c5b2824401875f0ef20a322ebc5e70b4d16d633d889110490cc659483310942128c59180d1163a0c441508934866303440e48b2881a3146406841599e863d447b4847d02b208a410688af06623d8c7b283150a9f3ce431c43939b1a36542e2827086f73b34770433d95fa153a19dcf6306750a4e24585bd072509766c6847506de19920cbc1e5032d096e3f7891481c317041c940dd8bae16d42d540d181a22c8406e8b1d10ce04042b885850fee1fe407083b707490386592856c81bb395c0688dcb1a7e1e440af800b1b1a36642f9830516420404591803509ba15c47b780e1163a0e941798b290c12109c774832f01ba096c6d085e903b20dbc6d68dc30186169412e88fb11f20cf47358e790c060dec12e825b03b217a459080350c5a2c742b883a505e603445948427065e096c0ec85e90c122c8c07080dd16da21ac14987a48c5b27e417480a516da066c11b437b9aa62db436a8d5b129615a44898e5f08e639d430983750d3a1e9411f80a5199607bc32c89f90eb60bdc17a8f9d0eaa246479c8cbb0c5a3a0c12788a71d6a24f476686350c2e3b8449d437590b60a4e1bd837484bb2c942b6425b8ae22c741d28b2104b623ec47c850a84b72c942b6418984ba096c3a740d196422c740c480d0832f09dc14941898ae2062443383a511f623e444f88bc83132c942b640d1902e2ca45908b1d106e17a45b681d901b6155c5d38609164615c407083a505e623ec47c80d110b62cdc34e823f0b6a07bc0c481970dc21f7427b870705ee09bc1c9821500a2194a435cb6d0336155c3a040d19646111c21f80d1065d20de592856c902f2c842b88b1d102e0e9447d88f90a15205e592856c90271d9c43587dd102e204a035c6e500d51d5624589390b7a131c2d54309861235922bfcf6702673d740998f5e868713543aa8f55062a3d9c314857e83bf2ca422e8342824b077c594400f8026003c09245ff90d220da117c5ff045d070e0e1822e8c0317fc300430583861802114c3050451088618282208c27236c309493d91b63ae2470c8db1d6d07a60f488e082bf057c470421b9bb6086a46fcd7111bd24d649a8b2889f713ec590432386462c82486c50b1641241e4838b208127024c59441cf839e2ca240cc819164123060ea893c916b2434596434b86962cb206ac0d5164118fe4b4863e8f9b039c3e6485d916a2c8a385c70b16491e7e2a6879e81cb039446047f187fa17d41c2845d01360b241fa40eb81ca03aa077c0ed01dd1b0624481470a6e1b02356c85d1641152e2a586ac8d8b1fc4362432186422ca22d0c5a116551436387850c8e431c8437145cb8f8a1d5223fc5cb08fd24fe2de852e86230bc41884923811a048a485c3991269078e0f181e50ec1024e1cc89508113024c044455393d2154a46cc1450f1f050c09b43138f1e11fa188c14511b102ee04780ba83f307640fc823e85ff08dc033823e85b30c4418941df83be0bfc16c47e191021fbc10e47759b7e1732336cb29071e1dd223dc7e10ac10dd61ba83a881ef03dc33641cf871e073a0f8c47b03e124161de85c100c5235e2f588fc8b071afc2c14497892e235a2e9c3710b89172e2e5836f0ba5238e3e28f411eaa3d447b38f6308fa0cea36fc6df04a509d613a8006835306a446f483b9076237a46ec4570cd1) (ReplayFast.packedGroup 6 0x14845a9804f042e3dbc177844900ea01dc291829b053a018c020404f84ee023c5a98217009e04047b782ef08920904065819d020e03940a880370a461c6c1bf407d8776085410c88c7101a0bdc03e8f6f05de03641db810108921f3433c869b163a00f4084851f065101f6592807d164a3dbc03a82f90a4501f603e8273019a15e203ecb2504820304065809706a21d3c0408268804b1f7c19c8465164a248c0128f6f05de2c9c2248249048e0dd403e8f6f05de2c9c2248151078621a45378763017e00f40d0855a817f3dbc1778449066602fa1e1cb27163a06843e4407d8f1200fa012c0d3153a031c03e8a051642054440680250fba231c10b8063022e043c396828d0f5a0f0a03ec1390f120edc09f86790f9a21fc08c8591163a1e7c165810900f906865938039007604dc1d4829d0cc602cc1e8403f82720edc01f805b0c42046201fc0c7065604ec01e803f023219e40d04621807a0caa2bcc74f06a1020604080068a3f0a74291437f853a0a5a072ca9d02721f3433c80e50e360de4498410782023dbc17c852302a2230409c87cd1639013e05e8f6f05de2c940278107164a040459081ef019a16b43b48350820f0904065837f083a0d340838522809f2c9403a807704d2013a06cc2771006032c14440d38a3e3dba022c97912ee2ca47b782ef073a25ac59384490642163c0228b2901a61f7c06580cd0511011606c826f1ede2c8429485190a2214841778b27089218842168101101a0bdc3cd87cd076e19e40638931163a1c4c194816d053a01142bc479b9ede0bbc1bf88470a45036623087de804b0104012879a81a70364069828892630cac1a8803d076e1a6a063cb27054a1e5406383d0820b09bc4bc897716523dbc177839d12d62c9c2248321164214a428c85110a42163c5fa827712622c847b78b2708922d742328123020a054440688c707960a7409b804d10050416592812304ee2c845938f6f02720edc3c4813f0f1a041409b829d079607dc28f49318fbe2154310878d101a0bdc498805b008e032c02a8b25076e046401e8655016e05b40bb88a89263200c7b7451f84ee200c0698288820b147c082805b163a195408c42fb85f62c922fecb21100e04042fe479992622c822c7cb21100e1f74441449d8c16163a180c301026e127414d42bb811e084a14dc29b0575106e59385c908361e6217cc29d05f1035606a8b20927f076406d49359642219c44f87a680630694018819c924b13dc5ed821c91a72dc40cf4855820210fa1e7c08f07fa0f3a3aec75d16590d3e592856d00aa0d3c42a483b940a234a279c4f3107511a658e886908d11d7640d8bf90eb9095e12b8b2892373e6c1a141cb964a11740e548ef811e24ba463c4230b821542459c9cb139e2ce2457c61116511eee15a81a500621bda1bfcb250aba0b141a6437789ba3aaa15fc2bf02750b3614c82ba856f2cac09d82a70599094e311825282cb3b7c3f6407d8cc604da027c16506a20124027813b056e04da03dc7bb079602e409d801900d201f2022c04500f50dd6123824906ea0ddc1bf813a90e32c8c29e8019003622ca121c12904ee090a3e0c1ab023a0692183c4e7027506be0d581af0c960b04183454f828e159c2a743e790f622241f342cf84d6085a0c0c2cf165905fe0c0817f06990d3e5c8834e80cb01c403283ee8f772c9c3e083cc89e717946a98d5b09e51b3e6ca877f1b5e1b3a3c6c26f03b6161235ac05b0cf6072a16dc10105b5017609d83a90d69016602c805d05b519fe1db890888f7117416488708153016c33d80a8860f19fc183436586ca22ba222c2230bca356c4a58d97088a11ec1b8473f858e12743dd46f188fa1cfa297cb2d0b7a122c29745cd9eba3d7c36b850507610c4e1e483a911dd07c623a81f084fb368418940bf826e0c0405f41c18926231a043c00d04fa023404341b99aca359c0e081b882d72c74137811502d5153e0d7804b034108966c68da106de08921c9cd8d1b420dbc48d43439e9a0d0a1b8c2230bca356c4a584d906e20e4c6c6847506de173220ec0190036007420e44e9878a1bc42a78f64893f127c17d8b28859f17a416742bf876a0afc2744643965a2b6c321410b8d2a239c085433782520cda24fc49f0912149a2eac8870ba9190e3218530815302a40ce449f965211744928b2d16562b6c29384a5126a14fc3c685fb0a62076c59185670592127c24e812910ca1a1434a823704d202841ac8053026d24d629386e1124a2cb4591839d12d620d449a88650d2a11742b382c9093e12742fa88a30a2624ee0298358906b220c4038834926b076c3d4492b85ee14c2494c0a10f01239e1ad88e6924b126c29345539506154a48ac1db0b0906261ad83610311244615f835b06b123be04a869c831309840c448e7857a0d5a471c6f30f9d236e0148d528ea7166c49f412f8dc221a409788da820f041c15f813a83471d4c09c40a98152068a46dc86911dd22b60ea88ac8e4b1cac5ea8724918f04dc1e488ac915f21a440b483590d220d240dcb2d100e206a43bc1290f7121ae132813700a60ad240bc7890b0906e60dc813a818b031440b486583de079241bc04b06a1205e05784e09003200459641e590d21b842d64187827609a40258358830707940c181870521200e13b82b48de33d3418a86f084cb053c401426184ca))) (q (ReplayFast.packedGroup 6 0x2cb424d861103910bee59182ef10790be62af874a807b00f459141cb85f6072a15dc5d10575097e28e825f16390b4658e80390f2d07a60f48d6502be1e4469f8d3d16ea359a085c10b16490a3e3fb828e8573005418941f183e20dc2097c12f16390ace0e6875e8553076437a429b87d6111214cc80516410a4e3a98b2c81fb03f458e428992162ca2060caf901810a063fd877284e70f3c593408783c2021a0b5c86902d509c64738b2484b71ecc59042518dc217520f2c1e5164109061988b2080df01bc596422989a22cb2112c317165906560ca8b2c843709c459442198fc22c8210bc25b1641037606e8b2c81c3038459642158a7a2112107cb2d0aa22fd42984207924a2c820fac495115907063f38b20835721d42a941a18f4e2c820bcc293165901ae4b6806a81030204769414b8d12052a00ec01d003206e20b7cb210ff6219c3d3416183de220c11b4155964e0a941fc83d0828315c42fa82b280bf17d41ca403386ae00cc1a6405780ae017c4974117964600ec08b412b8c9a2c7208bc3610d0d04260aa839a820b0414592410795aa222a082c51305920d5a072c57114bd036613480ca81a724ac59640cd834a00c444a40cb964a0b445a88356818f0a6415c40c18bf604a443940bf9642221c17b87dc81672c843fd889c812b3d8c7cd88ea810722240044025804a2c8a03ec7e507fd01de15484ba80eb07bc3a44049848e06ac2bb4045848e0502020c48902760ed41548228804b163c774896b12f225dc0128049008201d409c8077008a07bc59086ed0e9208745608f9b00fa332c0ba85e502be13cc6cd877f1b96030c6d081ef164204e437689250ad2244c353821d03b61d24137800b0be608bc6a98eab1ede0d8c2a78605068e32ec3ad88d10726398423988e1010627e433a80b30cfd020e736836306de2c9c1de8d8d1642372c36a8f391b423aac65d875b10ca234469f839311ca1c447598ecd0c66186c771861d10221f141588ed31dba1fb47a08f570c52395c041825080fb2c944fc86750cfe1bf43934045808201dc4bb897900ea0094665858f009201144b5839d19762c840ba85e502be13cc6cd877f001617cc6d0875b1aa623442b0821b045e04e45948b271d5601f43fd88670f4d01f603e867f1ede051c59285670f82153c1778b270892025414e82b107a102567b78147164a159c3e0854f0a7a04fc1e480c7075204ec0a48289012a21aa059c6fd0e4d020e240863681033b54207817880fb0dbc6c6875b0daa3dbc0a3853d027e3ce459482ef08923684774803d0caa194469f8e57065202dc2d2829d06e20f24338816d090a397c1d488330c96120c2398e7b081e023c4708603125e0d1c2e086171f3618746e58225049e229c7598ecd0c663b8476e88110fda1f147a086251eae094431b8129051218c40b0823e80ef2c744bb897912d62c9c03a8139027e3dbc1dc8b2510521484293407592ee25ac1ce8bf512f2011403a80e7008228145948b2708923dbc5908037101a2c7449a87a70cb21a0429e826f118e19c41df816f09220a9414e806302760ea40ec83c9011e106c10785510072212408b816d08261b2c0d6812b0aca183c0ce802b050101d63708b20808301045908887101a1f72020cf6f008214f458e8028808325dc483804080d30f6409e86bf0e550106020897712f204e44b58b2716421bb444387850b5a076c13783bd00522c72020c96b073a2ca459384491ede0bbc063897712f204e409f8049008a00942c78bf500820a741e4806900ea0a740e98b291ede1124211807710e200a458e4077827e0f243398a051ede2c8437688870b5a09bc3a38117075a293c08c86fd0d4901d659086ed110e16b4137806310e200a458e406992ee25e409c8025164a27e447d870b135a013c590404196522c9c2248f6f05de031c09c80410ac60ca41e8813b01ae00f420d806d00d201d41af85cf0752281446381db0cd20a2203acb2511f62424590404f8ce61bb420f404992d60e745948049027e2c9c1558f6f089217441e883cb011a124c0e08f6f05de0f6c331404992d601145fa839d12ee0b747b78a0516520bbc5938449164e0aac7b7853516420bdc3708851006e1e9c34083cb07a601b458e816b04de023401d803903820f0424987a10cc50116590897712d62c9c59582ab1ede14d459482ef08920e7437080450ba2148429283cb05020234249813f004e0b7417b803702d61612012cb291ede0bbc1ce896b164e11241908b210a2214843088bf5008a281401287fb15ba1542022cb2716560aac2e8806d010500fe58e88690fea156a012cb291ede0bbc1ce896b164e11241908521004a2ca47b782ef073a25ac5938449064214a42c7803f03ea023c10381eb008a034c06c87de807f2ca42308a05020a09bc5948f6f05de0e744b58b2708922c8442a85ad110d00960128b2903aa00fc4b5839d16522c9c224829d0cc60f6c1e8403f8a4611843ef4025940a25e44bb8b291ede0bbc1ce896b164e11241908b210a52146428885210c16183c2c78bf5004a3dbc29485190a221484305860f05de2c9c224842d0202013c124824706ea012401f8151006e148c58e829d0cc60ccc01d83d101660ea2024cb2506a201241d48794809f10b45028f6f164214a428c85110c16183c177807d085a3dbc29485190a22) (q (ReplayFast.packedGroup 6 0xaa605083d085370e4c592427b80320ae20f8c29b03e107ce23881f283ab153c596410d83aa0432129c943164507a61c482ae83c70e6459440ed81da0eb20e1c48b0551021e05e8086830b004420b40d59aa607a40d480d51b96070c06181850d5906c659282e5038d06862f981a0835f030c0e141a18aa2070a0c2cd9b0efd054647d8150830705d42f24171940a129a0a8c6750b6d01ce6d0836f00e50506094883e81ab002c6cd85f2819b2c84033c88301a9009e56089711642009c420806703de087205ac0b1018a0c9a033c0270ee204fc0338973076e25c456084fb015e02d432d873f02821c1a05ac0270ee204fc4b88973158213ec0df80af00ce0edc2f384f512521e041e887070ae205043c780b4815f168c4948652804f2c84033896b0bce163c27a8abd15822ca41ce8151019a009c2cc85a30936114c3878b23015e033456081ef043902be10e81a1110609bc49488cb03c60d34329814500720b442ba8447089a06c442d845f0d75009e03384f5157a009c38784530a7a2c8a013c0cd02a2179c59084f51582061410e8b71028a07bc44188870252060c594802716422b04066821d11060e7405781ef08be115c2ab81708307067c2bd8182830b2c84594802708be115c05780cd15820e740c28557043a220c0f78170830b179c0948659043a139c441888703b20ee20b8c1d904f616e442d88ca804f02bc066896b0b1e13d4560839d164610dc2fe8659025210dc0a885e7165221cc0f184410c7609ec0ec8685047e06bc0fe812b02e20c6401385a9085d060e0c18136815f03340738b2112e225ac2f38f4d0b1e34fc3c8815f001613d45608ee916523afc1ce859f115e1834304821d1b96160c7b781ef1106354c0d488cb1b421a4c36a8d9b0a4e04a466585f30efe39ac0ba80c307b608bc48986a70a8202bc0668b2916422b0410e88830252167c0f787811196182430685e708ae0f8c26f855710b502be5918e57015e397c223844908e639d465d8ea90c261d6c1e7847f11c236341b7893f10b607441e18ecb072e155431e861b1e720612057c59f11962ca40a885e71646162421f83ab015d06161138252819b1b84590406792d62c842c784f5157a2b041ce8b291646152c592845d05ca1f740f788830bd6076434a83210216019c066850d0ae60af4219867100760cac22e8447021615640c28740815f2c8c2a585eb0c1a10b41ba832b0ac600ec05784328b53194c33041e383c616222c7cac1164221a40d0458992521d8213ec47504f913d627a8b210dc113d658e8ac10f51021e1c889228027004c04344db91021e6213fc7eb083d09f627a827c83e709fc2f1860d03e50556593838502a902e62b68129017209dc02a88d287e32c84370875683a30fc40e88936817709241fe80ba897b1cfc26d41cd839a12f20c0cb2d0b7a122c0ec818086c324dc45388c90bb50c861ad83610641042613c8108817301542b680b8863715b40e3431986320c6c09542c5858a214a259cb21093d127659685bd0d55105e5958015082d078659581e10b36105e14f84b287172c9c046838a8823105c20881ac8897173c136844b093914b617786110a5908e632882388b072c8440684ae8af3040410e45698ae2157c4a4419d91a606722b3ce6d164a150430389030b49159659681d90d25071e592845d038d156e507855a8ac32c9433f83b70d41156e0db8a1111e1149633d85248aa7281422945518d9e030a235cb2508ba042a11ec80d164104262b9846a80cf026c033823c8103042404040b5870e210c05a83b886e30dc476941dd894607722a7c5bd091616a22a0c6030c0a232473c44d984461362298c6c70a4b27e4397451f8c12183459b43f38732213a05cc1290f3902be05780b907e514766ad894a8997372c06141a580621bdc0d24219964208643628a9d0dd6132a26dc149026d0f5e1eb83a887db2c844418588801f15b4007434d8952136c1f640739b5a370a017cb250592179c030802e80cf019c03983ee805f128c329802f00560d32138c45d04e1144624689368a1336341b7848489e703cc07a88e881b3354c58e8d3f01b110c642e843089db055447e44d18e4e1cac05281608977033c0c34495853a0aca1dcc12900621ba43c080670771124e59183bd0a7a21c44a1813a888b1bfc37c83b2884315b40ce40d181a22cb220fcb2504d215b441b839287d71acc1f5441b805e11021b9c73713e61ca2152c2a5065d0dc64598ed481b31b541b840cd964a0b9406c40ad819a0dca017c0ad005e04da209cb1d0a8e2c7432f8657056200ec34c42af8b760aba202c9790d3d0ffe155848687d71cc44e28582824f11743868b24821b0434093434390221fb412c8342873f0e7c59043db89e62c842b485610a8210121e8c1290abe1cfc04d82650f750b4658e8b2300720b442848574809b053c0268802837727e40dd42af8bce0aba1e7cb2110ce227c2c24141858e05021e1ce57049d0efe595848b09da12e21cdc39b000602021ddc81716410ee6066811f02750eb659689710c850e9659685bb091606021cac0a50d8e08ea1c9c74d027508e63358118846f08e411b437f8fda0d5476e40bb813602ea19ec8f906790cce59683a5084101de595848b00ed0cc6164846d07e901de595813b076a01da190c1d911ad0c5e2fa88a28627) (ReplayFast.packedGroup 6 0x3d9c2f8c47d0ab10d1676e83448bd718e47b244d589aa18922f0c4d51ead177e3e286248bb33b3477145bb9d9618622d4cecb1dc5002e00585f28b473e6c31545759f3617822accf9b0bbd14ee7ce862a8a233e742f043d79f3a177a157c3d71655005e00b82ae85532d6c15440eb8ff203aa1ffc3ff164d09ee17285a8801b003413d44f58dce1bba1c6c38d0b750f6e1ed8b2a89b715d4590448f89b62c8212fc2bd04bd112e29d844a821b123c08640ed81d203b215ec22305790e0e44186e1070513c63c3868a802b0bc400a42bf8ada0afa0c1c183129511b60f7846c89d713fc3a7446f868e185a226c5111d650b1625082c4882f016c0ce43f389020d5431b41578faa168c0ab8396832f04a40cb43e38ca60b1409b435b910a0022088cb23163a151c1ad8110870719bc399853081d71b9407542a596461124152434d8096178c0f782068583014c2f140ad869a02b2088c11102750ad624485f5058213c427541c58faa168c0e285f0833f10ec104863681af016c33d82b480cf1b8403387fb10ce1612067c27709e9019e594831300cd022e45f838280cf20640b78b2d0bce019c164856d001e149c09484a109ca2c8c594845d073211ec38c82e5062e17640678343030e014c27c808b033e0d6406b8668873b1b6442f85fa863f3afc18f4343965211343048440863f18f40d48eca84333afc30c86151d960d54754841083530e742ac83b881ab1f542d18b3880cf05bc5968b250f96019c0a886e1079e03540b7818081ab2cac50384a680cf2c8c10c8b2706aa3aac5948d3f0f222c7436a8dcb1cd605bc7ce8b2d1ede3afc40c80670eb6354c0d480d51b42105c1f9831f0186332c1c985fd068e3b2c30a8ee1197611fc0e886e31dd20d0a10ccb231a7e32ec111846f16562ca458e86d51b9605bc5968e6b164a3e747b7881900ce1d6c10c8d5301aa36841f980c3063e332c1c9823508fe39842bd8ee91d7e398473a81d107723b2c30c8f4d07c6395a18fcb1d0daa34fc18f43f386220fca223ca9d12910f8e79c861d1cbe39d475f81d107723b2c1f18f391656180c07a8833088d08663c8822306321dfc13382191aa617aa18fc1e303b20c7c3498cca88df05bc0bc8b28813f02f404f4015802a11ba2e7cb2d073203242cd849c888f1af42e743f3814617d422382c707e507467308e7503a106c6592856d0361103616084f109c1008e01180210b1103d607980f50819180e00c801b0b1117f672b84108bf71ef40dc458f8b1e1fb22f8cf5d1ebe1f543a88a410e0117be48c892112910a363b3828c8a5b157c24d852c8347068c6d445eb89b224b2296c1470a59130e02d85710f8606720a5c4c302950a8618882a086370c6c59245cb8ba6171a1b3c3611d65078e6d085ca83470af439e892c810b016c0f787bf0bd6076c3fd80850e120ad40a78b29165a126c30880d0810b17ac3fd8b2d03b6078c09481ef0ff21fdc3df805b164602140d1849d165502162f587ef0252076c0f784a90ff62cb437487bf00b62c942b6819f010a09a41b382e51651068e1db81a30ad2067212bc257164d0f4e37386e50801095e22483d2802b005c00a876104ad138e49b83b8857f138c15f45bb85d6198a0d1cb1d14de1dbc2538861140e068a208ce5f0ac50f4e59382ab0b760f4c03684108b9724b42e545eb90ce22f22f2cb25028317d40a045e3825215b40ce45638656158a2e7c6230b9d176e5498a6914b511b644182fe87a72c9c15585bb07a50d3e59282c908da0d3a1e5cb27055616ec1e544c989922cb2219c5f7075610ca287c4a50a1e1c3c229411b910e046a29bcb2b076a14da214c429004e2b3225bcda106de12da1cdc39b1e81175615187450785173e3e386f08b9736a42e3c36f112d12d66c684b48b8b074459142b185620e141fa446f965a166c114424196421fec120409f813e11ba1d7c45108920eba2e1ce61090516de0aa813a89cb13845d984e48b5f0b443ad44eb8abe13aa2d4c56d00aa119448845a791ee22a21efc6e107bd0dae1b58b208a9f332c2d7854e8b4b2c740a3853d0ce1168e7ae8a411ebd14b629e852c8b1f3afc390440d881a2c8c1b18b248b132264591457b8d6215641d645758dc2218c2f7410b964a11742b681c70332042a239c473165115ce12488ee8ac70a8c1e18559919239d21adcb2306b60a9c19645518bea05022a7c92d0e3a0af22a0c571153a09dc094804703390f5e12483b507ad14de5958489117513ee4348b1d0a6e05aa27ac0a30d262de43ac43a383b607bc10e42238446252c46f884d09b10ade1d182b68823104432544b983de1ba2227c8a10b4e2cac252844e896b174c1b7889687371fb41cd8edc892b332c3ad85be88e71174172878a88e31c8c39e82d084e32c941728270888f196c333436b90d20daa217cb2d0bce0d2a20bc3190efd0f8e48085ca87b712e45c384b487a336841b78da90f4905d60ba894b11be213418f4211857a24b436a8d3c834317c40d041af80160c642f9877f035d060e0c1821087873a4447043b99d2224f21d6ce910c250e76747893c87271a9c2a0432b8d4e39ea193c5a50a810c866e0891282bf057c6cc431982be366a005c15f0015097e12f85c485a3097c2e342bd84be365a111c2230b850ae611185e482eb05d42e141cd8a460732157c0150929))))) (q (q (q (ReplayFast.packedGroup 6 0x9862698f390be1008e0118603070209842e48821125e043c40f437f804609821bbc81104b20da626985fa86772cb456d896b134e0da2182c2a30af90bf67ae817b09820bfa17dc2c90ada1382158c7f306ee08ea0a5c501029501de03b854114ae1e1c2c2426b9d7e0d5436f400784d6001a157c3151e710a9e59087e9095d0a8624e853b1e7222c430942578a162c82127c4a5140a10ba11dc63306fd08661aa837a83d70d5430b4049821e01220f0c2c90561075e4868564837334fc15e8d8d0b96036200cc019004105ae49780510d390086010868516d623f20a2cb1d0a96061459585470716051412b88d9113505165958547164e0e2c1558496821b00c459681d90219050e18881e082232c843708680821b2cac0188b2d0b7a122c2f385ab1651036e0ee82a080630bf40a18b2b16462ca40188b1d1dd232ec15c8d8d0652395c6e5830502be1a2436780c3064e101c75483470a8e1b5469f8d9516421b843ad8f3b01920dbc09485f501b614dc59040db9b42033c6d488ab112e12dc06d81db0792075c0a28039021a05ac04d867d046d036e58e84071d52395c72f84830b8a3acc0678ccb1b4217d409482b91b1a0ca46e58305064e0d1c595854716423cec34980db021a028419b823b02c209e408884a5055e00ec1fd411182223dbc58e84071d52395c2088b2b06de0ae46c683291b960c1419383470a8e045469f8b21062a3cec24887db0c6608642ec85bd0a9620441df884b1e9a0cea088cb2b163a151c24485a5055d043658e80450b12395c72f84830b8a3acc208810d0192151c18a88d9026e1d8433880390276044415382b51cd60db47b789010431017e5498716806332ec15c8d8d0652395c6e5830502be1a2436780c3064e2cac59182fd02862ca459083f106de36546d08da9112e397c195857b0dc200dc77481290052354c18a875b1e7603240678ccb02b2199424185c503520e7c335880f0956079443284a9066e156c1db888d0d2a162405081b71ede295c2ed845b1e9a050402f8571085639ac00e80311202236475a8d3d0c7906de43284890551056665d8ccb092a11c20a1cb2716462ca42248b2b05fa395c65d82b91b1a0ca40af84071a7a088c36786011b2a2c7415585d11d561d6c79d8487070a0d540478155037207ac7b78b210dc217fc0db8da1019e0f446a9836f0bea19ac4328ccb064e12140a184ed066e0d1c73084830822180c1ee832b0b8a185c75f831f1d66089c763863f1b96093c7a681410c6222c4735815883d72cac155853505f607aa248c5830cce12ba209c6e110d214e2130c60304c20e021fdc8b70c9d01fe2a381150c8e2c9c15585d107fe1e0c24883f707f6104c283868b00fd0e2e59382ab071510fe6c68da106de18e2206c449050610fa02fc1290bea10e402f840d0ae21d520f9c56b03e518e631c866481f71b8444180fa8d330ae46c6815f1a7a088c36787a50eb6097a349c5f50d09050e69e8cbb0eb6097c58e88970eea373416885ff1b4104360a1810c8a6f220c3cc42fd96560504592426d964a15b402982fd038d07ae59585350a6d01fe13681eb0cd201fa345cb21100e220c10e468999760ae4111851d11b634fa1e6cd8d1a7a097c1b7889686430c8436e408f964e174404783fd070a0f32340c869038119be04688d88ba736342e981c48cd7076c1cf4159868a056208bcb2305ca183441581168ccf203c233432982be002a0b3c16706510e2e224838a8cc70ccc37084fc85ab0b54596424f9976332c12742b181460ac232fc1db0fba221a24accbb0929101e59585d1080d0946358857b06c61d0a0dbc1b704a10c8e22388fb0645196e0e484a309420a222bac6d71ecd07161b787a481ab071406a89f5023513ee064889309f508ce26e87f31235056611981588613363435c85a91da63b542078ec713ba0c2475984b703a1000e0018068843318cc2ec88110432137430b87f30ae9086675f82190c6218740b28f410cb515d630e891a8ab317042f4838f119d0aee12482ba89d33d0c274401596522cb400a821a8a4b1b844438524812b3d9c04a45258d7e1cc4292424f8eb6093a274cf4d0c4e3d447b48575041a13a42ac4299900e0a622d7c36f1b42363465d86650b5d196e2f085fb89aa17ea2e5c5c70b961c7412f46519cae093a326cf4d0c4d06de406880f0dc2119c3e681b687230e3c0e1438b964e0e441c541598c4e0562302c605164d190e45883c48c4b02c415245f19ece3d047a8809489af3d441068f690be102562ef8094878b05947a08f511ed215d41068559078a3d8c2f584d702f517ce11a86248afb185c49b861d0c463acc2d1837b0be508c6118857c8be7083440885f28c37168c30d463d86f618d431f833b91623d9c23e86170fe618747a084d51ea20cea28ec51d044518ee7b7847c8bdb2cac50385ec8c731d6c238462b9e721b4a14ac55f052a21e21c3c1290bd20e1c27388cc8c531ffc0d446258af61ffa1cdcf4d1ece3da47ae8f5f0dae3d44282839a856f2cac2a382b68a8b07bc2a246218ada1cea302c3550c2e0dec11386048bf7168c2fd461b8be2083228ec73d0a3918661eb820c830716ec763861d0bb218620bac1750e7a060a30cc6231022243a2f9c8b10be5184e7b3820d08fa0f5a307ce57064d181631188110b4622c42fdc20d0be7) (ReplayFast.packedGroup 6 0xa046c686cf1b2a3dbc75f8f4d164601fc5928e6d06c6372c24780290342030c6d08d3f0c0e0dbc6d482d10b5e395c44b83211cc212c424188a503520c7c1d685bb1dd2135a03fc00d165a00845908a050dc2124202ec2c908ba249c1564021965a0174590807f001a1b84366810d01da2c843708029163a17d4591853d110e1f74290851909ee076c137812907821694010830680bb01740068b2d091e033a02ec00d165a0174120803081370b2422e831680bb026c7548dcb19760ae40068b2d005234fc1118319163a125c13380c3001608bc45580c900ba0e4c1a385f5164614f459088870dc2332c03f8ebf1e9a02cc3ee85af03b616b47308b2904de158c17785bb028200340648b211646221c3ee8b2905de076c164855d08ba3ba40b085511e72026c7548dcb19760ae40068b2d005234fc1118319092e099c061800b045e22ac02e8393068e3afc6658b210dc202cc2d78e610ac616ec30e8b2300fe160c44387dd101e2ca4177845d0d6a15741b1832b0b5a21bc43181db140a2a741db8a631cae299424189371d660c7c763881101aa0b242fa840f081210ac4fe8303030d03563f982611eba3d7c36b80d5148627f41ef4161839609c401984390331050673581d106121b041e085a500423ba472b8eb310223ce42c4817b0c3a240476383be81932cb4247800c81370034596809b00620a04590409b801a2cb4064809a81db2c843708b2d100e03b204dc029163a2c8444386e11646123c50285f5165210642af81290b4a189404d40c9801a2cb41408b20815b2cac2a382d680ff01fc5928b210dc2003459680ad001a2c844438b2d100e1f72056c6cd021a2ca40568b23165a1b8436680290b4a2c742fa8887164e11240aa809a815b2814248409b8fba16b40ed826f077a023e00c813a80ff2ca4596800d16420a040868a0516462c9c44386e1070a0b9422e807f005216b410e8491163a09bc0ed85f5077a0414286843080ff2c8c17284490502221c3708029163a16b43f8865f04de124a02ecda11b52078c44b805d003a1b4412a405d9b1a1d6c6658cbb0b950036590800d165a033c44188070fb900365948cbb0572354c28e83191642019c6c686cf1b96030c3ad8d95199612541e681a107260174086809b0282138475f8e6b046a0dbc6d0845b0cca398459181d1035216ec18f8f4d1dd201fc09485f50dc22c8c24481f5056a1ee400681290bea1b8433581e5036e0582006cb1d0b4a051c1da8019001a076c27d852a80ff3dbc03f82a7163a34fc2c786d50ca1017665d875b1642019c15c8d530a3a36346ca8ccb092a372c1e6831903421b3c06183931d7e3ce402e8b1d1a7e1b5412e8e61065615ec0478f6f013636841b781ed0b8a0c7c0d485bb044e19442eb8ee90b1e0da204dc5371659023e65d82b91aa6147418c8b2100ce36343678dcb01861d6c6ca8ccb092a0f3402e8d3f163a1b5412e8e61065606841c9857b1d7e2c8c0478da106de07b42e286290b763ce418f8227025217d42d28f4d1dd2204445886270ca2163c75a8f411d8e3d441e280950c623d747af843b02f63aa428083fd01360e1422583ef11ba08da050c0391011023e596880711061f7202ec05d16421b84033810d165a2c8c1f885f5011e15b417284b302e219ac432846a811f2c840338b2d00ba104c0868b2507e204a42fa81ab0dc200dc502839f14de19ac0a8880f03ca12ac432871f02721dc41db888d02c2232c3b586910a360294126813d07b22a4c359851680ff2cb40b885e480bb2c843708b2d1646028402e8b2100ce2cb4050810d164605045928171165217d4244887709de04a42aa81f5164e0bb42af85d105560e2c1ff808f04ca0a541fb81a50c1619a202ecb29163a04542a38b270ba20aac064838b08920ffc04788d902aa195c03f867100b902865948b2706aa3afc7558cbb0eb62c8403382b91aa614746c68d951996125479c8dcb079a0c640d086cf01860e4c1a3861501422c7436a8d3f04ba39842b18487044e02b45918b2100ce2c9c224815506aa3afc7558cbb0eb60ae46a9851d1b1a365466584951e72372c1e6831903421b3c0618393068e18540508b1d0daa34fc12e8e610ac6121c1138f4d165a169413185371b4207b432885c51d6a175c31886331162189c77483c4815b3dbc0568b210dc22cb44038883043902b66d0836f03da1714759826b06d23ba444740a19642019c596810d140a1b84591839f0bfe29bc0f281db0bea07bc5948b2708920e140aa84ed066e0284094855f05da0aa413280ac89db20ec0b8856f05e611aa270ce6b0be5135e2c782a68983103c3f942c185820f8a254c6e10cf9125e65d82231156153a243cebf06aa1ae2203c4d30c4e101c238447d9976332c3ad82d088e314ec23e861888b7354c3ad8158879b12d436a83cc880f3d9c7b483fb862a18aa182cf3906090e6e596839b0a910f7611d82a686ef20cc0bd80f50eca18ba153c81106ee096418a8f3906d106fe1198eaa81db06fc07682a686d33d042f0864d0b463d3426b411d823a0122130cf4d0aa20982051c0a30bea090a15dc63304760da2022c5371659010608a804505760102180c149010e169c1418300877f18c42ef864286d308640f5881104b20da418a8f3907010e6e5fc8532870307ac10c861d102222c4313839b0c35)) (q (ReplayFast.packedGroup 6 0x10640068001164a1074232803f0082076c2fa885908ca0782020cb2300022c94064800d164204340118b2d140a009420e820f0fba2b6c2fa816102421e8a01fcb2d1102201c3ae85790fbd00060008023165a0324086844711f223ec05f4025804600940148b1c804b2c8c0068b21019204340008023004a2c9437088870ada12bc2d681db04de0ef40104025910e1b845968a05088e020c2a9867b13f223e447d8a650e4e0bdc083820e8047008c0678b210089008e0648d8d19760ae46a9851d1b2a057c36780011ede0ca40868b21001a3d345968b23199612543ad8023164a39ac0b889f9163a34fc06c86d50ba608bc30784e1046a00946d0836f0252142473081d1035207ac01f85531cae29ac02481eb01920dbc0068b2513f239ac59086e10eb6332c6a9810d1b1a3d345968cbb03de13cc00484f71b96020443186511d6a08640208ee9054e0aec3f98eab0c6a200457788f480933ba46e586511d6a0864054804110220a9c407880d04b208ec1db8eab129220041198a9909862bbc31a86af11e900fe3ad80c9199632ec0868b2d16422c940b880d9057236340af8d530a3a1b3c1948d95092a2c7436a85d3045e183c270800d004a368469f85091cc239ac11a8b2303a206a40f5836f1ede3d343018e5712023ad46e582190c6a3ba440882a704b206fc11d40258dc22cb4502880711061b1c1ad88ff041e0dcc39a8acf0ef6154a011c75b1aa6125466580c91b1a32ec15c851d1b2a057c3678b2d021a00045028f6f06522c840068f4d16460d8c172856d00462c7469f80d90daa174c11783931b96011413e8da11cc20dbc195857b03da24dc0d481eb004a00fc2b68023163a2c840228129004a0674029804b16460b94224833f065e0a9414e83a90792232a01fce6d11ca3ad410c80411dd20a9c11d8eab15b6191446281db08d5009665d82b9019236340af8d530a3a1b3c6ca849500462c7436a85d30eb6332c06c8d3f1b9609f4730832b065208bc1c9857b16460d8c5968001164201141b78da103da24dc0d481eb0ada0b94370844903de1f741d184f7101e203413783bd004203241de812906de1d6c6658b2d021a28147b78d8d001a3d3465d855313f20edc72b870f12921f6c129885d12663ad41d4806305ea0864211839500822312011c56d16460b941b18b210dc203246c68cbb0572354c28e8d9502be1b3c596810d000228147b78329001a3d3407681711b420f44736886506de19ac6d4845b045e181c3ba823504a2372c33286dd1cc212c477481a91d6a07ac10c8041054e08ec7558adb118a11aa000cb23089203240868b21001a2cb41778141164a008c0cc8129004a2c742d2853d029200fc13b8087062220541418137140a2a740418001053a0e34166832f05960ea40248b25165a1b9c42a82f70672083c3ee8acf15aa21ec3df8230809301341e0804904de1e342668792809b05240438137050620545968301052e076c107842315b601b201fc023001a2c840a08b25165a1b8444389f902360ba436184af09ee203437e8560804b00a4011c023009a021c01f802301920434590800d004a033a01fc4bd163900de65d8d3d09b210fa012cb2d100e1d744bb836510461f72011c141164a2c8c177844900462c843708b1d165a00dc00680c9021a2c8c502839f14de0544407886505ba0bdc1db800111aa03bc3208691004a14a428a814d029e099401f8285144e030429f402593f20be406b802480832cb44b58eab1dd20f72012cb1d10d21b84537802500d21dac3f18192804b2c7432e807c804700340a08b2513f22c8437080c90abe2c8c177810d165a051c0b385a50252008c40789790d8610141cd85f7004a07bc19284a8804b11dc06b87250e72189405d813a80471d6c0648ccb1976059c06c81410daa34fc6a98b23001a2c840868dcb04ba398415c8d8d02be14743678d95092a174c7358235164a3d3422585a5065208bc30784e11cea008c17784491dd232ec06486d519961d6c6e5825d1cc20ae46c6815f0a3a1b3c6ca84950ba639ac11a8b2303a206a40068b21021a2c94370836f1b42194475a8219065208bc30784e103d6204412c8e5708ea14f44fc8f4d165a281405481db00823ce40478b2d12d600940db408f812a3aac56d833d118a034c33a8303101a076c33f803d016e023a04ac8b10c4e18cc11d83c51e8212047a880f510660252054cb2d01920434502881104b232ec6c6875b1996372c0068b2506de19447358f4d041e136c56d8acf15aa3aac11d82a709a613a4012839b15ea23d41f940238252051c370855f165a1d740dd8383074225ac0128ee900b6035c054808110663aac115827900460104182416782822c8c29e8b21164a0bbc224800d02ce2cb20dbce6b1d563acc302838106ee18ca0b3c6e1006e051c1cf815105ee219416e88d501de059c17c41a5876e20c20cccb2105322cb20b0c4490fe216da0a0c1410a42149a0a0c829164503b641a8b2c81ab266c4cf859081932cb40b740b38036061a03fcf5d1ebe1b5c52180688067363465d82b91aa614746ca8ccb092a0f32018c33d11e5000e7ae8f5f0dae0bf4521800280432c9417282c908ba1fc4019829a801b0034596802100622c845968280804300840068b2d091e033a010ccbb0572332c3ad81750632003459680211642) (q (ReplayFast.packedGroup 6 0x9141248b29010e01340064015804e2c8c00a8b23069e2ca4000802707122c84023804f10ce015459583a50dc21df202ac611164221842538a070a061e243fc889f040e0edc04284f4808f2ca458e8001004e011c591404f9652013c58e810d0002009c591838f0c2218243068449164221a402f8b250ada015423282e510aa0d44340891509ee062425c405f94de114c25280e0809f2ca40138b23008e0002026cb210d020f4c2534049964227e444186c70dc2142c27b80e70cea19fc37e872e808f0c440238597013e194a023c42f008b005c2cd4027804e2c8c1a74027804e2c8201fc5e707320c4c2274027804e033c34086e0804f2c845948ee9019e009c47c88fb1219009e067802703b61f74441403d8b7618747a68ec7030617647af86d7102214141d887f3080d009e01f8b2300022c9c067803d163a0c442e78f39004e3afc7548cbb057234fc11183191b1a1b3c6e580c30342365436a810d062601046a984d9096a0e4c1a385fd0b7618747b781f30a961f2c7a6894915322a4c37081c110c621bc21586b9102222c431382a10876055c071885b0145010622388f9064500fe01e80cf164e043456d8807140a10a44138798804f00f40868b1d019e2c9c0008b23067a0114594839908c2152c308860d1642009c774832303ba1b541888d530b9e3ce401f85970942161c0e68e57008215b402a827b05920b941ac864b030e062408f810f059e13ac2bb4041997634fc1118d8d1b2a372c26c84b51cbe3dbc590810d019e3aa45918e6b008239d475989371d0612342f786e113f2220c34b403f963a0004067803d021a01145938b290c222c840ee833d0646009c3068b230a9611841cc85e7007e10d40808523018e0f1c16380470ada01543eb8359030e0d7c1ae818901320cc42058071080606b413a4047800207647358b27000201145948b1d1646033c01e810d0c222c8418881dd067a009c191803f017a0acc2f385230d9204041e38cbb1a7e088c6c68d950daa372c6a984d9096a173c306854b1d5216ac06e8423008e012475989371cea397c72b4049964e00040228b29019e00f40868b21004e2c8c58e86110622173c79c8ee90daa0cf41918d531ede0e64020404783a62c74740837d0c0603d4187830d035a1a3c2d08168807f2c745918311000207743088f6f08c20e6401f856d00aa09ec16482e50fae1db41ac818706160b0c33081cc807f00040ec8e6b197634fc1118d8d1b2a2c7436a8dcb1aa6136425a8b230622173c79c800103ba3ba41cc85e71d5216ac023803f0001011e159876101260c2c72b8e811cbe39d448b8041964e13747548cbb057234fc11183191b1a1b3c6e580c30342365426c84b507260d1c2fe86170c3a033c7a6837b102222c4313804105410116590803d021a033c59380011646009c022403d808e000459386b7019e2c8c59483991642008c10b87ef10ce00f2023cb2100cd011632d8b2880832c840868f5d1ebe1b5c52186e111060f640eb86750a6100fe2f48123013a08041214027804e281456d87b4807b00f419e8aed1026140a01ecb1d062207745958143030a122c2de81150b56148c09b83db0112131c26783b5008e15140ce402589160a4c0be829f08aa133449c4023964201ac43387ef0932039c07483ba801b092c09485e9163a0c442a581dd01b6194c09b8761059a0ea4325803b008e1504006860d06ea01e4078851f0aae150c26f80ab0659003658e81dd03b217a406885b303fa07dc10a812a80032ca4064810d164200345968b2300022c9c56d896b105a206c012802302522c7443486e108262814322880114de19ac462880d101e219409785f905fe0eac0188655007a0934592813907d60b9413488b9027a03f419d84510d0d0096596800d019204340008025164e25ac4008b210c8a20344078adb164e26d44d389bb0b02013c3d74025965a03240868001164e2b6c0068b2112d6206c4168b23140a191420c88c503b62034407885900822cb40068001164e25ac064810d0c8a076c56d8b21103628144628859101e20345918419100200942338a9d067a0edc3c480d310fe23b433c871314d6299401f8045164614f420c8b2712d609a4173810303a616041d783e70e0616b2022c28701aa0de42c081d302050096596800d00022c9c4b580c9021a19140ed8adb1642206c50288c51646106459284650049010658e846910d229bc3e881a5027a2c9420e815308ca215c14d403f812e092434e402590b209fa011cb21019204340068b2d00022c9c4b5875d004602e4592827702522b6c5918a050c8a200419e88c503b6203c40682f70f120edc2b4819d00b6011c40e81190866031427380b10a1e040c5c980b4804700047548b21019204340068b2d164e25ac3ae8cbb057236340af80731aa614746ca83d1065208bc6d08da906de116c3ba8393068e04a436a8adb09ba28143228801118a2bd45778ee900462c9473685fd0c2e372c33287111d660dec4088259004a34fc24f8f6f096218cc119402596460d8c3ad8ccb01922c84086800d165a2c9c4b5875d06de368426e8ea91b1a3d3465d88e50c661fcc26984e9031a395a011c80d101e076c50286e115b60cf44fc83b70cfe0bdc07f86af09a21cdc37e86ff0ef6057402f8a6280030094590802316462cb4064810d140a) (ReplayFast.packedGroup 6 0x10648b8086803f02340068d53092a32ec3ad8ccb02ea0ae418c86d5008e2c9c02b84dd000a15b47548b2306c6002c5908dcb0d5a1b840618033002e08bc1c98d3f003e01cc151846f001a2c9c26e8b23000a2ca41728ee91d52001c1b180011e9a0b2422e81c909163ce430e80611cda247448b84b106f618cc020408d819a0432030cb2111060cf4412867704ad015e591800516520b942b680070002179c164839908ba077c04a82db00c2194c029802d002e0d6458e873b0a25001e00080070c222ca2028c25f0389001e0038b28808320443f98090804f01b410c8050800f009c0028001000e0e243568b210dc2005c58e85c116460b9422e84490c1218340aa827300ae165c02040578002076421740418592179c2e0856d030e043c08f82fb09fe029c10982cf011a1d3c49d8652804f2ca4002800701320004306860916421b8400b8b1d0d5a17040868b2308e6015c0208027012d0266000800703b210ba02bc56d08ba0b94164835704da062402b8652812f15b422e82e505920e242f382e30e3211ec03083f90ca623640c380530c41001e00380010c222ca200fcd53003d0246269862700da08341eb807907f60202044c06d00a32044044820c803f1b5412e400796421b8400b86ad012e2c744418005000e2ca400085970b0e16542b6810d0592179c593800d16460b9422e831b04da1824306835700b6194c0c48057125e0494048805107d20fd438289c713560eca003cb210dc2005c58e80971652001416480010bce15b426f87d7001a1b844418b2305ca117418d8ba70c1218341ab810500b606440bb81890d4a1ce40ec80dd000e1d3a00dcec70132176400d801f102205ec03ec8b10bbe01f403c861881333b1c2ec88111162189c036820d07ae01e404086d712821b4a04bcdcb19760ae4006875b199605d418c80010d5a363436780c303422c8437080171a7e08b40dc8393163a043444180050592179c7548b2716460d8c7a6804116521f2c07d8d5305ca1174774856d0daa097403982a3004e3afc23d83e900c604cc05280430e6602542458f390c3a188c036820d07ae01e445888110d72102405986bc812b15b422e82c90bce12b43eb8092804f2c8419e8026812715b4172871908f612ea002cb290002001424d8611039100160668b25021a0104002408f80da20441108089916201e41eb40879d8e176440888b10c9a01b411083d700f2020409984c10da502160f8827d1cc207b2041c491164102067b4863a80fb3d9c28840799ece18ea03bcf431ea101ce730832a80e33dbc48f406d9ede14ea034cf6f0bb901961d685ba80c70d1c2dd404f875a1852026c3ad0c2d012615e8266808f24b4133404586c20ee201fc3611d6900f649b8eb4806f00fc596402383b2156200ec40d1651005e3408b208023004400b401596522c8400281791e72007475f8cbb001a332c3ad81751aa616fc108800505720c6413383d10016008c1b78da11b5236340ac877509c23aa42fe85bb164e39ac11a800103b204a42f48685021a3dbc36a8b2902f22c8479c80371a7e00546e584b6806f05e479c86d506de32ec0068ccb0eb605d42df82111b5205643ba8e6b1e9a2c8c2428e6103a20c7c11386d506de00dc6e58650806f3afc7548eb31d8e2c9c2eb8631080e22c41a286271da63b5423889dd0afd007658e836f19760034665875b02ea354c2df82111b4236a46c681590eea0ae418c826707a23aa42fe8b271cd608d4005802309c2043400a8dcb006d00562098ebf0b763dbc7358f4d164639840e8831f1d66089c7638ee91022101c45887f30c4e0e9c2ba8470800b2c8429b80cd001a1d6c0028dcb006500160068015000a32ec15c8ccb0eb605d418c8d530b7e0844133801d0996138200ec001165201141c78015021a3ba465d82b9001a332c3ad81750632354c2df821104ce3dbc7358b25164601345908dcb163a34fc1c180c30daa08d412e81d10c5207ac00e8eab067a00f200ec00d164a03ec3a88f4d1d66086440882590c4611c47b388b103023ce2002cd8d19760ae4665875b02ea0c646a985bf0422099c592800b003a008c6e68383000901160068b25002a2c9c086833d16421b840dd867504ad00f6590802780d60122011c22f0c1d007606181a10c1d00162e9801d0daa001434c401580022ca475f810d1b1a3ba465d82b9001a332c3ad81750632354c2df821104ce3dbc7358b25164601345908dcb163a34fc06c80c303421b5412e82350726138473081d10c520c7c2dd881104b2076475f8f4d021a101c447800d11062c9407d86e100020e642f3849d1e7222c431382a11eba3d7c36b8133007a290c09380651d6602ec754400d96462ca4000800d004e086c17882eb071e0a2425185e70b8201142d9400d801a0d3c591400d808e000400a859f0b2609dc0948069001a011c000801500c62ca40138023009d01a617f8069163a096a034c00d1656011c0008015115e2ca459088670ff62c8c01384490b32162c05682b700ee00ec1798648801b000402380150b3e018c594812904ee2c8c2c98055001a2b745028b210ff61ff44bb87990a06208c146400d832e0bfc37482450019018e02380671641013e59184490b3a2cac1e58b210c1a16640a2820b0d0213c41a94047821a005400088af0b3e009c59180cf0146)))) (q (q (ReplayFast.packedGroup 6 0xe7423780850c3a245c00e400780122c840018b27001a2c742098d3d09ba3aa465d82b90eb6332c0ba8319000a1dfc6e580c3006636846a98d8d06de06bc1c980010bd204a449f81d90dc23ba47a68b2305aa3ce401081ef04f2004c4fc85fd0d4611bc3a8861d0c4601b411083d700f222c4408837b0d0a0e7424680068043001400482d51e7234f458e8003164e13747548cbb057200343ad8ccb02ea0c643bf8dcb018600cc6d08d531b1a05641b7866500e606bc1c9800103b23ba409485e91e9a08fc17f83ab049a16241f582a302660e74237808501190076311837b0111004e5948b250ada0b941cc88b508ba0b241a1880a80132c8458e8a6f000200140ec8b290bd22c8c502883b02e2219407282f308d5000e65d82b9001a1d6c6658175063200143bf8dcb018600cc6d08d531b1a05641b7866500e606bc1c980010bd204a449f81d916421b847748b291e9a2c8c2e080230c12183401086d50ae600b469f808500262c9432889f9000600340098b2513f200146d08dcb1b1a332c65d8d5300421b54000802316521824306802d1a7e0dbc3ad86511cd602140ec85c10ae60ae40ba83190efe030c01981590cca01cc0d7839316421b8477481290bd23d345918599001200740f786a302661234271803d0432204432c855309ee08f44078a6b14ca395c1378863076e18d41de83710ad201343f984e704b2134c26a813b00f200ec034864f041a3ce401a400381c205e479c800303de1a8c099848d00b5000e094823f00060dfc02dc4e3007a086440888b100f20f5c10680690c4618741aa804c803b008c0008013164a008400281d9165218343048b23025217a411f801d000200140ec81dd16522c8c09482910ec100761ba84490aa61c3c152805a8027000400281d90b8200842b98b29004618343048b2308922c8437082c505ca00740f780130002008c09485e90b32058a009c0e1002610b403281d909ee143c137825310ba2412032c41f00ca0472009c5c103b217a4035816b043e004a032c1dd0bd204a449f81d9083e091c27f816b0e9e0f8c02982d2805b2c843708b29000a0004591886909ee07bc016801d83b204a42f4823f03ba24fc594856d05ca178c1608053009621cc00e83a908b20d0402fc1b509c900865948b1d005a00045948023000a17a40ec8b210dc22c7443484f703de0eac591856d004217a4094859902c5008602f8020805b2c940b8805e804700042e08cbb057200343ad8ccb02ea0c64002877f1b96030c0198da11aa636340ac836f0cca01cc0d7839303b22c843708ee916523d3459183911e72008c0f78865163a34fc36a8573010a00b44148b22805b2c94735865113f21a8c099848d09c600f410c835510220134458861d00f2188c034822100e23d8c36987f30c6a395a011c001000a17a459481d90fb2128c1c88f39164611241c78cbb057200343ad8ccb02ea0c643bf8dcb018600cc6d08d531b1a05641b7866500e606bc1c98b210dc23ba40948f4d0f020bfc1d5858900ca07645948229025217a4045817110e62c9401180530059019658e8d3f0daa02142718095164a19444fc8003007a019404783e51252106a032c219102222c403c80651d8e18743118069044201c47b182b10da5000e0948f5d000612fc20b4095825217a41608873087900b60168420811f0f841f2843681172ca40e7822905e620ea035c2e50992236405040618e9e24ea02dc3a906ea230a004c88d001101460ba81a2809301c4034820c808f01dc0408069044201c47b182af0bd500d63698024805f0b94023845d0b32025c43640259ec601c200fc06900e2088200bc5e702c606440d84005800a2c8429b4007810a245a002c00506262ca2002c007164600144148017021a033200bc007002e01840024017965200041cc800d003e224400b80f7004a2c9c0028b29000e00d4024800d003e005c002800716522c8c172802f000101265378b2716420dac43481db0cc614bc211882d0de604f43b585ed0f5619543f4403596460b94341845d011d0096003800500c22ca40008399019a32ec15c800d0eb6332c0ba83191a7e0124005801f163a36340028007002e2c9c5948b230116014411785b50ace000411684dd1d522c846e581b90bfa11bc012805b0069009600f8ee9001a224400b80f70d8e0dcc2da8e6d164600145938b2905ca1374754800706c606f438286a50e2a20bc22089fb0ea21144012806b09fa1bec4ce83b2806b0b9422e81c708820b4c1858034811f20e4220406b964e01ac200852f0666108c09a862d02721ec445c89c30ef604c2012c0011e9a2c8c09f80251cae3ce436d808d8c3a245c311837b011d022e000800d000a001c00f801716462ca4172802f964e25a45f88b290d8e22442f3845d1356110419a870508a219cc590828b0fd218b41f683d9064a10940454017800e00140308017005d01860008b2302022ca417281de805f2ca40008399000e1a3400381c90002001400f8b23005e007c0008b1d164200142b68007039212842f382c9073211741f480a516460b9400682e9153a01644938a5d11b2194c2a68053007205b43bc8358805f15b422e839905ca0b240bf831b005e032c0c782d90885015e45282a30d72089c311806d04420f5c03c88b11dd22042023c3990129007e00f81111639) (q (ReplayFast.packedGroup 6 0x3aa45938f4d002618c476381650b521b4c40888b10c4e007c0238f630b9a18da008cb29073204a42f482e50e32042422e82c905f6037c04984f90c3d002665d82b9001a1d6c6658175063200143bf800b1b42354c24a805106de1e941178d8d02b21dd41c980010bd204a449f81d91652000c0038ebf1dd23d341aa824f0012182430684a71b962c7469f86650daa01cc042804f003a121c40882590042000400281d90006093c59180091652001c2538b1d0c1a18242e084490bd20064094893f0732166400880231e721554155854702b60f541b6866f0ce1008e7a68ee900060d5475f8001000a2ca4003800d1b42354c3ad8d8d02b20dbc6e58665199632ec0ec824f094e34fc58e86d5010a19440098ec70fe6125402882b902ea0c643bf87a50eea01cc00e84871022134c005822f0726013c12c86d3003e00047a68ee9000632ec0068ccb0eb600146d08d5306de36340ac800916462ca40ec824f000e129c58e802f1cd634fc36a8dcb0ca23afc332808500263b1c1aa87f30da6183430485e9025224fc7b185eb072e0df423c8e56804305e42178f39002e01f200fc62701020122004c00306aa2ca4591844919760ae4006875b199605d418c80050efe002c6d08d53092a01441b787a5045e36340ac8775072600042f48129127e07640038ebf1dd23d34037882903d21f647358f39046a05c458e8d3f0a96372c36a8485010a1944027861d001209e40098ec70fe61b4c00b86231ec6007c03c88b11022121c00ece570089005e7ae8f5f0876052a009ce57007d0026594854b0942128c0ec8399025217a411f8929015e092c3b088d908820b8422f8457005606b40d34007964a09b4162800f0135000e00081d9000e07bc590800310ce1b8427b4007800a32ec006875b199605d415c8dcb035e0c643bf80c31b42354c24a8051002e1b542e38393000e000c7748b290002007400480551a7e11fc039801319760ae4006875b199605d418c80050efe372c0618da11aa6125402880170daa171c0008003003a2ca400480551a7e11fc0398ba713f217a409482ff047e06bc1c9800716421b847748f4d16460e9479c80211cd6247401184dd067a0f3c47d82390cea395c03f84d1008a1cc4026848d0c3a2404311803f004d008e00b80050002000c00e8b29001201545918007174e112409485e9047e07e41d5820503fe080c070807b0076143c0954013964e3aa40094021965204a42f4856d05ca178c1a6805306920e1c32988730cd900260068001000a32ec3ad8ccb02ea0ae46e581af06321dfc0618da11aa6125402880170daa171c1c980071dd22ca40048d3f08fe01cc0108001000e2ca42f4806e80432c9c754801382f23ce40094009803a00040028781014a04a42f4823f000e000c5908b290011007600080050bd204a417f823f002e2c942b685e300a6012c1c382910ca5005e5908003003a07bc00b401d963a001c0018b211652001409480010bd208fc3c080a5003a0154004401d800a2c8c5928b2905ca15b400085e908d5005e370886709ed002610282290b562c9c25280eb051e00c2003c16f0007001465d800d0eb6332c0ba82b91b9606bc18c877f01862c843708ee9165204a46a980010bd236847a68b231b1a00cc0ec836f02b20e4c332807300062c9c75484dd000e00240bc8f39002607bc00b89f90bfa13cc351846f0ea21874311806d041a0f5c03c88b110220dec342848d122e170c72b4017800a2ca400481791e72000c59384dd1d5232ec15c800d0eb6332c0ba83190efe372c06180331b42354c6c6815906de199403981af07263ba47a68b23164a39b41b185d5123a11bc48b861d06f6204404887f30c6612c2009c1dd09ba076409485e91e9a08fc17f83ab049a16241f582a3026611bc30e862300da004c1bd8917125224741608e6a80272044458807907ae0832004c003164e003400081d916421b8409485e9003a1664004801316520004591801716490026000801d0b322ca43068b23000e152c36a8003164e13747548cbb057200343ad8ccb02ea0c64002877f1b96030c0198da11aa636340ac836f0cca01cc0d783930bd204a449f81d91dd23d3411f82ff07560934125837f00120fac1518171026611bc69f80851cae245c3ed837b0c6620443f9825909a6135403c8069041a01c47b186d300ee3ce40c685551cd6045c15f401d9642001c0018b270002076400686e1025217a400e8279002600145918b290002152c0ec81290bd22c9417285270d0a11742c68064803b000400381dd0daa000c59384dd1d5232ec15c800d0eb6332c0ba8319000a1dfc6e580c3006636846a98d8d02b20dbc3328073035e0e4c2f48129127e07647748b291e9a2c8c11f878105fe0eac126858907d60a8c099846f001205c469f80851cae245c3ed837b0c6620443f9825909a61354023818d1cd60b942f182c106920162009c9f9067a01d432c823d101e0bdc33f86750dfa1342004c54b02522c942b682e50bc6107c025834108b2118c02f83a8800f000c59384dd1d5232ec15c800d0eb6332c0ba8319000a1dfc6e580c3006636846a98d8d02b20dbc3328073035e0e4c00085e9025224fc0ec8b210dc23ba45948f4d163a34f44348009000e05e4304860d09ee3ce40d581ef111a21f4236823f02ae09341bf83eb0546) (ReplayFast.packedGroup 5 0x3ce45938ea9002219ec5948399032a395c1938b211b96221c37088971dd217f4031861d002604340018001000a00340ec800f00222a740048b2916423ba42f481d51e7208947548ebf19760ae43ad8ccb02ea0c643bf800b1b423634354836f0f4a08bc1cc8e57064e372c44b85fd00c6187437088870cf63d3459183630592117402e83e9006e029469f80430e6216bc2e18040802739ac36d8019002603e4079873102260e9c0218339014a1f4c20a8f5d0c06015a009c44d010d004600480011652001a007c10d000628140078b210dc2020a007c00100122ca400340098012000c59088870dc2219c27b40098006000400285e9001a2c8c08681d900122c8444386e1001e2ca4304860d174e13dc10e82df04de2c74008867b13f22a7417484470606029436182f311f61a741db894704920dd4096870f0f9e04a43c081b30316066c0b681730ce200e40f381fb0276194c06285b1084e0cba008c00500022ca400181d90bd22c8c59282e50215003e0068b210dc2000c44380f7001232ec15c875b199605d418c80050efe002c6d08d8d0d520dbc3d2822f0002076408685e91e9a0b5479c8b2900de2c9c75484dd001e19ec4fc8a9d05d2149408d833d060601fc05286c31dd21a741248e570b120c9c6e58897082211bc30e862300da08841eb8079116220441bd8917073226a44d885c3084a1114332882d0cfe11f43db8d3f0eee238a007c001000a07642f48b2900062c8c59282e502150026001810d140a2c843708083021a28140018b2316521064002800103b217a4085400380062cac5948179000604340b74003800600240338b20801300040028b290006001c1cc8ebf1dd232ec0068ccb0eb636846a9849500a204a42f482b902ea0c643bf800b164636341b7893f02b21e943ba822f0726002475480110c1218346e586650bfa018c0078f4d0b3205c40b18b1d1a7e39ac36a891d0ca2004c3188ec702ca16a4408825909a6189c00f8f39062a155403c820900d218dc011820c801f00542b682c505ca1c64007845d05920bec04d80df00c100460048001000a17a4094893f1652000c1cc8b23004a00340028da11aa61d6c6c681591976332c24a805106de1dd400085e9025224fc5948003000e2c8c00e8171163a34fc36a854b090a0044010401d800a000459480030732070c79c80091d5232ec15c800d0eb6332c0ba83190efe002c6d08d53092a01441b787a5045e36340ac87750726001c75f8ee9004e1b540b88d3f090a17f4031861d003a372c328402782e22c72012c015063a16e4008402380ee009200fcf4d0da6007c7b1819f0bd50086735891c803b))) (q (ReplayFast.packedGroup 3 0x131449f40198c4601b410683d700f222c47748810802b000c40c4011965232ec15c800d0eb6332c0ba8319000a1dfc0058da100223634354836f0f4a08bc0868ea9164e001c0048ebf00063d3459181791e72372c16f88971a7e0e4c11685af00e6004c1e18063002a0d8c48b8ec70b52089c774801a802b3ba473585fd061224740318e57044e0d9c00d40138b86395a008c0031031001e008810d140a0004004800316522c843708083000d00460018818801f003c0018818801f00040028003001a07640048ebf0bd232ec15c875b199605d418c877f1b42002c7a68b231b1a04341b786a90f4a08bc00781d5044a) (q (ReplayFast.packedGroup 2 0x1e5948cbb057200343ad8ccb02ea0c64002877f0016368400a8d8d0d520dbc3d2822f0002000c0ec80110b8215cc00385e900120d2c1c483a51e720d540078ebf1e9a18243068b211b960b7c44386e1112e34fc27b83930b5e09bc0398013077a013c2c484e3090e089c00c8001001200142f48f5d002e) (ReplayFast.packedGroup 1 0x800503b2001c58e8003093600a40f281ef05521e02003cb290002000c591852c8007000c00382df1639))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400400100000000400a0000000000000800080000004a0800010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400400100000000400a0000000000000800080000004a0800010000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400400100000000400a0000000000000800080000004a0800010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 47, 53, 55, 58, 87, 103, 157, 159, 170, 204, 218, 230, 235, 250] 0x40008400400100000000400a0000000000000800080000004a0800010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
