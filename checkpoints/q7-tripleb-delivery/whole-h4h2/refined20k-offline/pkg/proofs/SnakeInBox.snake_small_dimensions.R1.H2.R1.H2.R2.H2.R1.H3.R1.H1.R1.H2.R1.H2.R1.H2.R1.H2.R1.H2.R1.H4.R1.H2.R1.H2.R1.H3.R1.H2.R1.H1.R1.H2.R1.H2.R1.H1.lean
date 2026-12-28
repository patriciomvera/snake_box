import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e3346584b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646a899)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c53867)) (.fork (leaf 0x14227c4b88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xbc5712e0)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1de3446784f)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2b45582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1d639c71863)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3646b857)) (.fork (leaf 0x19e27c4780f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b454831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14227c4e821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ba3544a855)) (.fork (leaf 0x19a2744888d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1e23a473869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c66851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239c718a7)) (.fork (leaf 0x17a2844e88d) (leaf 0x138840))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12e25449883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15629451883) (leaf 0x140850))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x123816)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c43786d) (leaf 0x12681c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62855)) (.fork (leaf 0x1962ac45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6d05a)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1be27c4d897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc05792f0)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021e43b869) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744d88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1d239c728e3)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c69857)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x15a29416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844e899) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xcf597242)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d439865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822e45a8a9) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x19222424809)) (.fork (leaf 0x1822c4578a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xc758730c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2944682d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11b806)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c64859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x124818)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6588b)) (.fork (leaf 0x10716f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc738cf)) (.fork (leaf 0x10e1a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba35469895)) (.fork (leaf 0x13623c45883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5602c)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1be2844f88f) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11d80a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x17627c4d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c69857)) (.fork (leaf 0x11018f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xcd593242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1722a453889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1101df)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44680d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4781f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x104169) (leaf 0x11f88e)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467891)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17a2b45588d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb5563234)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a625c49883) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xea1942a845)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1662ac51883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xd55a3246)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3446684d)) (.fork (leaf 0xee1d439833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15a2744688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x610a212422843084)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11e88c)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2744d88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb155b2b4)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x14227448821) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd159b244)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be3646b897)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1341680d)) (.fork (leaf 0x1822c457831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3b4758ab)) (.fork (leaf 0x14227c4e899) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x120890)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0x15224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xb956b236)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a899)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x20238440861)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d63346588b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235469855)) (.fork (leaf 0x13623445883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x4e01c)) (.fork (leaf 0x1622bc5582f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14227c4b81f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1dc39857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbe15c0f817)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x121812)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778b1)) (.fork (leaf 0x15229c52889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x117197) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12620c09803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xc4d82302)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x110a1f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb4561234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1a625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c629451883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xd45a1246)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c437831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x13a2444688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x79072)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1de3ac738e3)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c63897)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2cc51833) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1822844e891) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x122894)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc32855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c69857)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc54831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc8589310)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e234466891)) (.fork (leaf 0x18628c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c71867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb8569236)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da374668cb)) (.fork (leaf 0x10a16f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1111a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2dc53897) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea354698c5)) (.fork (leaf 0x15626c45883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x5a034)) (.fork (leaf 0x15e2ac5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be2844f81f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbf57723a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea39462865)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1da3ac668cb)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xce595242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d439865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1622a452889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10f18d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc56891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x14622c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb6565234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a626c49883) (leaf 0x132834))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23344684d)) (.fork (leaf 0xee1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235462895)) (.fork (leaf 0x19a2b44688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021f43a86d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17a2744d81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xb255d2b8)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1a22c448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1c22844e821) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10716d) (leaf 0xd259d338)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be3446784f)) (.fork (leaf 0x1ea1d432855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc48831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1822844f89d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xca58d240)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10f1d3)) (.fork (leaf 0x15226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xba56d236)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a25449815) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd9dac248)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6334658c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2b452825) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc53897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x11e23445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x87)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1be2844f897) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2ec5583b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c4b857)) (.fork (leaf 0x19e2bc4780f) (leaf 0x130830))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b448831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc53827) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x110197) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11620c05803)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xc4581300)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45582d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744681d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11a804)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13625449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2e45a895) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16629451883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x123896)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c437869) (leaf 0x12689c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea35469855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x72064)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x128649276))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43a869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x112a23)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1da3ac728e3)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c17827)) (.fork (leaf 0x1762d459893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1422744c821) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x122814)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d439855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822e45a899) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xc7d8830e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c234466891)) (.fork (leaf 0x18624c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1da2b45282d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb7d68236)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646b899)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x124898)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c6584b)) (.fork (leaf 0x108a0f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x10f1a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10815d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba35469855)) (.fork (leaf 0x15623c45883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5702e)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11d88a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5589b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee35c698c7)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1422741081d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x12222408809)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc658523e)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0x12622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17a2b45582d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c638a7)) (.fork (leaf 0x17a2744681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb5d64234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b235c6a859)) (.fork (leaf 0x16626c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2d452895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3446688d)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19a2744688b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c72869)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xc2d7e23c)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0x104a07) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea19422825) (leaf 0xb1d5c2b6)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1a228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844e821) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10216d) (leaf 0xd1d9c244)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d432855) (leaf 0x128820))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d639471863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be3646b857)) (.fork (leaf 0x19e27c4788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3b47586b)) (.fork (leaf 0x14227c4e891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xc9d8c240)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x19224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb9d6c236)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d633c658c3)) (.fork (leaf 0x10116f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758cf)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2dc59837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15623445883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x4f01e)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xbdd742e6)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1cc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b45588b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a472865)) (.fork (leaf 0x17627c4d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1de39c678c7)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be35c69897)) (.fork (leaf 0x10d18f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13e25c0f817)) (.fork (leaf 0x10e1b1) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x121892)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1622a453889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2744680d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x14620c11803)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4781f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11f80e)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c64851)) (.fork (leaf 0x1021fc3783f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1141fb)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb4d62234)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13625c49883) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x20230440841)) (.fork (leaf 0x1722d452895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15629c51883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xd4da2246)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11e80c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e434859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb0d5a2b2)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1c22844e891) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xd0d9a244)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ea1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e2bc4888f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c457891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x120810)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae354698c3)) (.fork (leaf 0x13224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xb8d6a236)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee35c3b857)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [43, 59, 107, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da344668c5)) (.fork (leaf 0x10c16f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1131a5) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x19626c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x6a054)) (.fork (leaf 0x17e2bc5588f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10f19b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1b235c6a8d3)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae34c63857)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xda19416825)) (.fork (leaf 0x16e2d459833) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1822844e899) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xced96242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d439855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722a452889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722dc54839) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13e2444788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15222414809)) (.fork (leaf 0x1622bc56831) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc758723e)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x18622c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2b45288d) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x139842))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xb6d66234)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x1a62cc49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x15a2744888d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021f43a85d) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1121ab) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1422744a81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04262))) (.fork (.fork (leaf 0x102159) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d632c5586b)) (.fork (leaf 0x14e29451883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd2d9e33a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c63857)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c457831) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1c22844f89d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xcad8e240)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1181d3)) (.fork (leaf 0x19226444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x85)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee39c63867)) (.fork (leaf 0x1be2844f89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xbbd702de)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235464859)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2a452825) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12581a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe6e4fc87fd0c9227921ccc85d13fe20aa1bfc37f15090d861b08a90871b069c0e1417782ee2a2a1c5c11902a206ea1c3c2e315210e0642d885d15410dfe2b88b210add04b609681b286fb0da4574836a86f32a4448a82e486df21345a5884a86c32454175432b86562a3a1aec7fd13c90d56544876f0c920d521adc7fb06af1f044144355951212944fc867680e701cc2848a8e80bf2a4c1b2836d00be0e4c0da435383c217cc32285ec86a307840d8861f0bd90d3e16182bf036905c60b88a8a86931cc419843478ee61de45504345909e2d1c429433190be21640dd432f9016283c425432d8aea2a1218fc8e5063d0cae0c488ad063f23a40dd431d8af22a1218cc0cd019e06d2187c44d083d0c1643b88790365062654788a9031222b217ecf3b1e95090e1218d7a85e7090c6bc42e7848635da16fc2431ae90b761218d72840b081464442c9840a321a160c20519090af61028c82856308146404229845231ea155c22918f10a9e1148c76854708a463a42a1845231ca119c23318b90a7e1198c5a853708cc62c428f8466315a145c23318a90a160058c4c846f08dc5fd4283846e2fe213ec23717ed09ee11b8bf48427084c5ed422d845a2f2a13ac22d179108be1178bbc841b08bc5dd4207975a081c1068b9e84e3081c5cd426394fe181a130ca830989097e53f84aa84bb1f844c24257810a0c94060425185ee0b92122cd8f0fc63642121cd6f000235c2120cc5f0c06318211fc7210e461c9439381bb10e621d4550423d86060ba20b6c16d151500960608025018908ee5e98bd50473141c546423398a20784629422998de188c638421598be2b44630420f99163234105c1391515081663e81f318fd080e61e8c3b18222b2c609400b97fe002c11a8237186e080c5f58bfb1816002c11b8213186e080c61c8c1f184230446098c0717f208e45f4420398522f845638be2801708ec11e823717fa08d45f7823317be08b45e88229040a082c10782150406002c7a48f4716c1002e0058b6e8407080c5be4215842a2e1a107c20f1729082e1058ba4840b08145da422984522f0a11ecbff181d08ee11b82350426308c6128c1118262ffc6058bfb17da08e65ed8bd315822f52103c207171206fc5c54207840e2e3211bcbf103da2fca11ac21304662f72109c235046e084c1068207175e2ec45d48b9d173e2e645c680bf171508de1178bbe846b08b45e64233846608bc1148bc0846708b45e7422f976e000c5dc422d978a072c5e34229840a084c5d94205841608145d1420b841e082c5c9420f842a083c5c24215842a08a47a38f4516bd08a60058b6c842b080c5bd4213840a08345d04205841608145c8420b841e082c5c1420f841e084c7a28f4316b9084e0058b6a841f080c5bc420d840a081c5c74205841608145c0420b841608347a18f4116b508360058b688417080c5bb4207840a2dfc103820b1e7e3cf45ab420b80162d92103c20316e5081610282071e823cfc5ac420780162d9a102cb7504072a045b8400b94fa2d8a004c009160e002a100c009160a002a0ffc0091606002a0fec0091602002a0fdc00915f2002a003c00915ce002a002c0051562001a0f9c005155e001a0f6c005155a001a001c0051556001a000c0011552000a0f0c001154e000a0e5c001154a000a0dfc0011546000a0ddca8314fe2a720daca8114fa2a6a0d9ca7f15062a620d2ca7d15022a5a0d1ca790015068653b800a833f29d4005419d94e6002a0cdca6d00150666513800a832f24b400541959256002a0c9c7f7000d06463fa8006831f1fcc003418b8fe2001a0c4c7ef000d061e3f68006830b1fac00341798fd2001a0b5c7b9000505a63db800282cf1ed400141658f5e000a0b1c7a50015057631b800682b718d400341578c66001a0a9c631000d05463178006829f18b400341438c56001a0a0c629000d04ee313800682671894003412f8bce000a096c5e5000504a62f08002824f14e4003411b8a6e001a08cc535000d045e2998006822b14bc00341138a5a001a088c52b000d043e2948006821b13b4001410789d2000a082c4e70005040e27280028203138c00140f789ba001a07ac4db000d03ce26c800681e3135c00340ef89aa001a076c4d3000d03ae268800681d3133c00340e7899a001a072c4cb000d038e246800281c3122c00140db8912000a06cc487000502fe2418002817b001c24080048177001c23f80048173001c23e8004816f001c23d8004816b001c23c80048167001c23b8004815f000c23a80008157000c23880008147000c23780008143000c23680008137000c2358000812b118c004409388ba0022048c4570011023e2298008811b1144004408b88260022044c411001101fe198800880ef0cbc0044075848a0012038c241000901be11e800480cf083c0004063841a0002030c11b0009017e08c800480bb045c002405b822a001202cc1130009015e07b800080ab03c4000405381260012025c08f0009011e04680048087022c002403d80ce0002018c063000900ae03080048053017c002402780ba0012012c05b0009008e02c8004804300ac000401f8052000200ec0270001006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x121e3eb848689cb0bec27244f1839613d4278456b95220c5c268448395220bdc174435d93f20d72190c2e90641102654a8435081110a654a843508510f1e1e38a9488bb06fc241441183c2104222dc993132a117422d4451950a150c2284567924a0fb21e4c1cb079106c60d381b08acb0ad457682b68ac70ae456282b28ac32a142b98b170639157e0e28ad90391047654686f916321bda085c1f3072a042c0bd80fd0239109e2138a948abb10a454a437d86fa2a4a2adc41f152915662148a948aaf1bd4546454b8de62a3229ec6f915190a461488a8e8a7700043dd41fd83fa28ba29cc953152507fe0ff8a5a88c300143fc420184021182176c2ed15210bae1758a908a6f0ba454845358ae22a12299c56f150914c62b98a848a5f07b429d452d915e2a3a295c8ab151d084600082108a5322b4547436586ca2a4a07cc1e101f10a4e1498a8e85330a64547452783e618e2034c1cb00d102c60588a84815302a4542402d837e00b20b9c17315150db61b68a9286c70d8c549436986d22a4a1b3c36715250dae1b58a9282df05bc545414d829a2a220a3c14715110196001806482930524544414b82962a22292c1e10bd9082600382088a472554549452192ae2a4a28fc67b1511143e33a8a888a1719f454445098cee2a22283c959152513f61008a708013002453d44a98de22a32234c94f152510862108a948537072c278427d801211a201dc03b09522a22117c29b04fa311461e8c3b09fa09f46228203187630f462385c1185230b460b8bff045d13f654280d484fb09f427e850704fa2ffc1178c19180209ec259823b04ea08342658271172e2adc5cc450784fa304c60b8bff045d13f66088c1717fe08ba225ce31089638ca0a2c145151113ce54287690a0a0cb219ec33d034913be4f48b4d13c1132e2658baa897312e478744ed89723c3213ec27d186508ee11d8bd6896712cc5f244eb951e1f3448788a889d32a3428184e6892727844f284391036124a273ca8d0e4a1bd2272ca8f06061f3445844e39dd6284c77642799bc209e46f144e19a2e1ca468c44df951a1c8c2fc86f889bb38c44758e3289b735540fa8d5289b3349468b8ae51a31135e6f088611bc5020e04380830e250b8e1718a9089ab2a3c17b829889a7140c4878491866212440dd417582ea2a2a268c2e915de0b8a056c5050a122a140588ab50159133e322864b036513360e981c485b706bc0d681a4850b03b407a8826846b0b6c4758a8e8467196432d81b2845306fc2494215855a3872109c7fd13e220c2033ca8d0df22c9c37a405780ae019c0d242058c321c8c38b40c981862b14064400b842a13341028229045a31b4119800b17fe084c60382850406306a005c285040608d460f8c350016313a266c20f192d08566558ca9099a326410a8c9a899b08b463482ab05920a7e1078c94845b0a7c266827d186a08b411a8c20899b312c13e8c311852312461e8acd187509f61168c1d17fe08be1038c02845b081c1098c08840f09f426684cf045a08bc2658206899f08ec5ec44cd89662f9a265cba700a22ea2262cd61000e358a261cd9d000a367a260cdab100236b225fce6d065239aa25ecee113f63b8a25cca951e1610dc78442839e56080479642379e66002479a42358426303411b84b3046a2faa109c283097208ec10944b989662fa211dcbd3151a2f5411d8073150912de30086f089672f840438be2895730ec61e85d90ba606ea24fcddb1bde37c46f08de31baa2bcc6e6403f950a129c53e803e893307b40da44918f8e20c2247c90b120e2a82246c4370851122e39287230661085e0008249042e0842244c6f71519121e4d4898e873b3b041ce8ec2890b27cc4f344838a7e126424944818a7a14fc0d9447f8ffa27c44f34141951a050409986f288fb11dc399838088f7229c54744798dde2a3223bc7350e720cc203ec07d036910de21b846f152511d62128a9480df0abc03782b488e724dc49c81b288e319e4544446f947a2a32236c5bb037511ae2bb8a8488cf201c40481b280a30144545439387260e540da4465869a0d2c0d2446391522a3a215c435067210aa22fc951152511762ea85d71541116e4cc89951326265c0dd85cf0ba22a8222ccec113363b0a22bc8ff120a06ea22ac1ef023e071a229c0810189114627c8570889f0cc40dd87bd105d112e47a88f1037511264ce89a3154110e649f893d0365108e198882a883b332466f441b8a221c6220cc8b1151d105e19a83dc87430e8454f4415951605dc5698170882726245a3898c882317d42f6440590de1012207cef503fa3bda206c1e90719102619c8428858b38c41628e32880f3b0476189a9135606ea202c5bf125d100e0dd87c7116110061718a9087ef381470c43f39cf207ec73d43e19e2a0f821f8c1ef01850fb61718a9087d70d0c20f43e5867210821e2c3c5074e262a1d4c3a91e3d0f861d48f1c852b0a5454743dd886a10a2096c16b025906c60d883df15190f6e544876f07b9088611083da87bf1c8c38e43dd8c920f621edc7d115250f665448679029e19da1e2c3c515110e9e1d38a88879314f427843c7886a108a1e2c15b02a619d21dec915052f0b945484295852a2ba414b43b983760cc43fd87bd10590ed676083971d850ebe4148b4b104d0ea678c81ff1e350e9e099813b0ce9)) (q (ReplayFast.packedGroup 6 0xbec5478a4d0da91b6e29b82a90ab210f452686d50e322a3c39284290cc11b5638c87250e4606ec18f87d511c11b1e38c86bf810e147418b851f83de0302099c1a7151a122c57b88df1182123438e8419080604ec099880f1022147c35046bd8e4e2a8235dce291c7d01ae03580688d7307bc35bc13703851ad602686148d672a4417f8297049a092416d46b181162a7a357c33103761f5442a46ad8f9220b2077c50901de142a355c5d51d261a8c354cea50d4f3ae476546a58fc2283c42a4235846a06d2351c4bf05e60ea4276829f07c20aaa1c7c38f153d1a860e984548d3f1c940dd469d8e4a14ba34dc255049e0b6a34cca910a6e2bc414b469789461a564fc869390562cfc416469189f60a6a347c1d308a91a3619881bb0f92084a345c7250a2a1c62344ca85094220ac32180f5162a11aa343c4f705351a1654882fb0a6d1a0e22f81530a0d19fe0e18ad7039111c6251882b01ef03dc238467d8f8206ca24bc497045119ee391871a8cf305740a1871a8cef27c433ac7cd0cdb20a4078883088072a3c195831f0a06100a335c4a10b7611aa331c31f03761f1c29646578cae0caa330ca9313e224c431f4657828206c232aca8f0f9a28ec2314653894a280c4144651950a24342528a850a0a1ddc29a464f83a2078c0e3464d951e06ec18f85030a5919160f780c483d707ac060443d947e10f4547464381ea03c42984641950a16e427f832c8c7f2a4c19e862689d72a3c51d84ea8c7b286c1fa884a8c77186438d4639834e11ba31bca070c6b27bc4f5414d9512051c567814c857f2a3c10e82bf053117b6198872d0bd918ce24d82288c630c5c177462f8c8e190c0d9462d893a08a2208c643082118ae54285010b720cb21efc61907bd18a60dd83310fae2152313ca930a0e14843e485fd0375189624583310c4317f42a5461d926624d40d94127951e140c2ab81270a51186e28887250c2f1c745968718867b265c4cc81ba847308e4542433b86760cf230ac02f024200b2307c22b0421105e20b8a948c1b03f40a541a9952a11342ad81ab03520692304c17b02fe0d3a303c17b02fe06d2302c31705dd11be0f481d3023e073221ec46f087a2a4a2fdc54705350c1e183890f151d17d612c825b034917b61c0872b066117ae3ed853a8bd305ac0b389848bcf38fc72082c51c4a381c70842a38546389a2f2ce0d1c4d15de7068e208aeb379c6fe45739b7a3742262cdbd1bad130626284c08ae33474698456f9a3a34da2b6ccf31a0d136e6798d0c85630ac466f420f841e32e2265cc9f1971130e1078cb285bb327c65942a3854615dc70742a384ea15d46ff4275848a136c6f44245848a130c6e94245848a09d415182dd1b0909161228dbe84eb12f413a85731a9112f620285711a651016202856f1a3d1016202856d1a11101620284cb19e9101615884bd19c10ac615082b119950a8610782a11969083e145820f194107ee48481fb0809178e19489268993288c30744b994a61832259ca651251102e53284c885fb298c36342c994c61822020c40b0081081e10382c88477081c616823b0966310a145c20705160bf4617440f881e12e22bcc40f0af112fe25f85788bc33afc76845df9d7a3b422ebcebf1d9d175675e8ece8ba33a5475545cd9d2a3aa22e5ce5705cd17267178e448b8f38b472245c59c5e390a2dbce2d1c8516d67028e1a8b6737746f945b19bbe37ca2d7cddf1be916b61608dc8848734f412145ab9a7e090a2cfcd151a51165e6898d288b0b3454695458399d63402005c00b19ad15fe0058cd4859330b414542078592081c60242c99802306211bcf23046d0aae7908236853f3c84793422d845a32f2138c22d1975002e116800b198108be1388ca2845b15fc14f82c9055608bc1168c6a8aff09c4653457d84e2329211bcf25046d0ea678b83a889733c1c25c45799e0a12e2276cf0109d9103e76f840e897f3b7420742f39db20bca173ce6905cd0b7e73382de87e739941f984bf1ce50fce1f98e808aef37ec2bacde509b7373c261c2451b750b066c682c0857b362c15e42a79b0e0a9a260cd830545091616e84c1098636041228d928987130c6d044c1898236ba121cd5104850a3e6a7828e84f7352c13d44c59a8e09d216ec57305ba13146a284db1aad13162628d648ae734bc2b8cd1b0adf34142b6ccf10997337425eccc7056332c4150c20f19390a2e620823a841f12cc10782b10542318c61f828a841f083c64744b398560bf66008c14841b2e641064283972e083211bc2fd046e0a0c7984237846e3ce217ec2fd09660a0c79744b3846e3cda207c40f1de612f4774440f881e3bf2179c2f31de212f477342f3881e3bea173c2e7097e39da173c3f31d090b7e16f84bf1ce90b7e1f98e8285830b0416f82451b350b7e2618da8858313046db42bd857a0b041228d988583130c6d342bd898236d2153c2a7057a09146cb42bd89863692153c4c11b650a8e15182a7048a3652153c4c31b450a8e2608db08487090c15184db1abd0a8e2628d6c851f0bcc14784db1ab90a3e2628d6a84f70b9c13d84db1ab509ee2628d6884eb0b7c13a84db1ab109d62628d6684e309c4160822f18ce0a9a138c20f192508ee11d82bd05460a3c632423b841e3242106c27b096608ec13a820d04e2132a27ac6051519107e54a8447083d) (q (ReplayFast.packedGroup 6 0x8342f18a85094e0a0a099c133033a2a3a0c9ce5d1cb6064c397c915150908de79482368e5b08bc11646638cc62a3a395c1ef03411c7e54a8447082d0ff61fe83ef13c918360bd860c8e231ef43e9853a8e1f30f406a8c3a8dbb1b744c6470b84620c4c15c4353836610e430f83528e1329442ac402f805e00b2313ca930376189c3e48191106119ae54285bb094219ac383cb150a611be62de85bf15411bde43889ef106119ae3358a848deb2a3c3e7850508c51bce3768b150c411bc61f783c08ddf20bc41884a713f605121e4c5170791188654687230c411bb654687230bfa1222375c7e113211b9e4fd882a8dcb2a2425289f9099e0f62371c82b030e20a2370c77f0eee071c08f8a8882a312a40a885568cf700cc0164141951a050433d40f181ea03c429940798fba06ca035c07900d51b760c289848db72a4412986d586260b8a363c16d00aa17d2356c3310d5a06ea037c33100dd044e7008e171c52044a35fc33103761f244184021804220c235bc1e90d6d1af675d85e10d461aae7658ecd076a3ab475a468f8f7e14ea31dca8d0e4a140c20d443b8876080230ace110bff389471d441b951a152c591855684770cc4245841a840f145c3894203840e080c11d45c38b860e022f1c283007608322b4ccc30d8233122a7ca89023e115a2a6c3810d25149e6618183198912ce71882d51c65115e54481b50c0e00d40a640f7894603dc34b4403810a03021e9ccef19ed0e4642f8696871f38c422b8e3286a3203c23142e18f8214ea10dc255049e06920f8c84f168a21420ecc4b5109d06860e9811f038d06766be82211afd064e72d83071cb904ce6be87cf1afd04be1c8838e803b0074097801d152a2a4418b8537151602d435980b306622a4417d8a8f0d2e2a24350412f952204bc17f8537062d04be54883170d0a2a3c05a80b306621a5c54481d30abe2a2a089c5c90bce172c72985cd05be1aaa058c7210d79007654a8a91003a1a6418982ff05f60e1c12a824f0d360c1c0d4855b0842293c546843d042602c42af8a8a803b2a4400e82ff0a6e0c5a00eca8d152a00742ad844d149e10845488113042610f454882fb060e04bc54781d903a6049c54489f9092104be2af8a8a822714dc18b40b1951e07640e98127151206ec4fc87c71062063c20c406f837612443e38021961a20ba00eca8b152a069c54681af035a2a440978329070e1a1429b85f5151e0c1c00e8447149e283c1098021163201bc5468725092227e454486a080df1c6438d808711b2187c0378087141e0c1c5478329034e2a340ca883b0662186c28681130c8a14b4350809f0f822a2426781b306ba18b40ce854d0bc612cc2a7406f80de186c28681130a3e14b435080510f822a2442884cf13f21b8a037c49113f22a243504021952a069c54682130652283c29b83070d0a2a3c30a871906a206ec19887c70fae0624417841910a213ec05f81930872263a00eca95025e0ca429b83070d0a2a340d38559087a086c54a8a8d034e084c54a812f06522a340d388d705c204bc0d088d7152a15641948a910a6e0e1c546843d026610b40d387230db607cc18082f510ba06541ef8a43010e01bc15782b500c60b6c010801d038e07c41e984890a9615a403980b100a606d4018834702990b8650782e107bd086e201821b065214dc1838685152a2a342ac843d0806069c0d08a0f165a290c29385ff05c21c7210dca0f0c2a1c6438d80870dc2086a1a8c351151d18565478a8d0e4a12444fc8a890d1d17fe54787250e4206ec24887c713ea27bc20c88f71541149e547848b06621c741a8c503022614a2170c08704371b741578b110fc62142099c0b90d8d04be54a81a7151a2a44099812f068a283c02888550fae084c35f81bb0e4a0c5c38c80870a3d084e391863a83631f34109412f952204bc3428316825f2a442ff8a8f152a293c2468133025e2a3418386d5152a069c099812f151a06c404387050e22144428b86bf1522293c24686c704360b841578a0f0fc6215210dca4f091a1b6c1838a8d068a283c02884bb10aa10e43f189670fba06cc2f7835306a2149c5448139030618540a682db0076084410d882e83632a540d38a8d0d7e18640d846d58dba1a840438a8913f220c441587c70f8212743728a8d0362184436a46e58376134c39284e91646152a2ffc537062d0f4e2ff85f91512047c32783d28dab050427d81b28d7f283c30d862882672a540d38a8d091604cc3728a4f025e04cc35f80870daa2a4418b46d5870e1b5415746e58e36021c0d781ad1522186450783310a220c5c0f786a1070e14dc322851f151217d404e805113f2071c19781390dc725dc4f346e1810e2a5436e85110c320cc236eca91062e0e1c157851f00c6012416d43d3953e0f4c0c0814a8db72a340ec81d3091217e454446d58fc60cba363c66115191afe04380510d7e2a4418b46bf8a3e168233ec1530911195e1fc827c87872a7c1f183c3078104ce54a81a7151a122c38e8b2d0e3104be54886bf152a2a4436a81a7151a122c17d83070db6014409980e10d8e2a3c54681a715ee237c460848d0cae1c7420c84fb025e19f2099c30705f6069c546848b00a204cc36346db834e2a342458a4d0e322374507884a8dab14dc18b46bf8daa237435f805110a51b5654a81a7151a2a4436d8a8d034e) (ReplayFast.packedGroup 6 0xacc19487e310a9225675682bd1d72064c2f08ea10b963a6422c8eca912707a40e1402d809200b2023c2b9008e0aba448c2f705dd223e2528a889107013c28f48818a821da43b042379c2238ac2e4857d0baa12fc1d4823707c213b41798ecb1d721edc40e8e3f0bce137470e43d39a4a136427083d290ff2a34245811c8cdb013c06444a3866212442518692822f045c44e88990cd91b0e66186c3198921b66f0886d1bc521f64c28b51130d21ee1ba8eac909b3b0476189ab109921d61b280ff81fe2a32439c0b70176198a435c1df095121a6043871690c3187c292485794861c9c38b48539a86077c6a0422d845a32bc65b484d9d820cdc76148478a8a18ca234ca930c021f342348b5108bd14e6177830105ea2a7a290ca930a722d0429045478a8e15240d94845830205f454f44f989f20a6a421caa10e4e28cc2ab484186520e1a012c317004920d616d87f101f11fee548831305d91fde64d84cb151233346678527195a0b723fac9811d590bb6548824705d91cee52480088ca705440dd4625949e111c4c245779c7638f426e8e1d0aed1176051845c85db0bdc176459f8f86194a22ec4cf08b916162cf85851a2e34646878ae51a051196232855a8bdb1fc421a855c822b14c408a85348ba3186c1a283310bda186438d897312e20dba2e6c7f7152900ae549836902960514015839285cf189454642c185ce0b02153c2e70b9909ee13d82a684e309c4668422d845a334a160c73b0ba10af639d8ea682670af409982c11b951dfe15e8dc68ef70af46e242df9caa0b7a0efc77b151a1dfc0ef8a848ef72a243bd8a8c8fa302ac3e84127824e2a323d5c90d10691bce3fa8a8c8c1b183454442e18ff60b82370c6f3151917ee3b486e08a571b4c27d85fa87bb2a54498894107ba2a4a1a9c0af06a500be024802e866f0e943d5422b8a562a3a10bc3370456085a21bc43708e920fe367820b0eaa070a265c4c1099520f60fa878d038d1b8e4fc86e290770ca429b4839952a119421048358a0a20d241bc4a1105d20d63e68a3b1165207672982de903325042104817809a00b2409c9f9101b1294414480b8bee14923fcca3909f91fde21080690fe11fd62f787230a791fce1a981b28fe30cfc1a081a488f32a3423c84a8892b125411443538156028436583528fdf1f3432947ed818a2aec063457d8afa1732017c121005d0ac615082b1083a149c65647999c760fce3cc8e4f07e50636661818d19891fae02783f08fd31b6436b81b28ee72a4c74b8ea11d76178425f83a9046e0f84276877305e51f9e6f08af31bc51f9654f83e9030205c23efc659127e2782197c7e1065d1f5606a85d3150910f621e8a8c8d0f1b3428d868684bb283c12e47d1860a1a4223ccb3908f11f3e68184e11a1634823b6ca89094a1db22a8ca8518261542354c2f30e761aa23e5cecb05e5137e546877709bd1efe54687230835136669384d91a06342a3ddc44d08550e867608ec3073a0e8239bcd170e6e3462301ca8903a6051a07fc0ff0c062a223dcc08100d11eae1d181b513521eaa3dbc73b1d491ed63b58a0109f91ece043829a8f631e3438947af8ed208e6282853480e701cc11c47ad80060b3c0da47ab800606ea29dc7df0a751e2e022878a8f532a2c0b98abb02e91e9e4fc89ec8047008c064462793e2189a3d2c031005205223d0ca8901fe052227ac0c30086030207fc0ff09ea2a4a336c8310cda1e823d1c7cd13e220c433b87a1831e06ea3cfc0cd00f6031235eca95034e0c3a351c91505d911b62dc846c8d3b051402e81468aa703440698a9e80eb01d40da43e5952a10d41f2455185161c3a271c1f30375090625085530aa21a740dd422f9212244c55041938326138c35e41939526138c75d85e10ee61a8a089c4e3032609046f88e031bd6044a106c20d195e2a2c5448c9b0a4e08bc65b8ccc8b97138c351457d8326172a1f9c19307e51306106857c880b04cc26042a782660a9a0cec20d033a101469b42bd82660af22d6c1330b5909c610682708f370834117420f833a0834107422d841a08b2122c20d026606741224275833a083409982751bf9130e0ce820d098512f6106819d09790ac6106819d05610a86106819d05410a2e106819d0515080e106819d0405160e005858285470834099819d054512fe27184be881f138c207457989c615e2179c4e305e5174612085d08b9b09042e642df83260b7a173c1931cb20b9a3ccc2411d211cee1208e928443150c2a281b2826b1f3c1108a8e826304c409a81a48e6f1cec39b81ba8f2f2a3436487938e4a019a3c8c1bb067a1f5c4c542e18fba0b82295c52b167e14a23c5c16f15b605da3c3ca8f069e0a52039c07315191e16124824d03490ba654882fb05d11e0e54782fb052913462688a908b8330f42e08c3a8ef32a3c70482c50c291dce22c8eca8edb1ddc284475b833a08341588cae84f309e46ea8db91b811cfe2718ebb0d5617842bc82f30e730ea427683e1046d1cd638a8b390e25081e3c686d9040d1cce399823313c11cce3fd87ff03651b3e3678a8c8e631c9428887168e5b1ff44f345e39522092c17f82e48aff27c44f5400b841a15fc2f18cad05061cb400545e384e2002a141c5271931090674389411d11083662f820d18be3184141824115190a0e07f8a88841b2a4c27a8c60833b)))) (q (q (ReplayFast.packedGroup 6 0x23a53dc28b0d42304220ecc9b15122a2c6578527083929e66ea8a6e8aff25042bf40478c0e21141868046872b11cc52d42d385960b4c54f42239b9a135c11141858322061203ac37306e20e5403a457f866a15fc5494a7783c62a7a53acd39051d29ce666894e94e327945a989e094df37ac4a94a6d8072180a535cec107463b0a12bc1f704ad13c628684f094d3115c18c8a18883b0b7420e4a2d8c0e28b442246d58daa2a42532c155028d298e04082ae92cf24344b34a5b93ce2cdc4f54a5993e224c45178b3713cd28863fe8a2094af289c7614a55883a33e2529c2c107e6214a528c41d0ad901f61a7807c89c738c471984b309c5291618b84d089c724142714a3f8ada22f251ec7cd114d28c670e8d0f07a634e4147877b1a1634842d88dd91a6a37bc13d894b1b8216d4111cdd5022501f615c82b5044601f22bccd3504f501d615c804700e9089e76582f30af108461138210945f24c42bf4a2d8882011a25ec4bd080928ae04080c0945317543db86a78d4e172a513c3a3074a06d223fc93108fd289652787e3055d259e1988966944712844154a21926228845078b370afd2886507847e943f11fc5494a1d863e1abc0dd8331168a1f1c23042e585ca2a4246dce131c4a15dc46d8e3a9437076c0a3480b8c3e202a50cc07b0fd928562a381b3097608a2509c93d05c11e9e32487a693ab1f344f889d49423079c06146618cc22a4a309c5ef0c261492505c85f063d11de23b83488cc328ec33044ad881612b2504c6191356261a503c5f9023927fe17f82ee93ef021406049f3947228cc55044e5813a02640a3411785fe27c451d84eb09ca13ec454811693db06cc28cc5190a5527a63e689f11476117a4eac5fd12b527462b9857493971f0429d49c785fe18124e1c8e904551f4e233892e896f2a3451d84b68f8b1f643e2468f8fa61a3a318c2ff0c611e9e3fe87a693732a2425289f907b11ce61b68369087a1ce23e2c9a9130d11ee3e6847a8db31b643e249b783ea070a4daca8d147626b6300847892e32cb44b849a381da0cb214bc915052d183e54a84470c1e0b6c2ad49a1806619ec0ac81488f8b146c27c45eb8f8a17aa32ac5050ca9267e48687cd1051266e25981b5130338c41678e3292fb27c43fe89ec924324840044971816e02ec4b747ad9c6238cc25987ad071d06160c28956892b12c41198495036525be19e898f08261f5c30c81ba92db0cc42a8496b949a09724b4c6190825259e34984a1092105e64868a8d0a0a0dfc250815111be238c3e3895702f222ca4b1c91b109d162e2c581ba92bf039c299493b927606ca4aec49b0a69198e39287230cc52566109823a92af214458888548c6712ec31943c98d9a0f22433c867037525560e781e3038d239654a842d087e156246dc2c51c0d21963928723016221940dd44ed8e0a1c0c4c243e189da0f8244ac42d08622a7a358c6b1152108de472823690a7239444a42b191b62ffc158477391ca1dca0c9c8e503251cfe472873e822737dc47281128eb7236c5ff875a8b9723942e545759bee15d20cecbff11b606722dacdf70b690fde6fb83f6841f2ffc10744c397fe130a25ecbff11b612f2101cbff0405107646d841c8017236c0058ce91a010a8e6fb88db17fe214c15143a991ca0ea21f0c8e507c1254e6fb8e0092a3236c672494f91b6338a4a5cdf71c05251e48684a70a6919564868654928b2a441db8317070d162e3eb8629162221422c3c5870b16212a4a1c91f096a1aba49dc4390c3e2612497c91f0976212a496c4a1093606ec21c86dc90eb019c43a492b952a10b42208558925310d4492492781e20c7c0dd81870a5924961b683710ab1244e52689310fc2263a1a4c47d06920e0244cc4a1113207c2485ca950ab22b8c21049078a8211b42bd490382a20caa480c189071523ee18d83868d3f1c8c34f40f981f603e247ac0e710a121d62ab811d087a21d2479c03300591ce607f84a88d630c5c1f6408f86d21ac41b2808f06d109d65498a95085a1564046836c848b236c6fb8bff048a15d43f382748af323942bc873891e312bc24b48ef8ada23ae2b7827a86470c8c13e48e79512074c4f889fb152618342a747e78fce3732472cf11149e3c4a2c1c8db19ca160a26ccd1109b1238e546885910be0cc427f88df871619f61968b0b063905760ae867c850b0a1407a8b4d105d04960928a8a871712a41c5855691bb2a3c3e388ae91b733643678cda91af2a5421a8420919b2a5422686d3952a1b4c2ad4031806206d2465c0510aa122b671f88ac918b1edc75c48c19526265c28348bd8ae2101245cc7d710a122de48a8536916b181c07e814885432ffc614870f0541154623381f085172ffc1458550884b113421248b18ef63762457ca8f121a141423d48ad903a1aa2455ca9105f614da454c803100a06ca453ca9313e2141a369cafb08e909fe13f82b88b831b4436981b285170a2c10185c11851224618988908a4b196429248a593162d244c648a183be051216ac07b05a9138e16788ff09c515966f7849f1bc2378c4368dc110ce1cdc13d8d211a690b5616a8564913f0fcc750489d8ef20fca329c4e70ca509ee429827a880b214c202428f90a60a3a2d5c8530b55090e4298242848b214c122427590a609d2271c4e3036922662ab84a90a66039c1c542b3856a) (q (ReplayFast.packedGroup 6 0x1a620aac3d508620552100ca8d00d6050454883171516283c20287fd14b22a4c2778a5b13f6284c119820109f6072c18b86c90fe201240f14201951a13ec3648a930eba1d0c0f784f1053621d439c879f0e461c1438183f083c7147c3ae87b283bb07bc0e6415586020774100406b95162a340a08a910ffa283c20287df0d9229645498a890f1a13e430d852b128224f421c892b0a8e08cc0df811f03a627942b889fb037e1ff4544831307fe0fa4556892d039a05540f18603029614e401d80fb049e08a40d284af00d615d400288e68ae312ec24b849312ae162c4b982128a572a3420284f9141e13bc1708232811f2a4c06880d3011e0c6227cc5170a5513b62038e99145110160a08a890d422a2a1f8c3371319067e3e38859105d065e3c289c6830f10f421a890082f31a7c37f86fd0db905060a08a85141e05e43af85450eba150c13b4179951a2a140a087690a0a243454884f3128e14d4250849b150205e44a0893d0872170414d8087030e07040de81b9029a0f2418b80c102b22a2a0bcca8d150a05043b48505121a14d45078a91152a05e43fe8a5b104a206c40f89ef13ea13cc250849b128e1b240cf81c103721bbc07f811d0e461c9434f8711155a18a43eb819709da02c427c8a491275067e54686c9141e2a543fe8a5b13f60c5c540876915121b4c04a8441149e14dc0cf81ef1515067e545811f039a07540cf884502b201fc1f8419f8f42047434f86dd0e22187c381819e84ef10e4277419f89f206ca0bcca8d152a2a1448684f30ed2141429a84a102f2069c54688cd150105e65468a85121a13cc3b486410a0a14d42508a8109361b2454a83c90f1a067c55687fd02f2296c3798a33147227bc49186f8833f2a341e4849b0da6293c10987fd0cb9061e21088d7087a24020a0ca85152238745448d2d033e050449e893f090230a4202867f03de2a2a0a0cd2d152238745448637033e34b45488a0f02821b3c5428a8d121a2a5477f87fd034e2ab40d781ad1426120430f8591030e28cc51c82770c361e242ca85990f3a17ba13bcd031d5a2a9a0a0ca89141e2a34542867f03ea141448687fd028207a45454141828215c421e8475149e09dc2ba86cb05c212020a0ca850ffa19fc0fa8a8d0a0a2434507857102821b2c170848082832a34282861b0cc21b4c527814104ee06ea31bcc29080a19fc0f78a8a8bdf0e044274187951a14140c38a8d0d3e194c2a585ef03762aa45454591950a141448680b50166128442f84b5062e0dfc1a284d10efa1dd42c8891b1246259c42b86368aeb186c10981ba8ae32a14250837f03be157c54542778dba1c4430f8480833f34b45488e1d151209dc546819f150a14144868a89079210e424d8a8b06fe077c22a42779852101433f81ef1515067e6968a911c3a067c6148405151219fc13b44058d9e391c64d879b045a160c4a88ced19f61614608828b0fee253c67b84d90b5634e41478133150a24347568a8d15123b4c54a8eff034e2ab43fe8a451a061f3c6e68db909c234d426b85b30ef609ec6ec8dc11bde37544a58deb0b6a254c70b8e290b92179c40e82c110a60fcc46d85750ae610142b8856d056230f461d85d90ba6101c0898e9914761eac37087a284ef07bc545419f9dfe2a345078a8910862a5451787fd19361e6c116895119da33ec608828b0fee253c67b84d91a5a34e414781a70f9e34d413d877f1a061b3c545811f09c22a14486866b1c8e160c2c285ab02663ab4769819f1a5a2a3454a8a2f034e340c0d681af0d9e2a444218a8b150a24343358ead13b22a9c5548640833f279c4f889f515263a6413b8a850a0a101c2dc86410a221c9429788f90c361dd40cf819884ef09dc20285710ada1072556c3130d360fb2555cb1b040909de6e18277093e376c4a585af0b6909de70e8dc31bb6135c0898dd5098a373413b8db89553186c0fa85fa954f2a342708a85121a33b42038aa71d3228ec3d586e10f460c5c2684aa79c8e326c3cd822d0b06254467d858518220a2c3fb894f19ee13642d58d39051e04cc7698a450d6236e410d8dcd0bb928be5458a890cfe07ba496ca4f0da5210e5468a8509c2283c548890d0cd6391c64d879b045a160c4a88ced19f61614608828b0fee253c67b84d90b5634b469c828f02663ab47698a951dfe2a2c42181a7035e06b468187fd145e3a6452281ef0d6236e42fd821b0c82373420385dc90872a24545867f03dd177626b8a308bb72a3428285db0bba197a379c62914261bcc0d9465f90862a3232ec46d125a1c4430f81b289732a2408f811d01fe04a4131865d0972197a540ca930cc2046c3d544999d823b0c20383a50746126231bc9ef154109de13782770cf62a020d5c9eb0c6e27d405841858fae06144c741878fae255c0c78187116506a64cb87d7131d015e54a88cd035206ac02b4aa5952a069c3694aa3810a07dc0604791817a02dc05d8790953b214c4a986158c2a0fca39fc3a306d9089e75c873f0bc23a8474c8459044d2a6e18b8536943705f450d49ff857a3ae24d3c313048e27fa0cccec11d86269c0cc8aa095330c5c268426180a2098254bc1cf039929165228a90950f00e40d081550c052a0e3f888d6950306bc16d87f1042129fe0ef847890171b2c4054a7d86d22bec1b148679bc2378c43688669347268c29a408f81fa) (ReplayFast.packedGroup 6 0xdce34d82e2869320747568a931d2e116451442df8baa1a9a16ac8a9139606ca165c90d13ea0b2a167c8e90a590b2e3be87f881ab035406442b3903a294a11ec9311525001e0038a9480eb17fc16f4007847a2a343648006808f0b54538400799361e6c116858312a233b467d8585078e30a410187f7129e33dc26c85ab15220c5c03a83731d322a4c003823d0566111c5468a8915160f9c1fd83f91b9a135c0aa892b082e154c70387ed010a340c3e784e11a760a3c09985b307ee10742b6856f04f61dfc6ec844707f6135c70e8a8d062e05541f383f9056624ac2a987ed010a021c2ac8dcd070a284c02382cb03ea1e3c06480510ea60fec3fe8a0f09de0ff44bd897912ea27d442b885106921c5a165c1551256154c2238559062e0ed47698537072a0bd4422889503b6079c10487290e321fd438e4047885a154c18b82af010e10d421e8563151a08cc27d829b04561d0416782cb0aae011c44a872909f3076c0f38208878f01d45448a8b0c720f1a1a8c81506a1052e0a58ab302910f1e5468007047a2a443fe83c715160fec27c420d841a253a27cc78d09f2283c1c28a130a721e3430d8a5b00d614ac4c189568a7325e44ba895912ad14ae3c6844714b60c5c03582af12ae021c4bf873488c700ec34944278fee253a1e3c23d151a13e45098232872b391c77f855b022637546e086b31b710dee6f6895286e708f450787fd14b10d9e13786d485ab27c432c865b11520e52159ca0f12820cd454989f10ffa296a03aca95151a001c11e8a9105662a4c2958a85121a1da4282844700ea1b3c36883c7084e10f423187c10b8208844ae4075847a001c54882b300ea0c5c2238a8d152614ac542890d0ed21414214837b0aba156c3fe87c7087a06e40e084a90456194c07f82d5094203c4373802a80eb001c2238a8d047a2a441598a930a562a1448687690a0a01d436786d1078e109c21e84630f822084110853480eb001c11e8a9105662a34549852b15120f5c54287690a0a1ce443a8373088e2a4c542890d0a0a0c5c2b1807500061a7c3e388ff082e14b2159ca85121a2a343b48505141e28ec1b389f1152a111c38587fd14b624e449b82210a6a126c2e0847302a2238c159869086db0c643f6412f825e0db2295c3351529017e0698a93066a225402f423d847a2a52278c4e11a4109165458caf0a4e0912257ca9105d70bdc1754225844a158a202c28b0e5630421bdc55d085210f4231436d912a065a1b3c65515ea1eaa19bc4291c0d0ace04382b285030c94531423d951208f43508a8a847b001c1c2844715220c5c2b1837506f62a345448a850a0a24341408a85151a08f432a42819526065c21e84350a520b2c54583e707f2047c4aa8894847b0a0429b4229888e156c0d681af0f0a19ec3074197832e2a4a100c1470f4229fa0cbc36d159e0d9a0a0c89f0325001e54a8007089a283c20287fd14b22a94549406b90360cc43098a1480c7086c36a4007941e10140a08a910ffa296474c8a931d5a326c3cd822d0b0625446768cfb0b0a2a3470e8a891da6340c2708d0f1a4a16ac77f8e4715160804202806b14be297454686c915221ff43c684f9000e10e403183290626065a031ca8d080a1e34364861b02822a443fe806b166e13e40038439127a24fc2a388f1037e26f45078a5915260b8c11e84d10922084c1ef8a4f125a021c03182da840330a418b88ab0d62080c2688e070fee36e44a785ad19ee1f3c69d828f0ef608040e9811f0d360772100cdcd09ae37642d983f703a607bc3cf81e30ada15bc13d8dc11baa044c7608ec307460e942a741e3840610720cbc4bb0ba1001e2028a910ffa283c52d8317151a10146768a91028201ac5458a89141e1ff452c8a9302aa3ab429b82e909a20bd47038db903c6373464d879b045a160c4a88cfb0b0a340c68784e11a4a16ac2d684d70b660fdc3c686c90c36391c77f8a5f14ba283c3fe8a591d322a4c70e8ed3000e2a2408f84b31302239a003c2011d823b0c203819713560cdc42f800712ae01ec1d087e3012a0aba100c5b70afa17542e58ecb1d721edc40e8e3f1c5238544a58def1bb21dec1478d3b0f9e33dc4a7820c83c7283c3fe8a5915262a241ff83e902aa074c08f8aad0da607342208a76833316cc1fb8d031a1e13846928e9915263ab470e8cf70f9e34ec147877b1bb237bc4a58e151c5217242be8a311a6a3b04761827b13560e946e087ad1baa38fc6f5881d1539065e203819910be12d44b1406b952205042028a89141e1ff452c8a9302aa2a34545806b04020c5c4a0892b03c608a426b8c9b0f3608b42c1895119da33ec2c28d031a1e138469285ab1852080c3fb894f19ee1f3c69d828f026637342d989e513f63bfc74c8ead1c3a3b4c0e9811f03de18340e68a69035a06bc4c081971b721dec6ec8def129616d42db84ae84530ffc1f48abd0aa6030c0f38229153d12be72388ab0afa381c70a8e291c7e20743db8eb90bc2172c5358eca83c72a340358a91141e10140a087fd14b22a4c1008941125624f454586c91512049411984fb095e2a2450787fd14b22a4c4a0892b127a08cc27d81250d9202240f144af95261d0c0f1808b0e710fc6198885083c70c5c544815503a61d740f781e3053607340ac8049010e053416d86450132154c302809500c7018c157422985ea))) (q (ReplayFast.packedGroup 6 0xca445580d309de2054407894106a222ec58c8418820b022c0808a0f011a201452c84871525023613d808b02020bac5078007020a0bac507808b04f60404544880514b2152432d8a8b0ebe0ffc55e83e91522283c27789410119041654680db0fc20dbc48e8329100a07c452680a30136028454886c91156112406989f50a261d441094101811609ec3af808b04f6283c003842d05d604043fe81051522123c24a84ef13ca0c5c4a088ab06a3242c21e8351045622ec352449581161d7413d448f811628845498105090f2a4436a82550c6d11f617d84ea820b0414546442d8872180c2774105800e2934507808b04f61b243fe87e1142624ec0828205090e297452f874f0d161cd438c8331085a1a940f88917016227bc52d896108fa2872243c0070116283c13d8a4d0d92041410287fd090e09bc3584487890e293436482050ffa1d043a5868b0e6a1c6419887210e4e1a940f88917123a06ac4df8961143a03a40fe80b1091e1fe2243c9e513ea27bc3a8868b0e320cc43528917123a02c223ec0e903f910b613786b085ab10e416a427b951a2a4418b8a0f000e022c175842d04f62a4426c88ab092a283c52e8a5f08fa2a2c5108a9303ee14dc04289f70fda05640b08486892b1b242244487813202740a6444994ba297c3f087fd149a11244de84870a26084c30c87810add121e0f880bf0d260bfc0ce44498ffa296c4b58619092a25ac30c87fd14b627bc4fd8a4d0fc2263c52f8a5d152a288435281f1122e12c40588583090e1124249876301fe04722c1c1bb0d16140c39e87810cbd15be4c389a50701144e42c885f063e06ec34585030f0208ac519838089b3283c003808b14261f842e08594892b217c42c8815101e1932249ca7d152511f650987e10ffa247c4ab892f0a321254425885f0b8210e43098943063e144c281847d11c214bc52085c284f710b4003808b14261f843fe8a91141e1f7c13d8495151607dc26c809b037e196c2498051062e27da26cc7fd0fc2284c3ef849515222a2c0d985c10fa21f8418b84d88927124c0f844d9810e07dc060805111b20dba24ac92f13d909ee00387fd1c8e283c04587df085a373477f8a9514423a645498a130fc2135c54882eb09ba326c3cd822d12a2160c5448ed31a06138436485970b2a026c29680d30e66074c61489fb12822a2c38782030fee33b424a894f19f633dc60984d90f9e0ac42d58d3b0ada0a3c2b7813304f616cc3bf8dd91bde252c2da811f03de18340e686b31b7237046ea8deb12a6385c2e2857d062e07bc544811f1c8e3a645498ead0d0a381c7088e2b1c7e20743db8eb90bc2172c765879f14d20064240442d84de1b52046c31b152a2a4c0aa869905ea19042168197011a1562320c55314222a7a230c7c708c20e7e438886f0161034e11988a913c9023e06880d30aa6023c44a839f032d09a630f85fe84cf099c13482e28c6f093c02b460f85f61a62301c6590cb60b52175c08b000e2a1417585430a8a10e42cc82d485d7283c003808b14261f84542890d05d6126c0788a8c8bff14743d844ed9d5a0cf427645ef950a116c19e85010cf9166e0f886a500a20ca40604495951a141411087690fc22934364868705d621d439c8233092a1d8434f86fd0f89153e126854e8b33187c4b54595949a24ec2c8c51b0d210bae52682ea8ae30dcc0e6454f824223ca240ca571d810f2648887f885d71b6449d42ad8d921d820d1c51b0871067654d8a9083233484475418785d62a4207ac19d04f503c63d78a8481172a240458a8b0d41037e54989f10f9a117a045ca951516022c544811f0819022e54a8007149a2a145448a8b023e283c5488a8d0a0a07bc0e185fb0d9e064454280f5127e24f4003890d15122a2c548894112622a3428281ef0bf60f24240845503aa047c0e186cf12aa29345078329155a1f840458a0909720542045c7fd141e022c04385150a36147c19888ca81171f840f78a85151a17ec2828a93121a068c0f78a85151a17ec282808b01e223d2045ca93030e065c045892b0ab202541568a9f01be19120d1c53309420c7c12080bb10e6287421a89a9032d06460c8851503461c8c30c853d02a61f844c344c9905e2d3441344b9887a065a1e4ca850d0e14d424d843881eb2a445428a891516047c0038a0f151a14140f781c30bf61b3c2a783c901ea064428a81a30e46186429e81531149068e55687fd06621a920c8c6cf149a081455687fd0fc21a9450588e081eb1b3c5468a4d0972132407a8a4d0e1a15c207ac205151a12e426481a30d9e2a142828a4d01ea14e429e855700ce0b5407f82631472038c0c8457191aa2612264c3290d9e2934109868b0992021c46a851f11062614028861f12d9132652686cf042603d438c44b98d9e2a145468505149a02ac04d8105040a03d438c853d0aae019c0d180ff04c628e425c8191899213bc5338a6081eb0ca45428505149a243439080f509420c7c34f87d90f8e263c4598a39123a164207aca850a0a2434299819101ea039c2ec87eb0ae10646526869f0cc61f643e384830ffa263c0c8882e8b23245c22445718ffa07c21e4c505149a14741e4859b0a7e1cd430f82d48a9f2a145468505121a1a1c29a849b05aa187c4b545398c3e1b2c38b452d8fc21f4a295c43508410f1e289852e872b24c454984351031) (q (ReplayFast.packedGroup 6 0x29cc681879b045a33f468783d314ea2a346768cf70f9e15e43bf800b0b0a04cc1fd8dcd1bb216bc6858db90aca160c6e083ef1da6391c70e81010bda1072009ca8d006628ec0708a95066a2a2c544811f088e004c3e689f10ffa023454481a103dd02365428505121a06c433b882910b2129c2b985590d9e0d7c1ac88a10ca5004e0098a90806734b45448a8b0a4e326c54a8a7b099629cc681879b045a33f468783d314ea2a346768cf70f9e15e43bf800b0b0a04cc07083fb1b9a37642d78d0b07de3b4c7238e99006636e426b8dc10aca37542c18a6f0ade049c26e85c51dfe0dc419b857d083a381c71f85ed1c22207433c87b70bca0232093ca8b01c22a2454a833515220fe41f3811f088e115418b895503aa14dc0978077070a0ae2019ca8b00662a42071ca8915162a5454680e107f60fbc1fc83e71522047c023800715260cd40718a8503de1d0422a89550bf6075409787fd06222a144868a8d0a0a2a4429b82f1088e049c21e855c824f049c0a8822b066222ec45f885481c72a2439540e181c209cc137838681c31ff4546801f15162a240ac887710f229343f0893b01c60364070884b10761cac22a890f047105666968a891516149c64d8a7b099629cc681879b045a33f468783d314ea2a346768cf70f9e15e43bf8a451b72370424f84d71b9a3754537856f001616140998ddb0b5e160c7238e1d1c52172477f89451da60acc2f6841c820336e42e186790ade040471483f30b92179c750857d103a1edc0c9401f928a022a009ca95088e2a2408f833507ae1b4c10b82290ab20b6c00f835f002500ce54a8447151a2a2408f8a93066a0f5c36982170d2208a43b086cf05b6056454280330a0a1c723b0ca89023e2a1a3a0c1ef107d1cde20e85ec844736e426b8dc11bde160c11145eb9c3a36e415985c30bd6171a159cdb90b8619e42b781011c52179c159473394da2a2238ec14d0f4221aa11cc1df047117766818c9b0f3608b467e8d0f07a6002c2c28d2d14ea04cc5468ced19ee13847238a451b9a340c6dc85dc847308e45424711825a13c2088c71302221c6a108c24f042119e66e684d713a1044608886788e1b218c4324631849618c2381c9410e051c2e54882f5062214da373c8dd0dcd1c1654885f50d611c0e19a8a1e8dfb33dc3e746fb8ffa259a0a7c153029e07f21b8ca93066a10d420b8371032d1bce549833512510cde54a83351c56384422383368dbb0c5c29b4679931a1b7433c81ba8bdb340c2f644d9951a19f45428505121a06243b486551206136444c46e7950a2a343b486c90ca6217c44c46d9950a0dfc250858a8c7b014431e46d7810e1fb2368c2db03b91b2e364851d0f1a255c245871885a70b4c54446558caa2a32353c5050ed221d2348c43d1249011e02389448bef17dc19e42d39c6238cc259898105a6076c3068456899b0b6c26646878662162a33ec503138519ee0d781ad0be918a61988629096a0d12335c9fd1326141a331c765065919763bf8dd88cab14143b481508c9b2c7c38e42cf8a020b3a2fbc50111d222ca15bca4f056e18921a4c57d06910ade3f18713010e0ada22fc1b30c3a17dc22f464585b6074c0e646338d921a7c08e44f18a0a1da423c44db89b613c2155c6c90d3e1bea14fc29f055515464b88790822f1f3c2bc4047808e18cc4f88a0f000e2a243a387590ebe2a3451d85910ffa296c49c84730c6e13a437681170662154454580bf03ba1acc34941178c6e2a4422e81170d3118de542890d093603c2319c63315121a8454546339512001c5488a85121a18dc36781af035a2a3451d82eb0f561b8418f87fd0c6619da31bc67f03de2a2a319c78504a1188657f842083bb074c08f81dc8c27080c16e457f9bb20b9e6f78548808f283c1738a910afe1ff40238a8d09f611f40ce461180720bfc054457f9512022c50782e70c221ff42bf87fd03a6071c0fa84cd0d9e0072308c1250ffa29c2307c2db039917c634f854a85cf022c0038a0f150a24343e689f1151a28ec28287ab11d217c43fe857f0c1e1b3c173862103e220cc072831e8c1f111c2ad45f187f62a2a292c9390dae17c430885248c071b244404573888e156a1bdca6f06f621b42b98737117917b65468ced09c228fa2f5c56f1c51031e04080c6811f023c54945e1949a1f8443e412f825e2a4a2e5ce2b1c7d01960f880e50d2500d601a80648b87131426b8a6e80bf033406880cf00bd170671588ac8b6b150c36c412195220c4c1f64013951204844d040118026004441a45ad955a2a422d5c93f0da2184a29fc7ff0a7e18ca099c5ab0265090e12181328b2b16ac2d643a9848616b214fc3a9053d160e4a585b48adf252c70b454992963852138c27112a108b61168950851f34ec1474513999e253a275c8df150913664938a8e892b091c448448f95062a521b9c3731521018e0318a90890f17b454a446588ca2a5222ec60f152109461288a9088932a6c548442d90ee17aa212c947150910662128a948823026c22e43338666048c1e686f087931df41e44351926a202a175c655151d0a1633e8a8484f703b414242638652007c20041418dae24d430f8410820b03fc131410191b61de2069c81d1c4a1edc046ce3b0281022e54682eb141e001c045827b020a040406d87e106de20140f8808d0cb6028c04d80a10ebe) (ReplayFast.packedGroup 6 0x2a3467684e10d1213cc67b87cf051e0c5c035877b185237646f780f481973764065410d8e8e1d0c4f040ed816a17f41554035941e004c4a28a210ffa00d41378120818f07bc51540ad8eba1d7c4f04035951a2a5450780130d9200d454287690a0a031c5458a451c8e25140b18a91015a0c5c076806b185103b626b8dcd1b722a242938c9b18220a2c2658a731a061e6c1168cfd1a1e0f4c6768cf70f9e0a3c3bd8dd91bde2a14270800b0b0a16542d9890d141e3bfc76980ed0132043421c875d0ebe2782076c4f301e203b407a4101950a12842dd853081eb38742c18db91d3230441458a85193632bc20e856d11d637040658101080e12f42e98c3a815b026450780ac8197387411140c795263ab443d83350e7102b65a780d9150a14144868a93141e0cd437986910dcd026654285450c6d024619a892a806b283c0098945144200d2047c7470e860ff202fc8cf11a21b2a01aca8b006a0fec5468a0f0026058c54889450ffa0c5c0358a91152a283c0098945006a1bcc7038a8b07f6135c6e68a8d09c2340c64d879b045a2a246768cfb1a1e349429386c915260cd41fc870b02aa0f9c09781e711ca21140ed805f04121ca40948c130516132c5398cf70f9e0a3c2b58db90ef637646f78549062e002c2cb81330b660fdc3488e471dfe1c3c7698c290c82058465782d3097a03d40564035952a058c548870b128a1ff45498a8902aa283c0098a8b151a1b24358831701321e340358abd07d20ffc133825504d6023c57d87f10102059c22082bb05a20b34048860706c603f40da83190069023e13a808f153e21140ed81e70412049c065409995220c5c54a84490d621c2c5498a8902aa2a2c0cc8abd07d20ffc12a864112561fc40638a2b013a02640af8a6483331ac40b187fd141e004c54686c903322d3c52688d311921a9419782050916014419887190a0614bc0fa80d4833315ac4a28eff15162a347698ced00ed0656526868b04260cc40f886a5017e12c419481bb09a214dc3e3890f105d059e2a98a9f03ce032a093c729020f021c30b406b8d921e3430d8127035601ac2ce819880d71b243c6861b14be297459b806b123616942d483df0662255c2c584970362296c4f781a080d72cdc52e8a5f0d921e3430d8195020e16841b7884f0ba2059c0358a5a8357078c48d85a512460f7c19889570c2e06ac4b989770e25078e30d81950c52021c2d08213144a0dba0d8c43912e625dc10340779c3a340c64d84e11512149c6148203099629cc7568e99152633dc3e7811f00ed0686058861683331e34364861b032a18a42c785ab06de059c2a3416382c62a14548870f1516251400f83e707f22a54023805f07f6135c6e68a89151a13846818c9b0f3608b46768cfb1a1e349400585970a4e058c609828b099629cc67b87cf051e04cc2d986f31c0e0fdc77f8a9302aa1ff47238a0f00261b2419a800709ba3b4c47286910e1619f40978845195e10740ed81e70ada082447587290efe37646f78549015a12f4614878d0a3a247c0ca40ad9d3217142be84d7151a37346e18dd514de38447158e3f06ea20741b487b701fe064c2a58ea1015a0fcc6dc8e3b0cf217920cac3df0c51058e00f8a95008e2a3450780130d922a4c19a87690a0a0dd439c415985ea0c3429b41298d4e2a32093c8d10fc21b2a071c4a10a6101de54481d3002e2a446e68db919361e6c1168cfb1a1e3494147877b1bb2391c00585970b2a135c2d98c29062e07bc3cf81e3090215b4475822280332a1460982a080272a2c00c83ef002611fc5228a8b00320fbc54a8eff07f6340c6768a890a4e326c20284cb14e633dc6858d2d151a13843cd822d19f6343c6928a750f9e15e43bf8dcd1bb236e42b284d71b823754537856f0016165c09985af0b06391c7698a931d320dc419b8e070b9238442be807709ba38fc40e87b703263a841f98e3b0bca19e439b407780322a4c0098a8b07de2a543818a8915220fe41f384470ab20e142188455062e158c0e7853700ee04ba070c81d09ba38fa00cc01904e609bc1f640199b9a391c4a28ed3003e33b45468a891516149c64d8a7b099629cc681879b045a33f468783d3001616146968a7502663ab4009847f09ae3a6400c8a850a0a243477f8a451b72038429f80d90bba06647608ec31c0e26ac4d4888508aa11b40ef832d0a66164c12040e1950a2434546850509ae1ff45448527193629ec2658a73185207bc22a81df0cfe1b3c0708a4d0fc2036424d85350a66036c0f8884b032a122c42e891d118e1c642ab81631472197a070cd2d151a33b467b87cf0af236e46e08c11150a340c64d879b045a33f468783d314ea1dfc0058585026637346ec85af1bde160c7238ead151217ac2ee85ed1d823b0c15889ab135212aa06cc87710f229343f0893a80332a243954017802e0062046cb4f115d006600a801908ad00ce6f7858280272a2c07083ef1da60fec6e68a890a4e326c53d84cb14e6340c3cd822d19fa343c1e9800b0b0a34b453a81331c8e2a346768cf71a161f3c2bc877f1bb216bc071801315263a5c51d8a451b721f344f887fd09ae37042b28dd50b063bfc537856f0066137443c85c50afa10742f686791c2638ac71f881d0f6e064c75083f31c761794703888b1052036418284730252037a019cd2d1512149c64d8a7b0996))))) (q (q (q (ReplayFast.packedGroup 6 0x96412d8a8d03420b6c0e783e5152618741a882210fba1f0c11c8289149e1114223844101a20f8c0ca86230e3611944c44531862e14da232c9970d3d0a2623a846505121ee2296ca910d6219ec0ee433b834a0cec07c45198c3e2184374871a83b3217c0ec43499d2e38ac2e482bb0691142e50789e089fb077c0e983d889f30fcc278c2c51c75136e323862c89b30cb427f8330896f2a54310847484cb129c132882e89632a243178508893f243451a8a010ee213f2131c05104c6212a196c32d1061125e18b8536891b0c5413e40d18882034223fca8901fa05ec0a544738a82140448685b9094a1dbc2bd42ab85ee0aaa138c271198608b43cd8c9b19322b74662447195162a240c186c486132a3c487830884bf2a1401d825e88d315c4548402180421bba05bc0b5016d055e0ab8a8888c311c454440ed817a03b222fc63315190f6e51d89d4866f0f6c54240af815e0cda18cc09b06310c7604d831c82b30564548403587a200d222bc611150910ee43c8590886319ac54942cf859e2a3a1fec57315290fee3c68602802321dc4e5400f801e00421fcc64d0e3501760fa805c87db095435a43e990f216d21f3c8790a310c8610b8320846b08d471843db8b7a198a1eaca050c690f4e507897c873f293c24641f383e6112a1c2c1df0ede07221bac135075d07ee476891903f50d6654489f9094a0f6a19bca89099e27e419b42ab95121d9c10b82fb150a0d642528221055620aa1b8c2f905e221121b3c3290a6d0d8e40d8331102a045211ace33096608d2191c32315190d6654483378be61db209fc31b009e13d2016ca8b024606940168049027e1052197c3310ffa288c346432d961620b2191c4ff09cd0c764028233108d0c66507852c804f05d4013816c847f08fc4f2430381ea05be56a816e85ab250419c8a0f0e590b4e0f880bf0d250b4605886c90c2d0aee1628e3e82d705ac54642918ac20c742988073042e0a4215cc8fb15210ad618b8a9085670ce40a08a928563293c2ad42ad80e60a42155c1150661016602c8148814b0294053814685431e3439a423f96aa278a0edc1db10de08fa029ca8d0aae0e7c329404380a6010c15a41959516047c0ca401b99ee34441e940158036005403d834f056909ce5468777135909be400840084d728f4549426981fe077c01d866f0289099e50d8a8884830c6c44140cb9b9a1dfc065423d862e17d404087ec8473217c41b4237821e185a05bc0b70942241a066c0cd1431052e0a58a88805b06942fa802c84572a144868450845336e433c4223950a14040d8421786061cba02ec0870b46030202cc05900ba1ea2018c14d0d3a00c2104c7fd141e1f8448f884a840f0f5421d41e78daa094c54841e38cce1994414412f825e2a4a0edc0b110e208fa0d8ca85121a129429941ab860a0b520d0c1ef0c1d03d60fa80f483331e341564195908a05d20b5c4fb096d059e24e869282c7225c44d802082c324343f7412f947604ba0abca8d0bf2142c0ab811c82bf17e4319412f9526280c234412d921a12941d74127826e0f02081c49d07b1018618289ec80b7016c03087a881eb188c0b640d98e2a2cf438b40d1888a2a7a049c4450645024651d845e811f0c4c177408b99da33dc26d8a8c811313c454640779a420a3a035ce07046d017e1198276806b27ec1eb823d14b5007e4c78b2d1315001e3fe8006802729341344007800e251401a89fb141e004c5458a5b003e0fec045893f060a017c5448035141e25144fd801314b62a2c00f83fb12622a4c003808b10f224f411989e514ba297c49f830507aa2d3c1ff8abd01122a444a08a8d00d61b24526878d0a3a186c2a385ff11e2185c10981bb12c225dc230406b86361c2c495864080bf0264546401f941e251401a8013003e2a4c50789fb1262296a00fca89006a0f5c003801f10f2283c4a289fb0026296c54686c900ee283c5458013006a0224003801f15120f541eb8a8d128a27ec03583f914b62504472805e80ef2a1404c890d0ed21414096887f08f22234418405f9522233c464805f06de014418b870b0c8101ae54686c910f221dc11989e514ba297c06c8a4d032a1e0439e88d31192112410286a510be217442d84d30cbd011e3bd857e803f251400f8a95088e283c009803513f6001c544804715160fe452d894101122a34364807715262a4418b83d513f6296c4a0844905ea04bc0be81db01a2079c104872900d501de1b88559087a1362035c6c9149a1f844bd86cb0dae1c5a003c3670ffa00d45078013128a27ec52d8931141e004c4a2803513f6001c52d8a95128201ac2238559012610f4546808915122a2c07a8a89006a2a4c1eb8a0f00262a544a2800713f6296c4a0806b088e15640488093087a156c3678a8d15160fe4044810300ee1c8c39287290df62a142a9870b011e04ba07ac12715220c5c54980911282111c2ad86cf151a0fe42a9870b025e21140ed81e704121ca407a4127950a026438840f5870a25ec4ba8869055d023e42284f880ef023c2ab406b928a001c507803513f6004c52d8eff15122a2c2938ead12622a4c1eb80f5141e296c4988ced151a2a445078eff1da60c5c035807681eb373426b8db919361e6c116800b18220a2c2658a7319fa16146818d0f07a616542d98a85121a296c49f816b0442391c54889311da6) (q (ReplayFast.packedGroup 6 0x7e60fc844504f913c654882f90a6d133610b853688f727ec1e6888f075d11de548831705d110b654c8a90877717642e9806e86bf243c0ce430f8bca15da170c5690d8601ba12bc04f04ad09ee4a0830e84d328ec23d419b9c3a1de20b4ce09151e17942784161926610b40b482e082af16d442541158a061c94474852e81bf128413d853281532a3428189b480cb2a142528114807b1b243c6861a8077217c032401d84961f341d883bf0776274c4e289db151a28ec00e81df007600740ef8a8d1476092c1d883bf138a276c42f8859007a00740ef83bf04b6096405489c513a60efc1d8824b003a1f3442d819b151a28ec52f8b3b0ec6037c2e883da81bf0cc4281854b04d20ebc487819c8153071416d8a94807b2a140b0899f0a0a1da4253814501fe071436785f080771a4c418832d121e2a14134803b01be055c3b38a89028a0d7c07d85f5015200f42104157877e096c12c81c505b62a5200ec01d0c5a00743678a8b0d71007600e8a8d1476155c24585b081df297c52e8476803b2a545468a3b13a627144ee89db0a0603bc00e8a5f14ba055c23b83310912054c1ed415793b627142d7401d951a1414542850304960efc1dd825b04b2133416d8a8902ae070c25181f511120072077ca8d0a0a2a142818a9514761f341df825b04b2274c4e289dd0dbe256c31684cd01de0cf2316c6c9151916c64ed824b138a1f34418890f062e14da2d7c24b0f9a20c4487819c808701ec02187ec80532a2c42281230f51008e01480228a972a342a584a90ed611da242c931090908e648682388b4b280c35645a19d2e3a840c94405845a09c43cd84c1195a101464c44b184960f020baca8b02ee18f40ba446b8e0e11aa04dca890146026c501849d096107260ef87670391153e18b80c482df24342f6416d82de05b2294c43d0a510426545811f0211142e54882170d3107960f28a9684cb04d413243ff887a1082049c3ff012508d65428a93121a1f3431581010d0606ea0f9c1f30469109e54a842112820ce4285441d8b5e16c43f38dd886e733b400d408b86e630a4101842701161072280c7fd0fc20044280453f87d206aa1b9c37318260a2c213808b08390dce1b9820d01161074296878d15161b3c5488a8d0a9e1ac44008a0f0a7e069c30d85a10662162c250862d122a06722d0ca0f0f1a0f7c2d585170b4216940d987dd109518b650783310b7620ac2d2891b124627bc4fa82d086e72a4418d837285bb0a2c16e454f95120a2c60882ff0a9e0b6c124860481db1da42828a3b01d9027e04f80c88c4f194c32f88f711b91846391848b0c2100ae09a802a8c430cc4308ca230d7d183e54987c9132e0f5a2b5c23910be12842b545798f860f5a296cd2d0a5a15e2306ca910bea0b8a218ccb714e50a3e296828e87af0f5c549408b951a33b404581a70861180e36e8a908be726245aa89868bdb129437144c5952a111c19a842886f713141bd45eb9a1e34922eeca95088e15722e8c9af13662a822b2cdcd09ae29e21bdc56506f5164e12985928af714142bd45c3949e15d2236c46d0b210f1612983c48b7b0cf400f43eb87d62a52084c10902f6154a2ddc7fd0c510c3e1878a948b231da42c845b993a6275c1fd45098a122a222dac0eb10a916a63b480408b471b24370459d8c32266449889888a1f2a24252850e8307060c3608a888a0329341f4893a878f14041e3459390022962291c6230aa5141e50789e087af141c593852286a319641a8434f948e1e54506892080fb0c4c03e403795120f5c544860d0c120d3c01b814c86af24341ab4027804e06d22c8c4ff0509163e50186010ed9118623081ba8a5714ac54a457f81461054028831c8a7f196c29f44d5843e1352108c21904210f1618986a287731f741e283b88a13129428443c78b7223a41e3416b951a1d9c0b545738c4e2a4a2b8ca93086a289c2b8837d01fb03f40da45719526087439f456b968220aa2b2c7e714dd0fae22383ea8ac72a1432887770a0a2c840d842a1854226dc39a4011927a00422b0c51511d2238211dc61b042608ec2c54553951605d455e81768a6319241058893151514b60d38a8d19da1bf224fca89023e1cca0d4ca0f035107fe51d872711fa26c40ff4497951e0bec3c340f9835a03e2229c68b066110c668184e111dd0cee54a82db07c900960408024861710d454a4309808a0322017c6d104b600ba144c24b024d073e0e786b082e301240b841a19522100418b403f952a00fc0d381a1007e2a540d3846f150a150c2a2875d0ebe18741e941a195261134369419586220bc429b4041951a13fc3cb403f952a1d5c3a287510ebe04ac0ca8a8f05122a4401f8a950a5900fe54285410a8a150c54c8497042e07bc358880104b2096c0e78a8d05b6068428281d5087210c45428a8f151a141418b8339125624b436984210426111421e84e90952259c07f8673067601fc3d28309108a0c2c1008041007d0cee22980c50676021c298443195261f3424f8a3b00ce08e445784310e421a7c47b865f142e1542298c6230e690a260ca8a8f152a1d5c3a2828888cb2a44129812085130f345498a8d14761bb4274828910021ac2144c3d113f6259c2968a84839f0d0c12c825b05b60ff20caca910a622a543ab87510eba04ac10b82f705f60be41788a850a8a150c0f786b11002) (ReplayFast.packedGroup 6 0x245429b417b951e10d4527844508821cd4311817702f605fc0f542c38d92113454783dd034e0bdc17684b50586113431a8a930ed218e44f8839e85ef0b0c0428a9285db2a4402881f685870b0c54781a70f750b0e5478a21152610d40d3841883ef0c5c0fb42b78416048c28442af8c7e183c2e1863483530f145484055855e2d0417b400d839606a409884350626150c27b876908e22a24006834101f2015421041a585da17b2006c31303960694006821b07da205c54284f7094e0d8429a4015802a0b0c15b44c78ed22a241ac89f9094a17b4157869f0376185c27f810f0a650d3e52e834e892f33b45284471894a22ac285853488db245417d80e3073d100e526821287ab24c44f885ab133215e4110439f8c1e13ac27f863e87071d643aa823e843f209410f4349817611b2155c2ab0a6d0bde0758836855f03ac511424d816a02e431f41f783ee100a123c247024109263f08a0f131e050c12e40578492093416d8a0f0d9224b40c280570ae90ab62a8869f0c2e021c28685bd12de1f8c5278317055d014e3a48052843f2a3c41182f7043e0ab429a431d8e720df404642fd887a0236547890d026a023437a416d87120e0c0b64277941e09da15fc219032d0aee09a821f065909e6484885b105509c640a832110a9024654987cd0121089e676801a842b197413c42119b820fd20fec5a90b79061e1f381aa819f0b9c1fa865d1b8237340c38db8812f11fc0678497012e0322029c78d0e9a014c3a9831c810b2a24300835480a72a4c0298211023e1d3402881f500a62a4c5228db90ea62a3c38f8a0f09ae1ff454a8435195e002c61485b5196e12bc138858515220c5c5158e091c8e109c04283870b6207f42ca828f1da613bc1ae85911282022c1fb8dc107ea147c2d682bf151e0b142e28e091dfe3ab470883491c560aec214881d042a089a15fcdcd14f108465478a91062e2a243a98649141e2a441ae838704b2096c19d41fd876e1b1a0f5c371057d021618b808503d506a619f821080a71e340fa876900a224343a880e700a624c451d87cd0f1e027c04c8261098e0bf41cf81f515220354076878108e214143b48a3b013e1e3c498806709d61bfc0fe83d514ba189c0d443d583ea035418b87010dfe0b2c33d439f914e0b242f74053952a1d4c02942c994ba0b2a029ca9100a21d4448680e703ea027c04c8261098e0b2417e8053087a28e406a831707aa2504485839f0cf50f5621e8a3903ea14143b4809f050a1e3c06a8a8915220c5c51580c90d621ff42ed83d5076e17d412d8679107119ee2828769050a1e3c3c081f50192017433585db040a11c40dd81fd90e207f233cc05502d9014e0fa85050ed2027c3c787811526035427584a90aae1954238810503c2196449f867914ba014c0fe8627141e05e233cca91062e28ac382867883fb27bc502899d03f919e650784ee8ce7111c19a85588c4f141438f86268af7203c52d43f58b4e0fd206ac4a5121a194406a857a813f027c0ce466f8fba007a2cfc221099a167a284c5091511181612582f70c09142630085088cdb283c3ef40e781ce03942bd466b8faa0f4a071c0e701c5199e043851e8cc7247448b82d08a931e3c3c089f284f30b9c13c8548844f0b0444e82268cb716c4677801a88c32a240b784608af71da42bd45a98b522a32119c1b304662182326c1ef0cd9177621e85dc8c8f2a143ea84ff0a650db618b836c89830a543c18217101a2a12199c5f5066512c609b86f088db11b4542442380ca108a187c0e5105905a6187816888af115c542427d8e3209f438b420f8e1e083c2578077051e342c0ee8c9909810f461e884b08b0700cc08985828c83184c52843f585ce1524089c7e71ba903862be811305be387407087b6824f094c1fa8126838b077c3b381c48c7b2a542268aa48c6f0ce41e045998e3203d406c45099512280c2844309819e0c22289c941066a1662145c28b0a2632bc16e449383de070a1c9c393092505b60b68a8a8c6b10f423a44af94e60a0c1014227857a089c3b942cd8626091c25742c7917a294414184ca844b181c1128607058e0b3442246338ea61d64389458b8916162a0b1c38102c5073e54881cf152918be16e8a508c5b1c3434f42bf8f0e0afc02581b48c23342c03b42038406144c657861285d72a3c3e68a3b011a0baa2f8c7250c21083e2da820e8a9337c42a4456f9be215ba2c1cdf10b0517466f7856e883b1dfc20e45a78efe376a2c8c77b083909c61388cfc801709c4005422d845a33ea2b6c22d19f914ee116800a89971d6c2b644c18eb633e2145c28b099511ee14584c08407080c26542639406174206fc0df15090136026826288d724f429d41f9864e07e21e5c3cb08f509a61348a8e87a71644542434f946e1ed207cc34101f10c7649883d2822b145408a431988d62a12057ca5f069d004640180108143028418c40a381460c72055c0ab015d10ee366843a8413169c10445eb8c0227a22e8c601067a1f3451d895a8b5f19244fc823e880b0c5c5514243880a34b42d78cfd048629d4676801a8823202420845b584061302208c4bb082116c668184e10bd516be0058cfd0b0915de614870f041d152e555823a83ff28340ff86f888af074c22b453b900e14ea181c0e512bd09f654581f50c460c0a0c3ca91048e061a038c07106d5))) (q (ReplayFast.packedGroup 6 0x11fc42f814d13f6118a01cca890116077201aca91152a2a143fe8a8903a6047c5478a0f08ae00e401a8073028a099c24f80ff030203f45498155152a1acc268830d01a21b4a07ec9311476043423c40f9862e14da05ec767016a02f40af40eb808a1052064cdcd0cba0322073c851131e26140a1836281cb176418c40e3803a2a52064c4d705cd02fe2708d0314aa342c0c88ced14a1025e52880c880bb100c02e8204803b00742d6809680833bfc547819b07e60af4020885280f333b425e401d812e069c542801d151e2a4417d819c80831c7c2d0401d941e24c4548801d012e1acc542401d93e21ff43e68079003a2c4401e80e30c5100763e687fd144227c4507893106be1ac41d7801d017e0102071c33d07b501063d3804081ab15b41b9828e819322f411440c7903a3bfc51440ad94be1cea036c3ef068601b204bca21012e1f3454280ad01d603941af8a910c62031a056c6c9012e28ec0568a8503b902b654487670c02026c0b5863b0159031e3fe882e815b18741314097812e2a42052ca0f1225027e36485150e4a166204bca85151e0bec224408f807a1b243c682ae80f303ac187406d82460f42020c67510520984256825e802b08e43e08220801701042a18545001614143b484390d92243403c800b0a0a1da4216801513e203b43cb86fa802b135c507842d1b72002419a80410a8230a42da853b0016005464d82030ada161454486c90a8a150c21c8e471dfe2a4428287691d3201b43fe8a0f085a002419a86c9008215142a184391522002c28280530ed2014429f8a4d00221f8432c85ab0c3e08cc4c880ff072e023c2a081f6811f1a2c28c896713f60c72036ce1d0d620ff4339871f044e022c147843d1c0e16546e085910caa155c10885a70b061ca4714810b0b921eb42be8e3f103a1edc04781e10c3e01b46e68dd514de38447128e3b07e63a840c981cf1da5023e3fe86c90ce610f432a87690a0a12a400a85450a82088408287c10c1608e4205826080f32a4c3e68a3b13e21ff4460842d0cee194a020c00b00121da422387fd121a039c3648a4500f207040dc8021152601043304021921a111c2828335085219cc21e84a90ca603fc3e388dd031e008203cc3fd0da60fac25b8941152610f452c896504d501be5448c990ad2190202ac8bd06f5002e3648a8f0012111c1ee8a9100162a4c037842d0ffa0c5c1ea89f1099a183c02a85a9037501be0058a93151e002422383dd152227c40378343144101be00487690bba11b418b853680172a3c0048447082d0026004800b002a2a2401f80090a86151421c8a0f0ffa02b2036c84904da086c312828080af02e41098407125a022c06540158a86151425289f90fe6200c2168356801b07bc0644009952a014c005800d0d921da43fe8a0f121a039c00a84bb162200f402b80530016005425d890d01ce003401e86610d92283c2808a9105921ff418985ad048e048434c86d3125a09b422282130aea01bc37d80050f8e1bdc54489fb0012047c2798155014a0bd451640578c5202f42d583df0a2e117c21c81b302a619ba00ac053001600343648a910ed22434073850500a207bc18b80d5018613d43338a890c2e0f7c08f869f0e4a00143308607148a027c37d842509e627ec0a480dd01f900262df85810b120b4452f8a0d0011003654a800d001624340738051141e1ff40d38a91002a1014588846f15120d640f384730c5100563b481a7121a07dc31588cd0cc1003654a81a714422334549400b952a01440058541152207dc18b87fd0a8a014c54c84cd001a015401885a9067900365498a8f001600342048445149e0ce44958a910a820c5c29b82f108ee13340d08a9900a207dc36484f10ffa150c2a28053141e10e41df83b1076e131c422805704ba04442098015000615c202bc0510c4605ca006c00b0ffa150c2a28a0f087202b2005ca910586014c005800d097612d401e833d00631b24507893106a2244c00f82ad00f100360058a9105862a3c0298051062e2884364800d0cce0f7a007c6c90061003618b89f10c0a16a445b832e80172a3c549800b08122a4c005833900a60b0c364800f096a00f45888a91149e084c2ba87d7141e16e42dd801f024e06a40c583ca80170b0c68184e1001e32bc0058597096a2a4c01e840716222a3c21a8e9915221b2475680531da6283c3fe800d07ba296c4fc8c9b041a1e6c2b685b11c8e01b412887fb00ad01b66dc85951dfe11d42d6808b051e18a420e84030195003654982c300a61ff4507800f007a12d425d8a910d922a3c0288a4f088a1104109823b0aea0c5c424800d0a1600140d2843912762a240888a5b023e188c4fd80f9092a113c25380970c120dc43038295011e01b410d409782ee06dc0a3400f801e2a4a018c725046e0f4a007c03100a60b0c09b8a91062e2a3c02881ef018e0324333809703de293c0bd873506aa188c0078704812f10ac0d68704801f03fc007403195220c5c547843505861b2402980510ffa07bc064866707be00c440c893d07ba07040bd8a890c9227e415540318586014c364805115220c5c3338617091607bc27a80c90ffa283c54784350ed2296c4fd89f91512047c04b821f02f6038c50787fd14b627e4544811f13f600143eb801f031600c42858270806313242538031037211d2071c69f01c6) (q (ReplayFast.packedGroup 6 0x1e34282803f0ed21b241db82970ace2724279833713460d140568a45079216fc316803480e31e3454285050ed21b240018a95026e18dc144880104b2096c32c89cf05b60054038407b952a2a4c547852b035a06bc3824071925a08ea006ca850a0a2a440018a89007e2a4c1e68769026e03e410b8285084a268c0388a89001a07bc15a807b116a06d2038c5050ed21b24002845f0ca61a7c07f843d00e204a202cca89036a181c02c407b80f6035c06240479b72373426b804680fb0c5c0668ec11d86120442683a3074a0c24392836d03ea041a03bc0bd0d921d9c25180b30176140c392845f10ea19c41ba40659b82159202bc00b01c500c65448155079a0c5c091860305c61c2c1db81f9108a052c07d84e50479005e117834f0701000e0018649152a00c400b8a91134e142c18982e3100227e411f87530d0a2a3c097863d070616b43698a4f0426011401e84a2808b2a4418982e3049e1a64326824103de0274040813108d100c600b80030c921d9c54a8a85152216b4189824700160e1c28580a3100217b44fc84a5047e20ac414875f0c8619440328535151e06ec27b80310b5617e421c81b30d021f0c0b2813b02b62a4c4c48021949e1b4a001c021002e07a4544810904ae2a540d38045151e113454882cd06262a9431c807d152618d41ee850b0006015c13789f1049a15ca02bca850a8202e41a44045952a0114010844d1512069c552863904f62a4c542863513e21da42a0860f0469010670e8040808b008412b801680632a545488313088e08c42d6869904fe12da010c021002e2a540188a931262011454885ad0626091c174850b070e2a3c40089f10cee023a022c031152624c400b8021152a2a143b485410b5a142c08089f1011d00c65448017152a16b40ee8021007a1e343648a951522005c2d6892d0426219c36984471d5a091c6dc850b0626391c64d879b0a76138468185971dfe3b4c70e8a8518221da42a0800b05160404051856d080e16c42ca80571a1601dc2c8803119361e6c29d84e11a06165c00b8a951522091c6dc8c11051615b42d8859500ae342c03b85910d9200843c685ad125a2a142a0850b0ed204042ba803d080e084c36984471d5a0c4c1c38255100214dc7238eff1da6387427980f1071e1f1c25386f7008a0b240ff8a58808b3a640228a950da61114220892d1512047c21a8371051a123c0a685cd010606dc3118552808b381c1fb85b70afa0b7c3db881d1c7e38a41088191008a32ba018ca8f1c120b141fb85b7195e01140c880cf1c5238fc40e82c105be2a3c1628e091dfe38741088e291c7e20743db84ed00623a6202bcc9b18220a2c6768cf6808b326c60882dd1512149c24b40418bce00ac71440379c3a171c2db8e29058a381c108402b8ba2044c2b74021802e0c9454487eb00422a4c3fe8a0f14b100860f7811f009e2a542d686d3039a079434c80930882075403f87e4802b243400a89a2802f005c54a844d14422a9454940179522005c3248767141e1b2401587fd148a27e41ae872d0ea61d7c1ee8a4f04260082015ca91002e19245078a8f148a27e41ae872d0ea61d7c05e89f90ffa1b2418b81ef06be128c30d87250c2e021c28680c10872014426d402181f211dc10b8a85094a108a00bc01714422a4a00bc0211522005c6e6802b1b72288426b8e991c8e13147568e091512047c54a82c51a06138464d879b0a76165c77f8ed31c3a0c5c07c847709e233b41788c11045a0a2c2d88cf70b2a342c2d9807707ee22c42db82e70afa38a471f881d0f6e010416f8a6f073a37546e0808b0da60794068402b952a10d4544811f09aa00dc0dc86d3053a120a010c0451b9a291426b8d0309c2326c3cd853b0b2e36e454a8a91004214144868ced045a16c42ca85b314423a6400580a3002e1ff42628ead0ed2283c3648eff1da60c5c723868501f213c460882f1050e0a34145800719ee342c03b802b0ea61d7c00789a300ae00e2015ca9503f207bc5108e99098a3ab421a8a89023e3bfc769802b094e1094115875d04ed00ae01581b908ea10843dc84410fe221140b8402b9512047c0e6814d011605f4015404594422a4a01cc331117206ea015c3a10195008600b8a91150a0bec07c40179c8e2a2408f8a4514423a645498017151e2a44769802b1b9a135c68184e119361e6c29d85971b7233b411685b10b2a16cc54a890d0ffa14143b48a0f0d923bfc01e878d016e08ec203820d004100ae18b8e071b9a291426b8d0309c2326c3cd853b0b2e36e4676822d0b6216542d983f71c8e005c5108e9915262a3c54485271dfe3b4c70e8c29040633dc685807711620b9c71485c70afa00ac01c8a6f1baa37040c88a510c2632ba010c92d011606e406a80cb00423ab2015ca931512047c54a87fd0a0a1da43648447066a19cc1fe8043087a06e40a8808909d2008437d80ff047227ec01540399d5a387470885e71c4a20743db885305be0fcc7608ec31c7626ac1d287ac806b1ff408e865f13de21740a78966801b011406e800c802f381c5478a89152a3bfc7698a851826047c0e987fd006a36e45108a931d32391c00b8ced1c3a373468184e119361e6c145856d0b62135c29d85970b2a16cc1fb85b70afa33dc01c8d0b1b8201dc6ea83f514de38a470885e701a5005e00b8a89096626044cd84e30c0e) (ReplayFast.packedGroup 6 0x8a42f2403586be128c01a80b31d5a0e3c2e285cb013503263918a06818f135c2e840c589ae00ca049c06b0f32024a060c3270cad02f616b82d9153d024e4ff8092816f2a3c54882fb089101e674c8078815f38442e08068815b0a0c218409f80d221343e5408980d6022203ccea100f102762db86bb013715f406340939d960226044829e810701ac40e8083053d023e3e5806881130bcc03440838d5201a203cce99152601e435582f300d20a7c20785df00f60ed475640819b9a135c2d9407f857a3aea03dc7b70bad01e63db8eba80ef38ac72040739c52171a038c53b0b2d01b629d858480d73bfc25f40699dfe0f82030c0730535017610b853680b710e4119405981f22a4201dc6731529007610a80c880172a5400e8a930c7a002a017ca0f0e59009e4fc80f6803306140dd400b800601a4005802f004e0062017ca4d0d92004c3c683e70142247c50787e108ce10e4182806102ae1a3c2ba40278016000c5448027005e01a2018c7fd00da06ea017c9f90c921d9c28e878d0d920f9c05780130c2e004402c81871152297402e4027804e007454986b30da5009e54882ff00060aa429b400b803a2a4c31e802700160066548831b03de047c0e98468801700ec0188d03185216d429d84e10b2e29146dc803b1936080c2b685b10b2a135c6e685b30ffa009c293806900063bfc01786c909ba391c548801d1d322a4c769866d0016304c00c820f00b622c46e080330aca00ac2e2857d00d61384681870f1852391c0128229195e01e2035cead08ee01f40354031803a00c4549403b804e291401789f900d2192400e8a930ffa0b542d783cd0ffa27e41af8076804f29140178a89004e079c3fe85ae804f2a244fc876700d2000c52686c90ffa283c2d7803b033a0d7c35883b7077e02f426984a3004e139a036c3310d2d00be022802e80bb076c0b3403d949a0172017c06d08ee381c54886c900d2391c00e8a9300e201ec03e80311b9a135c6818c290b6a14ec27085971b72326c101856d0b6216542d983f70a4e1c3c00e8ced19ee00bc01e80471b8215946ea8e111c563a6400184dd0b8a15f46dc8dcd185216d4101856d0b6233b467b802f1162283c26b87fd1dfe297459b86c91da603847568025045201fc4f7875303de00fc2cd86a5010e198a03fca0f0ffa138468189e7127e002c60984bd195d00c65488339125600c203dc07109ae1ff46e6806d1b7211dc7038eff166e2a446818c290b6a14ec27085970d921c3c001806909ba391c00e8e99152627e41a982d50016304c2bb84af0ada16c42ca820f0b66011c1fb85c50afa0d7c03e8caf0986016c6e085651c2238ac71f881d0f6e01ec75682df1da60f3403b407b8d9202f401a4071941e1ff403686c900d2000c54489f906a61d4c3af803f08760b4c0d54027813e0144013400b8006002c051853e80db2a4417f819c806b0d7c01a867280d32a4454782fb0339019626182c6803b0074510405b8a4e02fa02cc5470331015e6dc806480970764357401d83ce2a5402b80030ffa0074474850308ee0d7c134401d80062a4402b801d00b2016c02589f1141e178401d86190071016e3f0893100da1ff44f88a0f10960c5c01d88511156016c4748503064209a202dc33d07b60cc202cc00300ae2a4454487670c0205040b0809b03660c1427d847d0339015e547845d00062a4454782fb152a00743f08367141e0dba025c631152100fe526840308a50076005801c807b022c0ee402783e2217442d86c914721524013402f9a061384308402783e2217442f87e106de100c33185150071009674c8a931dfe384c7158e3f103a1edc0c98ea107e605a438f8e06801b2a1425080e48007000c0068a9506720094013812f151e11da013c003152a00341a68339152600943b382b3150a2a4452280f90e0a1ac418b8217035e1ee440084a500e6167c29a4025948a000c0068a9506962a44544802f0006003454a8465069a2a2401f86c906722a4c02b8a850ed2009438286b1010206bc034880100e60a14033858d09160d12012ca850ed2000c006834d15222a2401f86c9026e0ce454981ef01f21c1435880810a9e085c0d78069004a20041d683b3009615ac03980670a6a1a7c253800500b100360068a90802b016c013400d80e2003400a812f151e0bec0ce400d950a0034042803c80e32a2401eca91152a000c09b81ef148a1ac407c880104b6096410b82db0c8a0ffc54286c9001a16a437089f10c41005600a8a9100062a143b4800d007a00fc3ae8508807b00f41c38316807b2a1400680031002092c01e800304b2096c19d403d951e03b4282890d09e609a408d87a2801b2a4c31e800d002900d6251843d0c7500560018a951522178c364813703de1ac430184771002096412d8307151e191416d8a89084202f421e800f93f218ec251400d8d92000c5428769001a005405e85050ac6003a00aca9500062a4c547852b035a06bc382400f952a2a445428a450d6203e4400825904b6085c25281b105b60eec0cf8421047a10f40f0801507150036542800315262a2401f807b0a0a00343a98a95000611945488a850ed21b240e786b101f20024400825904b6085c507800f05b6268c4968213007100360018a85001a0fec4ef800d00062a4c54483cd1522119454283fb00e20fbc01e8009141e)))) (q (q (ReplayFast.packedGroup 6 0xc6c0f7807f0fd501f654280cf0a822a4400d80cd07d22a3404c8a8b0ea20904043807c819f2a2c548801b151a033c545867f03dd033e54485630636124c0f787eb041601fa03eca4d00fa06aa062ca8d1516000c06240cd951a03340018a8a819b1ff40628a8913f208fc10584931515029e70e80a6818b2a2c08f8492813f0d44110401b9522006c189809e8037031454489f9151e006c0668a9311ae25043fe8a0f13d503365458a8d150a2a243bb85090416124a063ca85094a1ddc323864c818b006c545811f0925030e0dd84ff06fd02de2f684aa809f163c544401b951a006c0018a8a807b000c545401b9516006c54489f90c921ff411f401b816e2a4c31e8a8f016e2a4c21a80c50186013c548831b149a2a34092874d0482012c3ae81ef0a1600f4043800500361cd2062c8190ffa141a061ca8d149a1b2454780b7152610d4548811f0bfe11d43118699088a11041b881ef0aa502de54882b9141e164a01ec6c9018600f4335800d037502be2f284f8815b0b142e540a9858a1712049c99912d1022640e85c505821754049406f81120a4a021c3170085015664c8c11150a01bc02a40a79c22010471280348143245402c406b80ae007201acead1d322a4c40e88c50bbe01ac01a4073862201ca04dc011013614fa041c4a50d2901fe5448a85121a1ff41c2807f0105027e129840081371fa4009408f90060d5a044c1350981020e54489f91372118203fc5d3044501de116806c80e70bc4177401d9d322a4c5478e07003a38440398e250afa01dc40e8079118a1e642ef806b9c6238cc259806b120a027c14f40639d4201fc031806b053e116404740818f9a280c096407b93f204b2031c45900f5015625584ca809707bc09f403982fe07bc0754019923e012a005ca950016006454486a0806b17143cc857d1d42177c75a8ecd0111006e30385228033002c00c89f9034e1adc13d8531005d006600c812f01b9006600c86db003500c606b88bc80373b4c00c8031141e002c06784e11a0601c406e801b1a5a2a44723845d0daa031c4d386d3125a381c400824f1d5a157c67686990a1636e402284450882077c0e981d703a208b417a80a7006a27e41d48c990b622a7c1d08c131d320a2c53a818d19ee164408b83f70422015430c80e3007217a450940559b720a2c67b81171b821384681838f0922171405d857d195e175416e806b14a20a7c02a80ae807327e426781030fe500c60d681af00c500660058019067204dc327892b0d722a440ac8339026e06b40d785f50c1a0b9418a83010785006600580190abe037436984771c0e033c676822d0b62138468180711a5a29d4099808107ee1ff47238ed3141e006c4fc8a45008a011c054809b0d9a3a6401c893d0872133c050849d0822387427e8c1300e60e3c066857d0d7633dc018403993f200bc3a04031903a045c03c80570c29006623b8e070016033c676822d0b62138468180711a5a29d4099808107ee1ff47238ed3141e373406e801b0d9e06bc3598db9008a27e426b809b1d3200c44a080b7067e0b547568131195e00644fc8a0f14261f743e080e1110e255c1ad81e301a500662678517003218ec392861b147228cc3c4879d107a0e040ef86930cca047200cc40700322934041852d015a031200cc205003100c636780a913f201145078353006200042ae843d0c76039427d81b3093a12ec349803910b62174064854b1492290c1a3403193f201140d786cf141e0d4c16d8131037e00c42ae843d0c76039427d84390366038401740a993f201145078a4f04761e243ce8b1b040a02a4105864b006102a639686870a0602a2072c41b0f7e162a070c63b13f2283c50987dd12ae122c198841b01922224334835a806301145078a4f088e08ec3c4879d163620f410281df006210e427d80a90d0d00c63ce878913f20114507802f030a05e4018811d0c76199451c8a330a9902a631d80e1147228cc0b1409b926228ec2428263041602a404d863a81c7072c28b81310541038628887250c361cc429789770b0d03765478476819b0a2c06640d789862942069c66910fd033e3cd80cd99321a82065c0ad0515031e22380b70ab503163cd843106be0b8205bc941066a17ac549409b8d9e071203ec61f0e6901a609b8139047d01163fe83908037011400d4035926219dc0548262804f228c329401b801607bc01381c3035a06bc382800b1a5a30a43508c99040607bc6768cf7004e0e3408b85b50ada006c53a8dcd0cba291402b80c7016e0d7c544812f038e077c0e186cf0192090c04080c506123b4c3fe89f9094602cc05484991d32391c23b8e071c2200d2013c00b03de0c2461486a11932080c1218d2d0b6a15b4676801b14ea020467b8dcd016e2a2409b81391da6283c3fe848515263a6403e81c9148a36e401384d713f222c4271849913ce0b5401983950d7a107c70381171d5a0b9c02b85c51c22172c15385d500d60a7c03482f31d962314723881c810719746e080371baa15f453785d50082020a03ec00b026e1ff409c8a0f0d422a2452289f918523264101852d1a5a16d42b681ef19da006c53a8dcd0cba015c06381a709c2340c1218081018a1b3c2428e9915263b4c18480b70e1e2a44723847700fa381c7088035016a17e4271876d0b8a172c609857d103a132c03c88bd0f32) (q (ReplayFast.packedGroup 6 0x3ab454286cf00fa01fc0368ed31c3a135c03b83a90b6600cc00e804f09ae36e46e68d2d151a001454a81a7182211ec676822d0b6229d445885d10086008c756845503aa07bc542811f12aa1b3c03e807f1d322a4c0368ed31c3a01dc1d485b300660b147238059013a0bc4143839d07420344003848c803b391c00e404380463ab454280050d9e2a340278a95034e01f403f806d1da61ff470e84d71b9a34b46dc8c1108f633b403b83a90b6608b42d88a75116200cc0228e47004e01d40354023952a11540ea8a8d000a07bc54285fb009e283c367807d00fe2a4c08f8505121a1ff422380c1007610f427481510952259c19886d901fe27ec4fc8043044a08040118265072501fe0f78505121a1ff44f885f10bf6019a03eca95009e00146968a8d034e304423d8ced045a16c453a8e09008e135c6e68db900ee0ea42d988b1006601b4769807500ae391c0104075800a2a540d38d2d151a045c066406d800a2a540d681af0e09007e5458caf003d018e22a8a8a80bf1ff4041405d951605fc3c540278a0a24343bb881302de009a01eca93066a10d40d782db090e086401e404f9522001454a869b02410086547802101523824708805f0582387471282c5113a01e40258e97098a116475680888097018c03c403d86ee065a014cc11150a0b7426180b71935008670e82c50d75007e293862e8037283c00f4005952a006c0028a8d009e2a2c0108003150a235c547809901ad008600d804f151a00145458941066a000c30c896a80372a145468005009e00845498a8d000a17f44a0801b068626642908437149e024a010ca93084210f42d1401b95262884027400595220084466804f151a008400283e5151e0264542890d0a0a00f419c87691516079c0148005151a2a2c00d804f03ce1b24542803d0e9e012c010800506720ff2025c00913b60032014c0f113460a140148119021e1ff402580050042013c0f387fd151a023401e404b801229343f08a0f0a7221441828811059d00f60018a8a80432a4c002804f00362a345428a5d14be276c4e68021007a0fac002403d807a276c4e286c90ed2027c3e1832d09b203bc033403d80ea02943f08a8b08b600241e983f080431194002c005119a013c5108a92800b013c00d8b37150a2a340028a89010a27e45498013151e0b5446b4013950a2a242528769121a0264228803c801b283c01f87e110a100160278a8d0d92006c54287690ea61d7c03680051282235c5478505121a268c006802905621a2a006c00315150016027806d00361d7c5468b37150a1da401088d7086a0cd41a08475149e2a2c001800900fa142c54286c90ea62a2c00480a300061a2c3af8769063609bc200821b0396003408f80030ea6297c52e800500961b24009851d03f606cc16887bd0ded012e120804b03de021c30385230c6500360dd805d001a1faa010c06d0036013c3af8753151a2a143b48a8f0a0a243427989a3004210f40278a8d01322a1421080c50a2614fa014ca8f063e06ec014842080fb0cd43fe82d5141e1f8407340218d9201f434f81bb021e008438c407d951e2434282818911ba2d3c0018a8a80db2a4c498804f00362a4c4f88b37005d01760808574809f013c35c8a8a809f2a2c02e87e1141e2a1454680911522013c5498a8913f212943bb80ab092604e41ec82d511ae1084547843d0a0a2434328804500fe0cac18280db11920dba02eca8b01222a244fc87fd150a1294548831700ba20ac42f8d2d1b72304423d8c99051615b403683a9151a013c54988cd0b6229d42c88e1d00fa3ab472387771da6124c676813919ee0f6416a811701360cc446b80c71c0e0fdc035407d950a2a34048804f15260cd41fe404f809e01f4545409b950a12943bb85ed0185024633f81ef1515023e17c81d5040d01a64f880a10c41006e00d8a90805310f446e401b8ffa01a4048809b00520f9419c801b119a023a00dc0910036033c5428a8d151601a4004809b00520ce436483e5151e14143b480d309ce10f4210408f950a2a34547890d0a0a1b24526808f0409035e2d5853e81a70cc44b389bb03e1033e04d802906720ff2046ca8507ca2a3c1f48a8d0d920264486850505d60ce43b4803d079a108421e808d06461ce41988967072e26ec50e830303e100a65458091150a2a34549809b00d2006c3fe80850fc2283c49880cf15162a4c175834307de12dc2ad842f0866110c1c481950051033e00481f110be07f2066ca8b182211ec65780cb19da33da04dc09100d2006c5468a8501361b4c4668447019a002454540cd941e1f8436486d3149e1ff45428769014607c4280803f151e0c2c21388190e96039c4f5409b80d228845494091951a01a40018a8a80eb000c545406980ea2a2454589f90ffa01a4249408f8842234c461852880eb19fc0f78a8a80d737340354039823e00e202fce1d058a01d201eca89094a02ac4fc808f0365006e00d88cd00bd006e00d8a8d013602645428769007a2a4c3e68a3b150a243428289f10022037c49883d7012221e42fb409b8136006c546805f119a04bc544409b80be2a2c08f840c80ff01fc03ec20b0925017e232801b151a01f4066843b150a0b2c548890d1516033c3b480990d9213cc04d831b0022017c5028a0d0bb61faa067ca8d0ca22a24545811f092501fe5468a890ac6) (ReplayFast.packedGroup 6 0x17840f886190b520cc2007c71f0003000c0278a8d000a2a54542800715261f8454586cf0ffa283c0078a93010a1b3c0de81af035a0002007c009014a00344288993132a1e043c7801680031da400e8a8b056e1ff44f88343152217d425883bd079e0cbc2f886ed0a4a019c21e84f70ab210fc221802d00e60004422857f0365000e0038a8d00062a2a003ca8d000a2a540d380070e46003c3678a850ffa006454484a50eee27e426f85f913720e9c27b850f1516082c26783f900b2060c00087db03ea105416d8a0f009900665488db9009e37346968a8d000a2a540d38c1108f633b411685b114ea22c45458caf019614b402b8dc10056001c391800f035a06bc3678a850042009c76987e10c3229345078403040a07d428d84550bf6006401481a70c32293400c8e99016a1b3c20181f51516135c6e68db908f633b403b83a90b6608b42d88a75116200cc2708d03007207cc2e2801f1516047c36780c9027a2a3c20a80490079007e64d801f117a08a470985cb054e391c0124029941209742f989410872054c0ae81bf023a10f416d82bf151d009e39183390bea0ccc50787e10c32293420182050b3a282412e85f303ea146c4e0843902a6126c1bc85fb075e122409a84b88043001c0078a930c32293400cc999141e24c43754007801e013c54287fd000e2a2425289f900322a4400286cf151a2a140038a890eee0c8c4fc87fd094a09e40078021121a045403d8a3914660e642e7888d1542292c48e87e10ac100860028a950d9e2a3454284ff000e2a243bb81a70e4a14f407f8db9009e37346968c1108f633b411685b114ea22c464c828b0a5a015c6e0802b09ae01dc1d485b30066003c191843d0a2a02ec01b8e990042138468181ad035e2a3c7048e11149a1a2c38b8a8b195e391c3f08a0f004e1ff419c85f5026e2104425805101ea0eac1b2813506f2204a013ced3004608a445e8055041230a200cc3311056245441d86a4800f2a44007801909ba36e40278dcd1a5a2a340028a95034e304423d8ced045a16c453a88b1150a009c198805f0116015c6e0802b000e381c70885cb1c8e207401b84d700ee0ea42d980330b8a3a641538c9b09c2340c0d681af003e22f411485e50f3201e40188ed2800f003c00c804f000a2a5454681a7150a009c198805f0df627d44f787fd0d9e293450786a503e2247448b883b00a202c4143800711b209f200cca91009e135c6e68d2d1b72304423d8005152a33b403b83a90b662a340d3822d0b6229d44588033151e382402380a9006e3a64723857d035e06b4007802700623b4c19887fd09c2340c5428a8b195e0334293811700ae384450786a5015a006441d881d1852245403c8029012e02ba018c3310ffa17d442086a4804f2a140028a8d152a069c007802100821c941e38c29017612ac059844b006e3a6402784d71b9a34b46dc8c1108f633b403b83a90b6608b42d88a75116200cc2708d03035a06bc03a8dc100ae00ac2e287051da600c402784d71b9a34b46dc8c1108f6001454a8ced00ee0ea42d98a8d034e08b42d88a75116200cc542800f0e4a0f1c614807500ae370401585c501663a643fe84e11a061b3c0138c9b151632bc12285271c26172c151871f054e391c01a40319c0e38442e582a71c8e207403c87990bca2a2c65782290a4e00c2020c021006e003c54280bb09560104769804f1a5a2a340028a95034e304423d8ced045a16c453a8e09008e2a3c74c84d71b9a36e403b83a90b6622c401984e11a061b3c526868b151632bc066811700ae38447238023041208a461480648083001454a8a8d034e003c3fe81ad035e1b3c548803b82560f3419c8a8f086a145439281ed011e17d4526840910820f043458717012a07d4545862307c61f840ba817d0c0e02f410e829904ea0dc201bc037151a003c54282eb004227c43fe803b150a001454686cf003a077c031403b86620cb44a4871f014900de0108a95001e2a1454682eb086a27c43fe80050d9e2a2425287770c022a4400e850f06620cbc2d280f305760cb4148894d0aaa09ca011c0ad103a02a415380af0095008654989f1009e1ff40078a85151a00143678021000a2a345428a930d9e008c00e81df08aa2a2a011ca8515261ff40344021951212943bb8601003a143c19885a501d2283c0f8401d89fe1e4a007c005151a1b3c542801d15121ddc021800f09be032427b8a8f0e3e0162007c01d15122a340108a85121a34b40028a95034e304423d8ced045a16c453a804f09ae37346dc8077075216cc458803319320a2c296803700ae370402080231d320a9c021802b035a06bc36787fd008a003c7238705004e10f47698e070076029a02cc0b9016a2a2425289f90dca283c49e83b88043001454a8db9009e37346968a8d034e304423d8ced045a16c453a88b1003a3264145852d00ae370401584d700ee0ea42d980330042001454a81ad035e1c12010ced31c8e0082021ca9300472a1400e8a89009e02046dc8dcd1a5a2a340028a95034e304423d8ced045a16c453a88b119320a2c29680571b8200ac26b8077075216cc0198e4700462a5400281ad035e1c12011ced30041007600e8a8a801f1ff4007401d95222a5402780050086022c02b8db9009e37346968a8d000a2a540d38c1108f633b411685b114ea22c4021808b0046))) (q (ReplayFast.packedGroup 4 0x19244fc8a9305aa10d4384800d0d161d4c11f400d952610d416a8559094a0cc415d882b122a0a9414c4009951a2a2c002804f00021ff400180070d9e2a14007800900a6028c00a87e1149a283c10285ab001900560038001150a2a345458005009e000c54a8ed3182211ec2708caf019603546dc8d0300e215b432d85950b22003c00a800900a6028c3c68c291d3210d429384d71b9a22c401987fd15221b3c72387e1149a283c0f8836f10b2122c19884ab0a2a130c29c80bf0a7e370402b8e09005638440118229002e326c32489f9073600bc16a85590e9e0a94464843900c201ba006c1f106de146c46381b3087215ec235400995161ff4367800d00a2002420b81bd02d9005e67684bc802b00045108006801f001c0008a211525000654887fd150a00645458001001e005c0038a8d00122a5419c84350006293402787e1000a1b3c507835506b200340f8836f01fe0cc40fa848b065207b428a80d90c460e1c1db83b106fa0d9410e83bf002900665458001001e005c5428007151a002454a8003009e001450787fd03e21b3c01f81f509162a2c3fe8a0f00122934051850100320f3419c8a4d0fc21b3c0f6851501b2188c02e8571003610e40e581ad0075006619882490346081200bca85000e2a34004804f00062a140038a0f0ffa) (q (ReplayFast.packedGroup 2 0x14367800d149a283c29f801108721404289861f00b6296c37580ff13f60022006ca8d000e0004547801300062a141758a9307d2026454a80050d9e0ce41e68a4d141e14fc00884390a02187c02d86eb01fe00261cb836905fa0daa000c0010ffa2a140038a95151a000c00286cf00122a24042801306b2) (ReplayFast.packedGroup 1 0x546800100162a2a000ca45000200140d38a9480031ff40018a85151a00041758a93000e2a3c1f48099152a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408800400a000008040000000000004000000008400000810000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408800400a000008040000000000004000000008400000810000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408800400a000008040000000000004000000008400000810000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 52, 59, 82, 87, 122, 174, 183, 205, 207, 218, 231, 235, 242] 0x408800400a000008040000000000004000000008400000810000084000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j7.mp hpred)
