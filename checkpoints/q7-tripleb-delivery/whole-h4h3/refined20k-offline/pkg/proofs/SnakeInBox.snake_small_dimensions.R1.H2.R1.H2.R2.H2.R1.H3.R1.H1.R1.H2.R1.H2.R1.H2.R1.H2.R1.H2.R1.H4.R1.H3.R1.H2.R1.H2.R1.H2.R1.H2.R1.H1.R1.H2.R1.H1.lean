import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xbe1642b817) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021fc3b86f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234467891)) (.fork (leaf 0x10c169) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda19416825)) (.fork (leaf 0x1be2fc5089f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xc21742a81d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb1d5c2b6)) (leaf 0x1722c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1b21e42c857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3d479873)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1141a1) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d232462889)) (.fork (leaf 0xe619431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d81b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43b869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc2d7e23c)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x10f1ed)) (.fork (leaf 0x15226444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b435865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19426845)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x10e1c5)) (.fork (leaf 0xbe15c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023e470881)) (.fork (leaf 0x1422644a889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb9d6c236)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2981b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1111a5) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744a88d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61cc3585b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc9d8c240)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae15c29817) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023045c8a1)) (.fork (leaf 0x10815d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb5d64234)) (leaf 0x1d62b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10716f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219431825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d454839)) (.fork (leaf 0xb215c2a849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15623c45883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43284d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422744c821) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1021842e859) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5a034)) (.fork (leaf 0x17627c4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21742d81d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1141f5)) (.fork (leaf 0x16a2644a893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61d439833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239c54869)) (.fork (leaf 0x104a07) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcdd94242)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b897)) (.fork (leaf 0xee1642b817) (leaf 0x123816))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043e871) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3184b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x118a2f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11a804)) (leaf 0x1d62b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21642a819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11518d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ba3544e895)) (.fork (leaf 0x15629c51883) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b633c658c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11620c05803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1181c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0x10613d) (leaf 0x87)) (.fork (leaf 0x1b22e44c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbcd722e2)) (leaf 0x1da2f45688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a228448889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de39c678c7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcbd9031e)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee15c23817) (leaf 0x124818))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x109147) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb7d68236)) (leaf 0x3542e8570ac1562884502a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x11018f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c437851) (leaf 0x1358ba))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2b452825) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1b432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc7d8830e)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 2 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1101b9)) (.fork (leaf 0xc21642b849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea354698c5)) (.fork (leaf 0x1da1b43284d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e821) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232463889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x72064)) (.fork (leaf 0x1b62744d893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x202384688a1)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc0d7a2f2)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742d84d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de3ac738e3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4b81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021f43d83d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122814)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xee1642b847) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2844f81f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1141bf)) (.fork (leaf 0xfa1742a84d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13e2644b893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc21642a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10f18d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15629451883) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac31843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e434839) (leaf 0x13c848))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1722dc5a899)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1131c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbbd702de)) (leaf 0x1da2b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14224446889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1161a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba1540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xcad8e240)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0x132834))) (.fork (.fork (leaf 0x101147) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6d66234)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10a16f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10714b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1a432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758723e)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f22e45a839)) (.fork (leaf 0xb215c2a819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x114a27)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10f1d3)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1021842e821) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x13e2744d81b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc39857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x109151) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742d855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2744a893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61dc39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x10d1a7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2844f897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1101e9)) (.fork (leaf 0x10a17b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xced96242)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2dc53837)) (.fork (leaf 0xee17c2b853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x20220438841) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x10e1d1)) (.fork (leaf 0xf61bc3584b) (leaf 0x106605262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742681d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10ea1b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb4d62234)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e634c59873)) (.fork (leaf 0x19e2444788b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1c62ac51883) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c678cb)) (.fork (leaf 0xea1a432863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f80e)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19623445883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842f85d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5602c)) (.fork (leaf 0x13e2744d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xc21742d855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61d439863) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be36c678cb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23a473869)) (.fork (leaf 0x102a03) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x121892)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ae15c23817) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15224444809) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xbe16c2781f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1422644b889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8d6a236)) (leaf 0x1622b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2984b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x11518f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434831) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x10e1a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2844e88d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x120810)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5589b)) (.fork (leaf 0xf21642b849) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1da1b42682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a232462889)) (.fork (leaf 0xd619431843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62744d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11e80c)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0x129822))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb0d5a2b2)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x107169) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1be2844f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd0d9a244)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc3686b) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2844f81f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1101bf)) (.fork (leaf 0xc21742681d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x112a23)) (.fork (leaf 0x16a2744a815) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb255d2b8)) (leaf 0x1d22e454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b21642b819) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10e18d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14e29451883) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0xe619431823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d81b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1161ed)) (.fork (leaf 0x19226444809) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4e899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x5)) (.fork (leaf 0x1722644a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba56d236)) (leaf 0x1622b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf616c2581b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224447889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235464859)) (.fork (leaf 0xee1d439833) (leaf 0x114621440))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1131a5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be33c6388f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xca58d240)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16e29c4b837)) (.fork (leaf 0xee17c2b847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202304588a1)) (.fork (leaf 0xc217c2d857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb6565234)) (leaf 0x1d62ec558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61742d81b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e27c4780f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee35c63857)) (.fork (leaf 0x108a0f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d633c6584b)) (.fork (leaf 0xca18c22825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc6d8623e)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c6786f)) (.fork (leaf 0x15626c45883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x1822844e891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021842e851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0x102151) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba16c2a84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x10817b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xce595242)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc53897)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x123896))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x20220438861) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61bc35863) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045f8b9)) (.fork (leaf 0xfa1742a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x138840))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb4561234)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1aa3144a855)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1662ac51883) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d633c658c3)) (.fork (leaf 0x101163) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc4d82302)) (leaf 0x16e2d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722dc54839)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15623445883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce324638c3)) (.fork (leaf 0x10aa13) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10b13d) (leaf 0x4f01e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbd5732e4)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16626c49883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be3746d85b)) (.fork (leaf 0xea1cc31833) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x10117b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x121812)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(filled h 14 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x124898))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3ac5686d)) (.fork (leaf 0x13224444809) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61ac2582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x110197) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb8569236)) (leaf 0x10d1ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11318f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3446788f)) (.fork (leaf 0xea19422825) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2844e895) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc8589310)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1141b9)) (.fork (leaf 0x1b21842c857) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023c4768d1)) (.fork (leaf 0x15a2744688b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e821) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac32863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x79072)) (.fork (leaf 0x1762744d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc157b2f4)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba16c2681d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2744c895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc738e3)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c2344678c9)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e2844f88f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021f42e83d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2e45b837)) (.fork (leaf 0xb215c23817) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e234467851)) (.fork (leaf 0xf61bc35863) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x620bc1682b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1161bf)) (.fork (leaf 0xba1542681d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2644b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xb355f2bc)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762cc5583b)) (.fork (leaf 0xf21642a849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x11218d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea35462895)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c629451883) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d893) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc3d802fe)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12581a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11e23445883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f89d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1151c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x10213d) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbc5712e0)) (leaf 0x15a2944682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b616c2581b) (leaf 0x128820))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b23544c859)) (.fork (leaf 0xf61d439833) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1171a5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6788f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23a473869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xcb58f240)) (leaf 0x17a2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x105147) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4b817) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11b806)) (leaf 0x1d62ec5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf617c2d84b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10d18f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437869) (leaf 0x13583a))) (.fork (.fork (leaf 0x10914b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x1422744d895) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc758730c)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1b21642b855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023c4778d1)) (.fork (leaf 0x13a2444688b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xda1942682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xea1cc32863)) (.fork (leaf 0x14227448821) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021842c821) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6a054)) (.fork (leaf 0x1762744d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xba16c2a81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ee3cc6b8d3)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be2844f897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3b4758cb)) (.fork (leaf 0x10c17b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcf597242)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1ae15c29847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1101d1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045f8a1)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x16e27c4b893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb5563234)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10616f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14227c4e89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219431845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d81b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11f88e)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822e45a839)) (.fork (leaf 0xc21642b855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13623c45883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842f851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5702e)) (.fork (leaf 0x13e2744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39857) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742d84d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1111f5)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1cc29833) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21c434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x10317b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcd593242)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c416811) (leaf 0x10e1ed)) (.fork (leaf 0x19224444809) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635469853)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba15426845)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722644b889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb956b236)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x10f1a5) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x120890)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b21642b849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744680d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x10e1a1) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b232462889)) (.fork (leaf 0xd619431823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x106a0b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11e88c)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742a84d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb155b2b4)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x10a169) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4781f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x367a236c3a31b390c6e18d8cb488d30c6c6594463863632c2230c31b195d117e18d8cac864b0c946534457864a3292228c325194511061928ca0887f0c9464f43298652322221ec329190d10ee1948c8488730ca4641442d8652320220fc00b18f110761b08c2288370d84610441986c2307a20bc361183910561938c00865b0cb45f84413865a2fba1a5c34b17c50dd61a58be086472f4c1ba83231789103e1ba8bc088072a9444e43fb955219521f3caa50c8105b6551816c81332a8c04c40439546010a183c30715710f7e4be8b6d13010f6e53b83d9916a27521ebcaab01660f462508126879f249c4d1897a876b1b3442a43b3879e0b821d8c12b15550e9e6db88b71b710e8e6cc80011b350e5e645875919190e560f98aae809f2aac093804f02590e3e4e389c905c50e2e55687b50c7e0d9a031c36900c60dc21c0caad0f662d0c3d84363945a277a1abcbf917f60cae3418ab0816f1a5c05b8ab2865331f41768c7e864b326c64e817f955e05fc3b88ab28643322c5818c8c863f32dc65c831d837a2aba18dcca9061232aa077c6c101de2ad2092cc6918ce2bf461e412398a2048c629400b8016318c6288c5303a6002c1ac836118c604946098c23186a002c1b0832718c604946328c49189630f46188c21070230420e9cc2715f230a2092cc5318a230245768c0a80170e2c0928361184a0d6460b8357180e0cb45fb81d3063a0c7c19083250636002c7b98f71170d002e0058b9486370c6c5d1432586522eb2190c32517750c7e1908bca863b0c745ed41d386562fa2092c36106b20c9c196834b187230ec6138c291846304c60a8c091816300c5f88be3024a0c8c18f8bc3178a2efc5d981d3176104965e98bcd179e04941b1438b86c20d641938c4d189e30f41bb8c35184630541c0cc0117f22b9c5fd4377987a309c57a8c2886eb0dd45d782e917610dd618f8bb286c71c1c555436198320bd460d4359864e0d5c602432786b20d841938323063e2f545eb8bcf17862f145df8bb3033a2ec21b0c34b17c90d661968bf286af0d5c1a5832b17cd0d5e1968bf486972f740018bde865b2fac1758bec86570c741938bd8863b0c8418e8bc886430c941908bb8864b0ca41928baa86530ca41958f711ede2e12195c00b17250ca618d8ba0864f0c741918bc6863b0c8418e8bb686430c941908ba8864b0c941938f6f1eda2e0a193c00b17210c9618d8b9e86470c7418f8bb4863b0c8418e8ba686430c841918f6d1ed62e02191c00b171d0c8618d8b9c863f0c745d2831f06423da47b38b7c8643002c5c5431f86362e6218ec31d063e3dac7b48b7e863f002c5c6431d97360c6e5538b9680172a8c5c4400980122d04005431980122cfc005431780122cf4005431580122cec005431380122ccc005400780122c740054005800a2b5c0034309800a2b5400342f5800a2b4c0034003800a2b44003400180022b3c00142ed80022b3400142eb80022b2c00142e980022b2400142e795522a9456142e5954e2a8c56042e3954a2aa455f42e195462a9c55e42df9536002a16eca9500150b66549800a85af2a4400542d59512002a169ca8700150b4651e800a859f28ec00542bb9472002a156ca3700150aae4db800a8553231400342a79182001a152c8bd000d0a8e45d800684fb225400142719126002a137c891001509a6446800a84cb222c00542618f06001a12fc77d000d08fe3bd8006847b1de400342378eee001a11ac74d0005088e3a4800284431d14001421f8e86000a10ec6a5000d08663518006842f1a8400342118d3e001a0f8c69d000d07b6332800683d7198c00341e98cc2001a0f3c65f000d0796318800283a718a4001419d8c4e000a0cdc0070c4a00120ccc0070c4600120cbc0070c4200120cac0070c3a00120c9c0070c3600120c8c0030c3200020c7c0030c2e00020c6c0030c2a00020c5c0030c2600020c4c0030c2200020c3c0030c1e00020c2c5fb0011060e2e280088303170c00441758b8200220b9c55d001105be2ad800882cf1564004415f8aae00220aec4b30011056e257800882b30cb40024157865600120aac3290009054e191800482a30c84002414f863e001209ec31d000904ce1768000823f0bac000411d85d2000208cc2e70001042e172800082130b8c000410585c20002080c2d7001103ee16a800881c70b4c00440df833a001206dc19b000903360cc80048197065c00240c9832a0012063c193000903160c880048187063c00240c1831a001205fc18b000902f60af80008177057400040b982b60002052c159000102760ab800081370554000409782a2000204ac0cb0009024606480048117031c0024087818a0012042c0c30009020e0608004810302fc002407f817a001203ec0bb000901ee05c800480ef021c0004075810a0002039c083000101c6040800080df01fc000406d80fa0002035c07b000101a603b800480cf01d4002406580e60012031c07100090186036800480bf01ac002405d80d20012027c067000900ae0328004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1064628867f01ae0d2c6218c2b082e18a41ab841306ea19542078bbd15ba2efa0e9cc3d1882074c1a540d7984e035c614469b884e12dc219842f041e084c56241d983b22ab21a3c347069a0b8234cc0eb01ce0b8234bcaaf036e05f41ca468d955e05ec0ff81fc8d172aac1638053024d1a1625f82e08d0700242ee8606825b04b455546558caa2f4220cc41918b5150e2a18f388d03150c79b467f883231721abc35717f918a63148c0c8cfb28945084679956602cc16382408cef289c50982cf11e519ce7898a2f1e2919c670483a11c1519be6a088291a8519ae55888230eae1ff2334c2bd094a1c540944667800a0b92332cd7f057a35f2331cd4f1aa235046a18d35163234b2330c8151565197e42d884c8cbb0dc456d836c8ca70c0c1f8463586062ada20fc0ab0481016e02d86531555106e55b84b706ed10564ce897a86ef2adc1db847307f107ee0fd8aae86c3297452d8ac686b32ae45318ab70606137a194cab90606168c26f42cd8a8e069c28f42c58f121e4417142bd857a0b141668aae858b21ec55542bd956a0af41628ab310fe2aaa193c23304620b82192c7930f2a0b8a190cab90976149c26f431b85d218d208fc0bd023e0b82098cab30eda208c40c412395560ec45758130824310cc2178ac480170c8432e831b064a0cb464c832908361054005832706b20d8463c8c6718f6309c1bb8121185231a436b8bfa8243300460a81231852309c6348c671812302c09086f11555048e6118c11184230dc624812318bd105620a8c31083e0494622441b883e049420d8c4918c2002c63d465d863e330a190ccd719aa19746628321198d19761968c9508ae11a421ec31f19810cb621e865d08323184196841b1895197663b841918b631446298c7518d22bfc6334419865a311c622837706970c8c616432d8646105461943238832197432f832d06961954191465f86ae2ffa32ec629181d195632a8aab179a194c5e74655979a016c5e746499b16001c6c646479b8a00146e346439ba623646ea46418c822aac74b84a51d29190674a89b31d2d18ce55c8f090a723c2a2a1cab90a8518c67aa83191ead10767ae80091ebd106e20a8c37083a18a41ac8c12882b106c3188357082918c63148c10863f32dc18f8ab50f2e32e2120c241156518be27482e3119225ea316caaf0406013425a45318a6218ae2748a4e8c53302405a8c0a8c4f319c63487370e620b9a312ce031c2e38647048e0b1bfa2cac6fa41f7956e0ee417b83f883e72abc0f980c103ed188e173862185ea0b9230fc30f068e0bba30ec8cf0a25185600083390c29186e4828ac68c3323b447b864f0c1a0b9c47e8ac68c2f23dc47882a30c9e0b9a306c8fb0c19185617c82ee8c2728445b78a0a8c231fec558460f93de277a277cee709de3ba2306c90105cd182e357863b0c6918261d783a505c9181605582e48c0735046a188351561180643582dd0a010ece1e583b28497092c55945ff94ee26ec527414f8842053c21345fb955a06c429681da8bf31ebc556431d863a1e3c55a45eb95561c6c2f585f78e4a0b9a2fac37100c62ae427384df02ae032c17245f3827a0b92295c5230a562b122f8c8cb11a20b8a02dc05b155d17be55c8529097a137a263c0d901ba0b82262c4c7098a0b822f5caab0e3607c438b45e989060daa2ecc5a3097616622ebca1b15720c0c1b444cd956a0afc0d184cc8ba326744d48ac68b9b24c4369897a84bb350412e8d428b971ce439d8ac68b931ef43e08ac689d324c427445c79e7616f479e45c58d7224c44be45438a862ada2e1c8631099170658281f88b7f26fc4de82e28b4f33cc68445a59356261a097c12f1555167e33784fc850f0a1c55a459b89ea2b122cbc9d916d227722cacaab057e04c22c9cf1d062a3c7a2c8cb13050d163e55a82b70a35163672d84371cb9161e7738ee913de27c4173458395560b1c09840b782622aaa05ac0b5016e2aaa2bfce2d1c8515f675183131d4915ae79f856a82572aac15f812a8aeb207c5594573916209f44ed456f956a1afc4284317862e3d222b5c3171e8d153e2a78ab68acf1acc373456394ea29cc5634561937629e43b689d48abb29d443c8a9e8ab7275c5bd89da8ab31e3450845578d5a19b22a8c6bf1301153e1fa8b2307ed152e55785470969150e79985ad1e690c5e7a183171e8914f63f287e305c514d62548a4e8a3324b428c45318fc21f7c17145219376275453c80b315650f6e4dd83da8a372ad411482848a3324ac17141fd83fa2aba289c6b3135625fa282c21d04be0b9a280c6e5169e1b8a272c4e31646139227fcd4104a6350a144c28915690a161428ab489fb24c43f086b90cd913ee49389a3130913a649782e289b70c5c2e4428f956a0afc14744d9851e2ad2269c33706620b82247c341091d134617687d50eaa1d3a267c2ed0eaa1e243a744cd851e2c5c14444b7886a10c417244b583ee2aba259c009146229d454f44b194b629cc52a44af91e22da447a44ad94c60fc2254c9c3138a0b8a253cab50bc608c40e182848923234c51688ec891f0cec170448d826a04dc17243d587aa0f4c17043c58b4e1fd21e0c3c507820b821e3c3c9078e0b82241c399073e0b9202fc2eb1556022404682e500be019c09844819eca3dd21d1c3a31b4911f61d18da288eb0e8c6d044718746) (ReplayFast.packedGroup 6 0x3a2c23847479cc239d23a2ce371ca11d0e71b8e4a8e77383c71243a7874e37e239ccde51bf119266f28dfe8c87192432147359a8e3572397cd471ac51c8622f8d308d0f346c69846659a3634da21fc43f1a1107060e08ce48cbf332c67246558382337a323cccb19bd19063208eed0e963b5a320c6410e963b6a320c6410c8e1d2475c46418c823b1a323c63308e21d1c74646338c661d1473b463388da1d0c731446d88da1cec726446d88da1ce471c446d88821cd47134441882619947084413874e191c6fd43a7874e104c220846d1b5d0e9e1d38de6882718c4209872f1ae918c631487211abd18a631186551a91188e22f86331a65117e22f86311a39117e21f86291a1510fe18f845f19e90c7e0e0843f19c10706216831f199903660dd8ab5034e070432f8aac805b003c00682e900aa134c016408985d60364047822701110e961d788ff12120e943114557925a19d417587d70d22155a2cfc2eb0d0e167a39fc9b5114d196e51a88a48cb328d432d461b951e27d230cca8f0cb117b6547890e8b272a344504553951a1cfa255ca8d1219028625580a0808b154c02243558aa60d520b8c5ed02e10c8e191876286eb0c8c62b83750c3631ba216c323085a186462c45438b26150a3adc75b0a851d7e2c9875e8f731d6c3af47b59dca3be23d9cee31df11ec67728ef68f5f3b8c77b47ad9d7e3b4a3d1cebf1da11e76740847c8f2f3964737478f9cb239b23c2ce571cd91e0e7168e448f03381470d477f9c0e386a3bece051c391dee7038e1c8ef3118c6f843a39ad20e8a3bbcd6b07451dce69f8d528ee334f46a947699a7e35523b3cd111a4d002e0058d008ecb002c67f476398ae10b2191c763064630ba3b1cc2b188510767a6841c88d33d2c20e44579e9a3d4221ecf4b1ea1035e06b8ce8881f035c673400b81ae002c675432d881e333a06bc763087a11a422b80d7065a325a3b1c40f19a51d862078cd0883b3d3c20e43179e820c5a2a1cf310a851d7e79785428d033cb4340475d9e561a022c9cf070b251d6e78285928c1b3c0c306474f9e021832305ceff0c151d3677e860a8e973b0c320c7491d6911f6749847c88eb3a4423a457d9d1e15f43208e9c8afb15f475547498e8e1d2474486411d311d262be8ea68e8f39cc3a2ce5f0e87392439dce350e73388c39ace0d0ccb37dc323c3a71bc5118e6da846288c336cc23044519b621142321cdad08810e9e23686430c8e36ac1d38dba8c8f191c6e446438c86375a1d1cd7b074510e66bc8438882f35dc20b46499ae6104a236c72f08da19246b886651b0119263248d8e8e5f356c390cd450cab34bc319cd190c63341c314ccf108bf337421fc31f199110b66368374863f186c18f845f087e323c635842c863f0c7c65d461b98aa18666158c3e86af2efc1ab4481977a0d5a20ec481083a18c47ad441d883a3d8a240c4810c3218c47ac4619883a3d822c9c5931e3618cc78845938b263c92306c60d1e3218cc787460d8b263c8a305c60b1e2e18cc786460b8b263c8223ec47d0c823a8223ec57d1d5d11d623a86411d3d11d62be8eac88e311c43208e9a88e315f4754446388c611c41d38dc288e3191c6e844638c86377a230c46108c60e9c6e044638c8e373a230c6431bb911462288461074e36fa230c6471b9911463218dda8883110422883a71b7911463238dca8883190c6ec43a3874611043328d88888319246cb443988fa10e43328d86887319246ca441788ea105c3328d84882f19246c9441388e2104c3328d82882719246c8440f881e118c06b8c9308a1103e18f8cbe86eb0dd42308441087232421bac31f19790d5e20b862906ae104c1ba840f0ca912964d984a5155517ce4108825104e208c30c88af05ce193c478860d0c350bbe000837100c617cc17741b7858a17c417186510c15058617681b702fa0582307c8af0c1d18d600088c911622262273cab914c618d4273461f8002187a38fc2e90c151c7617580b101111576175808f077a022227ec2eb0aad0d8e17584fc801300242ae431186220d8a1a1c33d06860f3a38dc2bd11011c662158aeb0849138e4be8b551309054e55c815302ae138a272c4e515711c5e40e8ab28e2b1fe4558470d8fee2ac2385c7fd15611c2640d8ab28e0f1ed455643f187e22ada2fec00111310c6618c85fc8e0b214455a46fd909a2ad2355c2f50d5512ce4d484b28df305fc55487728de3000417744df89be2ae2371c2ed02c10fbe1f78ab687e70fcc55b43f587ea2ada1fcc3f9156d12e618984b887ef0fdc55b46dd85d6022236bc2e9005907e60fc8aae865f001419746c189ce2ae226ec4dd15711ade2718ab889c3138455c419f8612067a2afc3150abd07d60fa8aae83c3078455641db83b62ab203cc00300f1075e0eb8aac83bb077455641df83be2ab2357c2ed0e9d09161228ab2848f091c559424384862aca16dc00705b509261248ab28d5b1eb455646a986322a5a353c009153d1a964298ab48d471fd4558412982522aaa093c12715550a2e1458ab4851b0a3455a46a18e3a2aaa336c2eb0cd91a7e3908aaa8d3b1c7c555467f8e322aaa303c71b155510ee4278ab48833212c55a434b8012181a06bc43b01ae31c40928c6718d231cc3958aab18a6315c620834b184e03bc61441d3984e1b4461440d78cfe10646298c5103a6))) (q (ReplayFast.packedGroup 6 0x276624389ae93af25ec3ec88d50a7927460158122939f025c0b082c893971b3455549c78e0a0af40fe4861955a05ac0ee47cb90b621840ed43b1816604a203ec3b100fa049a0b5c16b15711b1e6fa8e151bc21ce2348c6c70d2108ae3e5822b156526e653c8a4e936f128405984208bef1c8c2fb49b5895a26ce1818ab8935f0c0c2938368934b2aac3038b4d0d39266e17e83709333056417249978a4e2ae24cac8cd13191576058855c8a6b29e429a499186ce2ca41b7498f956e0fbc59683f0931b26ac366897a88971f04252844b1309262618482e6865b0e5c66d8aaf155a331c103832d19c633da3adc6730eb51e7649d879c88e3120449d84708e9719cc3a5474d8ce61d322bec93b0af91d861cb87608c87225c3214451912e1142314c39706ae18a46b14461912e11823bcc8970ef1103e1cb840e92eb0e5c19641c186ae0e5c0e040d7872e035a209c397112e0d5c20943a786ae0e5c44b83a68e430e5c1ab87208c470e5c1ab862288db0d5c44b839708d911061ab8397112e1104712465586ae0e5c32a4631872e0d5c318497186ae0e5c3148d5c887f0e5c1ab843e863f0e5c1ab831e885b0e5c1ab842c824b0e5c1ab812488bf0e5c1ab845f1a6d1d9e00587668f7319cc3dc45438ce6150a3afc6730ebd1836339860c8e9f19cc3a747ad89021eb23d1c4810f4511d649d847488fb24ec741847c92d7120475d496789023af24b2c6c7126225ea4b1c1b503720b824b0cab7060611cc1db83f092bf2ad41468afb09b1070e0e181c505c125763318d151a3d20c6419883105cd256e0fa8b0d03f9256655b83b7096e153a4abce09074a382a4a8c39f00720dba4a7c339067e0b824a6c7dd14f6293a4a5cab708ee153a4a4cc690e56319a461cab71c6616344614947956a06ec15b828c928b0d5c1cb8cdb087d250e1cd839d1589192e3258639063525063e487d1156608ac49fc2b709b11ef667682070f7a2ab249cc6731dc2236c3da875f0e9e1f6e18b875d0ad624e2191c8750fb60c8a49bc32514111f2e3e58ab08ecb125c1db842080170e5c3b2893f19b224f449b800a927f103c005493d840e3312240ceb113823aca1cbcab9191632342408397156112060b58aac86af24f41ab863f090124f6556848100820d5a49dce8709123a1249ccf53083924de19680d68d1f1b1c347866c91432ad406982bf114124d653c89bb14a924ce5258a4713a9012e025802f0dad203e0ff880e925b124c235492b8f8211dc27144cd956a034c2664923917220fc172492194f226ec52c48fb91f6277248fc47708d5247636386cb05c5246e17185bf0ede133a018c0310dad246619583f6922f2d1c37349158e4e1ca45634913937628b453c88af13be0aa447b49118656153a2f5caab05ce193c2f546a195561c8c34486a0921f00bc02486d689fb1a3c27e490d940a293a482c5391571097e351825f0e2912262448ab6920300d436b48fb85462752478c2bf1555237e5598a791095224e55a82b71125236e77a8ed51db9234e1d78366919733b410a8cee905735044158d42918f336c32345338a66231226dc5a909b523162d58318918738ec460ce4f1cc90dd6558870d16ae1c52191c68f0cc10496191812506e922fe04987f8917b37a46fe47bb99da1eec67748bb8ca21c7a45ccab7012610d42a7420799da081c67744439cb6110c72e48ad955a0b943fc8037108122ae7648edc91532aac0598126914f345c68f482d9a8220b46a148a5844a089c17048a1956a0a5c0d1828884c308f4130855a913f0a6c14a8ac48ea31d44357489d894a126c257864f1555209e410882690972acc411884a91372aac15f8126904f209c56348999ca639a244bcda7060e36a244acab5057e224e0dd82848a370ae428d4891942e2864563488f916a28b447b44cd956a0a5c266488d904a0b9a355c8250d55222e1608ac49113347c69a48878cea19b2441cab5050a2c24145488184c208fc38b487f8a520b32348c6910cd921ee0b98ac48b5b16b455b42198d4608643084869920e240c563485f8e4619ec37447098e122aca429c85b107a2152428ca330a8e23b2427c52d007a0da2426c245160a091a159c2b303f5212e3b687169093254c210473f8b461cfa420caad03b62c040f0483f956e0c0421883f8835b06b417040d589360354235483d8f161e1c171483b861212da3fac6990fe920e642d88378f1a2152384c689104a15d62ba8b590e11207e2d685a314a5207607087e6903716e42de8a4e841f082410784b6903308940b0431d8376069c556831d0b8515b62b6873e902f0af415b8704902b2adc55c830309be1b04065841a90272acc1248aef0495170655785c109691cfe2d68a508d0b12f434242c994f22aca159c2b305922b12182cab7060a2874201873f1445204617b86f0901f05a40ef480d8dfa2154114887515652026117822d05c1201e01a87f28fff0bec37847fd83fe080c25b42a1852e0a8438247fb82fa1b8a0ebc1d7160e07623fcc1ff04060b923fbc0ed0feb126c23547f3860614dc1b447eb89861fa62d185988fcf0adc14b81a3052116b62d68ab886a32ab401d820303b906fe01981bf0dad0d3e1a7835105c11f7e3e48ab08fb3235c4bd47c189122ada3b1ce691cd616347278e311c751d2e775860a8e933b1476c44719d6e) (q (ReplayFast.packedGroup 6 0x2e8e1f8808707f12e8601581dc882f2d1c20b4463968e118a321cb470c8510e65a384388eef2d1c3bb43a3968e0e8a209cb4708250e9e5a383a688832d1c2204a5796c6295a5cfcab705ca12dc17e83f6973b2e74418882310252e761738831104a204a5cdc3b906170c2c3784b998f8223342894b9793762e565168a1297271a14293851e9723109c21284a5116e23da060c0c1017e077a5c7cab5056e0a125c6c0eb00a61b5a45fc3f907ea0bf445f4b8b8b420c625c4cab50bc6251a03ac3bf156d01ce039807504812e1e02d8394970b11cc1db846a970713a4176857297031d544304b7f876e0efc1ef4b7d924e293a5b9c6b110ba2152453cd4f0cc619bc4534b71955601640914af390622ac24a3cab5128e2bcc44947bf99da1efc6774b6f9c1224247054b699a9a34543434b679de23b043a44b659dde2d067738ee913e22d020b5c16b15612d7e55982b9048e030c1204b5d95720c842938b5b81961b025abc86d0d452d5615c82409423235c50847d78faa1f5c1714b518ede1aba508c6cb0f59140e516850314212d3e49f8a4e969716b42d18a54969314e455c47338166126c210472d8e5a1ccc2c34b479ade21b46b640d781ae336c6714b439c42387c1df8ab696833b9c4fd8ee8967f1ac455545658b5a159452a4a2388ee288a59ec52705f20da23e9caaf034e0e52364c7d315611b1636286c905c50816102820115892cee5098b5d14112cce555849b009d2cc6239830300c52cae1938aeb0dc5164655a80e1052e2ad42c8828894fb0eec55b46a794fa1a9a28dc51b15692c9654089d494df00040c78327114a29bc5594b218da213a44bd483790ea1ac441b4b19864a21d457bc6b110a9259e19586ec927f0efc55b471f83161c7a23cc4791589084e777860c8417082c10984b68f5b249c4d3897a8e3f0b1438f4773956a0a1c57b828c8ed31dcc3b48d411a8634e46968b191a551e8e46b8a0a842f1b9c10b86e48f3b2ad40dd893e85672abc219842f0ffa0aca319c79d0c6511f623e863288a311f43d14417882e1142207c40f19f5035e06b8cfc8c67259c3d6457d92ce3b3a238c57d1cc239ea231c471112e0d5c1cb863288c3118444b84631be52be62308dee92d711846f6457d8afa25aa23ace7f08e92a160788af88d6b03bc35a8aaa8da303bc3688aaa90db21b455846cf81de1b3c555480d8fa61e3442d880c8ae70d1c1708685150909f613e88b10ae62d644ef4a2f8b5a28ba4e7c0a5139d203e4078aac913b125c44e46078d6221cc39386068c27149c29b8539155a1e343094b1d8fa22ac20dfc341037d29ae2d68a6a8f8b06443e2469192521a424c4c8ff0c1224244c449fb89f227ea30fc4bd07720bec30f4a87950e2ad24adc95b155d0c8e1918ab28a6712142994b1b8f9a1d543c386ae88070c1c2014099865602623dec7bd19dd197e3b0865e962f2aac053812c962b235c46a82e2961b29dc52b412f955604bc57b81289617059c5624b09812e137a582c4c50de12c0e3aa86a295ff39f423a4afd80ae1b5a57dc7ff05c12be607982e095eb18fc1b44af195660adc0be824a95db1f141714aeb8982130c1704ae98fd21fac26082e095cf18dc18d491b893a11aa3e2c18d03121f1448d4ae581ca03a41704ae1955604b4570812e95bb1e743d14adb88fe2b1256bcabb157a2b1256ace6515a725ac73c857c95a333b42e48cee959f050c3958aaa909b21345594acd8dd22d0c3754a9f90ea2152334ca9f0cd12b2e3e08ab706060fba564cc6918ce050c4a48aaa958723344d5897a958310ec5b286fc957f23344c24abd9c120eb47054abb9c160ea47044aa99c122cac70547478e8e11c2553c3bb156d2a965628541040a12d2551c8d506492a8676e8ec11d912a7e02c8aae94972abc0dd8a4a90b32ad443888590e092a763c989bf14112a6e45a849083c32ab40f08adf03bd2a6654782e311aa25ea361c6c3185204946298c511292034c61e842c952f2aac15c812c87b328b41ec46938d7219d43e38692952b0eec55b415582aa0b92549cab31a5619bc548cd351a9513ee2e8897e879f0f3c5a884fa930b26145a8897a84bb097427f8ac4951f249449482e2951b2354492897c8d2724a4349866c95070714006834100662a0a545c03306d1198e6a886631a5634d2544c3bb0b721762543c28d15e60a12542c30f07721ffa541c2e1098e1b5a53dc63b063520b625289ab009d20ae415882d05cd26463e0899094cf03945334a6f8f9214d22cdcee71dd213bc2cd4a6d9a8220c46a14a69955a0a5c0ed475986da2c7c1b545e98a4e17a2329c7c10ca62ada0b5c16b0eb22ab2533c0af0db9033e06780d105c127ee27b82e513de27ea532c7c11301298e4b38ecc94c302cc51b4a5f861a10aa525c547072929263e086e4947f2c7c1fa4a3d956e0c0451a4a3b824e2bc40944a0f956a1b545074a39916e1c6251bc427164a109251acab707f22b941f94a3382fa0902517cab7145e0c0c55c4a2f956e121c1fc4a0f8316061c5078ab494471f044be4a1f9556286e059842693fb2ab429689fc941f216c41e86fc94071f7453c8a5894031f4455849fd807a07622f4c3350bd127ee00182e693eb2ae418185f493d722cc2fe49e9955e013415a81fc93cb0f3c4d188cf0c5d07e655781f915c207ea4f1c487109d) (ReplayFast.packedGroup 6 0x32ae24d8a1a8e6b0b1c093425d8c86097439a4a3b81660b1c51d4ca9806a0db2653c4f70d8132966a08d4314da096c12b8666994715f476f4ca180821b921fdc05b07f5327e1498290993b055c1724c9b8d6e2cdc26e446f9c12382c5b7846e934b193c4d241ed83da1b9264cc8b7175127ee4f889fa990b331c5568aaf19b6081c6424aa9955a0a5c60946c798822aa43634c979bfa322a609caad007a304a151c2a90545325618482e49927359421c4c918f8621743824c45807a3112034c06902a9323e67b8c3a991b14dc55c4bc787662f1a645ce131881322601e8a68990f0b1c1eb4c858c8e169a197c399065d320e0be8678990306fc7744c7f8b4e348263ec7f903f931ee5558c511292117a63cc5a70d0d31de1db8605896e181263ac56b1dde1d343404c738eda27c42cb469f8d121a7a638c74d18df1a042b54be797ce1cea636c739176e1cea635cdeb1bf931967098c411c75318e2b18a588c0b10ac213830d0c0931866b0841698bf00ec1cf836c98bb02cc5af47db95fe1ebc5318edf1de61d3c3ed414d829a2b1262dc0b30d152b7e18786f086df0dc456f836e8c6318c432140e781ce02bc0934c5989862bac4a78c26837f13dc27c82e481a3014c06881be8d8b1b1417186510635315e38a870d10da1f1a62ac7530ed62f0a627c22d17f1313630c8644989702cc51d4c498e721cea44fc0e101a61b445618aaa86270c4c44f4c4791fe1d72622c47b06d103e607c80f506d1310e4488a14905335044148d429867233450a4c2b956a1e343e886fc984b29e444b4b5596aa2aca5fbce0910d2382a41bc7dd106d03f607e836896cf1b0435b85ad184923be45788ff11dd2d1e4178ac696872ad43c686fc961726ac4c141ed83da1ba2109c7af14c6084a573c60d0fb5251641482e48d431a842f542139dbe3b247798edd04261f6a151c2a30eb92276484889c8d3f06640cb85f70d3e2d14350493b8c9a0c9457382e287b329fc1ec486b85ea0b9a432cc2b0dd10a364358865158d011e1468ab4805f00bc02343a7874e1cea49cc9e713da2b1a44bcc3305c51f1e0b581de8ebb23cc5a288f6851b0a4c157828c89fb1f1c27e446f91fe0b9a144c2af0511056e2378ac506e2056c235467398ce2b245df82e48c8322dc4ed8b590621182e76a8edd16cd171e3ae856a88c70da41b6815d161503be5a180ef17ee118a240c5c712710e5e5fb80ef12890d5e5a18bf701de2d1c3398397090224ec44b83570c82182a39dcb430e7518a60778bf70c511e0e5a187828aff2d0c2bf41c181de07021d3c0ef17ee0e9a390c0ef17ee1c82311c0ef17ee188a236cb4317ee03bc5a3846c8cab03bc32a463181de2fdc318497181de2fdc4b8443f81de2fdc21f412581de04922d3cbf70b4d117e5fb80ef08bd1d9e5fb876680172fdc0058d111a510c5e2e383168ad7171c2b54c41968638a261fcbf71a1d30ee5fb8d0c98732d0c7154c3784020a4c16d4c358df61c044764c338b7e30c63b789d49343194447648fd8be622bc5a289a111e623f441346d7916a277a023c0470dad22362d686a29047208c4464c2f8d7e25f2016c035005930b60538128985712241b44c2982ca1b8a075c03501d600b2613c035171930960b586a282f305e4371484f8d7e21520c0c4df03021ada220c47b109d104e5fb8b4301de104c39d8c0708811f6e2e3875f0fb52076452881c98470eec5a74c21896e2ada60fc9ab183b23344bf4c1b97ee03bc32a85a7127a10fa397c72f082d3066556803d1829305e5938366982b2ab40b28c138a6e0762608c07507ed303e064881282b3056406f82e4981b21d4605c7c31071019e048806702a90d2e24f834a981314dc1b34c07955237d22e3c5c71e762a0479e45c78b8e2aca331cd3b0cc530164dd8a549807083c10581209803168c2d6873f16f6294a5ffca550d52158a414c82904b62aca5fec5e50df92fee0d48aae8a0b1a8c282871497f305943fd4bf79a0608ac682495d956634b469c895c97eb05fc4094bf3829204a25f8c03b073e1d625f7c30315d600941b44bed94c63b7a5f5c8c9119e0b8a5e8c9ef1572149c5e84a8b890e2a2a5ebc48717ad2fa655c8303064106b60d981ac97cf1ce45f2c7350c8517a617280390bd12f7e55c830317bd010631f80411559022605883bd01112f8e14c853297c32ad415c8ae511052f7e2d186c097bb0a640904bdb818a037c4094bd986060dc25ebc03906e52f560bf88fa97a71d0c3a34aef88522bbc2154bd18b460c0c25d86c0979f0c0c26e4bcd9a82095c6a14bcb956a0ae4076888296d31fe4216c16903b90c7e0778aab18a2252418f41d3885a03be6138c2903a603bc55546c99a4234d45b4422b84561b2455a4b5581662d525e4c96b1c012f1e17080b1084125563e687cf05c510b621681251292314a34ac69512a92f16542849717092f0e3c986ae96d7276c5b589dc97830c0c55b4bbf80c2019c1b644798dd61ba4566804110da0762237c46f08f10d8e05a80b306c62aca5dec16b0e152eee70486091c152ee620b8d4b1ac12ede70489891c152ed6556803b03b6019402e812888a71b443e0845307bd2ece1dc82e0976303341724baf82ca253a2adc17f0ab52eb605c8240975724745614ba988422cb42114a5794ae293a5d3c05b070a23b25d2c16509bd)))) (q (q (ReplayFast.packedGroup 6 0x17842f185690b0a2ad435f83df0f822e8c29685f49acb2e8c2fa4d638f8217d2159c17b0565358655a885710e21c126afc8770965357655781a70a8e346a2b5ced51d963b743058ef50ad530b6557854700b230b2334c6690e092de65bc8a0a9ab700fc4ec4087810e01ec2134d5585c2134c4b1c96315f928fe55b8a3f07e534ee55b8095147e354267dc761155e336c6718cfa914f347c4ae8d3b114d04be00f8019015212dc2134081810204bc048808307e5020603d808107e5354e4d188cd116a23b26a8c095010a0fca6a5c529101d32f62f886c488bf074c3b08ce3191e348422f8cbd156135263e7866c997311cc55f49718c4632e249ccd2d12e11cd649c8ee6815b2aac056873495b32b6455648cb89d22942106cced19de2abc465820c8e1f02d438781269a8f21745584bcf979e2ada6a2c0df018a090a69fcab302f619e24dcc7dd137134f605f80c703f134de23989ae9a6729e42de8ab30166053a698c7dd149d11361f9807507e60fbc565844d12f934be28b89d89a53249c2ff47f5876e1fd25beca7716f9349e49f843114691f7e1158b8f0fbe2aca68ec427094a23b268dc20300a2170268ccab5150a22945c7442d955a12dc3fe842c9a2f17542ef8ac49a27290452185969a231b346664d0f8a7a206a683cac71122341a686c0c5017e326a5adcb5b09bd342e2548b509a132714357482b90c620aa18ec6bf063933fe15e8cfe9a0f289450a4ccd90ea3332682c8750fba1f6a1a2c3cb068933ae2bf8784911705ec17242af855e222a616c2c70d2d2d4e1158a50965716ec1a5469d955630b4675467f8d3a2d4c33f4af785b62b123edc86315ed1e5e0dd85e70a3d083610682e48c4b37a43128e0318761dec72987830f2e1f6a0bbc16302ee2caa681ca1714292c0e3e68b029a03031406d81f899ff05fc1ca455f89da157a67ec17b049933ee3b58b7b927a323a474caab00b20b1c5bd48e591d223944ed4cf98c960b8a67bc5b51589312e2da834a9523216c4aa86fc918f2a4463042cd8a5a0b323b5c65f118e2a023a8c76b0ea12dee55584a1189511ae24b846a8daf345468f86d71561294e5298b7b14a12c5e5558135162d1a9637e8b530d492dbe42e882b8d7e1bf23becdf50f021df47048e0b16de380447f896b105633d66a5843899e714dc55c4cf1938228225acc125139e314a4edc9df16b2276a626cc4d07f533ae0a482e499d31ac45cd45758aea2aca654c7dd14f23012456c01b003200744564c899c2e1e0a5abcbe50cde2ac2390cab10e4219bc5f2471799122ab2330c84110c22d5a108c66104221c5a1a2c34515bd277655a823301ca220a108c2110839220619b8ca8883b277447d888105cd0c5e18b841c99cf21744274ce58b720f542cc4ce180b6214266fc4a91405337655c8aad02d21adc06d81dc8ea71d4c3864a1b879a286a402c80518d132e63978cb9082d1cce45b88b50e65286e24d8a1a8b4b1b342d2468b80521a2a2c8cab50362164266ccaf91c01335e733847499ab26b43534cd398d2172c6334a1b8b72286a585c6b31615320e55985b9045a320a36bc6651979110619e844088d329dc36b443d887a11a265fc8610d452a4e5498c6092370ccc48d4cbb824a191a64bce171875324605686dc98af325c71d4c558f862dca627cc8b18822dbc39c8a6d17c930e61dd8121084d24ee0598ae08d771aec0c3893a917f2adc24388be9657005c0098b2a8d3f1a7c555483790c620da541c9bf0f9a31523bbc011001e2a0a230c77708c10e8e1d184608ef31ddc3bc445787461de218bc31708ad10f618b843c8f0730e43c14c3f9872390261dcc391c7d103e2078c3e81af035c61f44399ace10e2540ccf9187516f654085bd1565146e65d851a978b0ccc5e2484b90962ad260cc37518ad2e4651b8b9094df062c53740e781ce2aaa5cdcc9115691c7e0c3871e8adb27042b6435391b20d4a264c9c10991273e60c8ab48c0f130c62744fd8cea13f2179c2f31735140e5a48502817302e44e741af8c0e2aaa0b6c16b02d9056604a8158805b06bc0164643997e190a64dcc9b157124e649c8ee899a321b414b86fc984f0cfc61348d3845a08bc4a741a58076234a0d0c1a503420b824b8c9710c85309e0d28c269903320477347db95ba39a43ed4c2d95562b3c6164ccf919a2822666c7c310a901fe120807f0491332e6a5872e997b32f4364462982ca1a6220bc629082d221632c88849993268c4474cc38d721af41714cc183ca0b8a55fc9a3157d2d1e6a08d430c062d1a2d3c5a70cc932fe68a89708ad71d3c2b548c1918211d256cc1df15b20772196c32d1875310670a8c4098331ac443a8c90975f2ebc1a841ab955a0a5c0d58c18992f37a464b4cbd9972352a622caaf19b6081c2094b01955a14dc14b8c451832253a340cc690292319a2b5c5430e9a0c5c34084570ad61072270cab90d822c04270402d81d200b25fcc1a117f1212e35f8c90900b319c0a6c14b029920064118805100223ea384c70910960b9a5a6cb4d0261321e6438aaa99772ad41148be102fa32da65cc66f1a5918867738ee90b0e13e427b8620996f03940748ae502ca2caa51dca3b1555312e6258aaa996b22bc15189de99670e943ae4c47915e311a658c03b181132be6a08d43128b095c4a24cad86f20dba627c1a1189d) (q (ReplayFast.packedGroup 6 0xa1a3ccc49b1709103e2078ced01ae25d46638cc5162233ba31fcaaf155a06a43cc4539957214e450e4043955a18fc02143e780820f9a17bc33105ed042608c81089117222c557484992e22ac234ec72b0d39105e21f84168e1f1f7458c445f864a32f221fc43f08bd1aee00889628d4b0624685468f887e362233fc18b0d7518d6493893f025e2ada2feca771a6516963f18d088a9b346c55744d59ad62aba0bbc00f02ed12465b78ab4859b0cd4166446590ea315222eca2d0a990d7652a8b7714a10c165b08ab4854b24c4347422f9a962ab2116c2bd0e1d077e33f8aaa83bb2b0455a419f8d4a2ad20a7c473100d026e00e80190419022e011801f0419004e199809b067a2abc232846711b2022c00985bd145a26ec5bc8b97141232d45568b4917f62e3c54e879509d2343c2d2863511620b740a7875c80270ccc045833d06720cfc04d8aaf089e119422e846711b22ac45cb8b79155a26ec5168a0917f62e3c54e879509d2169416e8b49033e1b343e8885d102e28b454e89bb14121e542748b9716f22ab45fd8b4902fa2ae400987d1156e2ab45e08ae90e7e05944dc83f9179e0d440ac8812833f0b841758d6f05c622c43ae82cf054a0c120a7c2cf0609047e498888681170cf404d84651556077c2338459155e029422e833d01360ccc46c8ab91b5e2aac163819f023e022c059812700b628b439989bb16f2354c50484910c262ab4213814f17f625cc0ac82e50ff205a469f81dd13720d7464d41df97962de4556419f945a26ec54e8a090f2a13a440d87d11561047e55582c701662134126817f145a1ccc4dd8a7913a9037e4d68a2b001102f65a48a0c81370cfc19c809a8177316c55540a592762aaa04dc33d155e1164227845d08ce236442480bd114a029403782e1023e08b404d82ed156a2ac411580bb0f1a1e5455684e9157214dc1ac8a5281772ad41158b6e814b22941158ab1156a236422e844f08b2029400982eb045e02ec06f833d11b2229405282eb156202ec1c78a2d141102f655580b3058e2b8405e8aaf058e02cc4528ab5156208ac46c806f01060b8408f82ed013608b40ef87951376067a0efcab504562dba05ec1df114a2ad4558822b0f2a13543ca8793045602f404d822d157226ec0cf801f12b1135617082eb045e037a0efc9bb145a28220cfcab909d2232c527881b156e16b441f82e5145a284c5a484e514f2351206fc38f156e1e4c19284e91196293c40d84ad060e17f445b8953178d02ee55a822b0f2a2dba052c8a5156a2124558822b05c2047c052879516dd029655a822b16de1b344dd833d0f1a1174116822b05da2ae4274809b014a02ec557844f11b2232c40d8ab712b212b41838ba1064a36c40cf80df09ca28b429c8a12833f2ab40ff819f09aa26e40ef8d4510da205a6d8c22b016a221a5d0c2ed031e35ba424c45d067a2abc22c844f08ce36bc42488a5156a1b3455888d900de0b8405d80a5013626ec55a822b155e2ae45168a13167614e4556820310ba2e844e34849914a2ad411586cd1562217437e87950f2623642748db105d602c4117838f064a232c527881b156e12b418385fd116e21226d8c8a504562ad43668ab110ba1bf45a18aad17f62abc10182e1014a026c4e38ab9005614dc0ee4893956a22944494daf95560b1c6d349cb858e272c40b4d0f89d2343a6d6c5bb0b6608126d5c4b715dd318e1b08c629b5312c45448ab69b4f2aac0598b32995b29e429842f785ee32b440841d783ae2ab26d2c52700c52eb605e8bac9b47218c0f64bb183f601745d8486f95660adc51946a990de1aa2178c2f106152b9e7778f2715cd164655a85e70b2136862c284bb10fd1f4e0bf87d29983088c6604d9f810a01ec1214d9d955a218c57a86ac86d701041b54d9b80a212d2316caaf057e18b26cccab708ee023c1f8421585ca1fe410a83809b2f14b43ac4ce999d22ad215ac2b5027e0b6a445c5c103f60144445410985f604241774b799376108202ec1fb00ba0e525b0c43b16c21062506cb791419365667f81f5960e07d2548caad0a5a1c5a034cba300d20fe2507cab50fa2283c5484b05960a0b8266ac87514623352362c6b10d8a18ec31746c59b0a2fac49786c480732adc2438039173d2f662938bd89b2724a455f4d91956e0ee417b83f6884328b44668b3a802f005c00883d50b7210826c7c6ed0dce0cac24483f09b1b129424d897e99632d7c17247e1873e32c2347c7e10d1d109645b88b50849266e3e48a7914a904f609e899a9b172adc24285ab06060fe209dcaab027612540964d098f0e34226c4c45f18c1361e7338ad29b0b2fac4c64d8382f607ec066881290572acc059884c8b0b178c55a85850fa22ac22c2c5e30b0a2ab455a878d1055360660181fc9aff1f041ef4d7d95720c0c5ae4d7b80c200ac0944d79817e031c4ad4d27956e0c046934d779556033c1708053024516162c28ab09aeb0e644d5897f156e1f044cd432382fe0c8a2c2c585156d1b5624a8ac48da71b543698d6e9ae726543c9879509d135c606084b69adf12a417184e90c6916162c28303157134ee0428d3a9adb1ff445f4d4b834e352a6b5c1ff02f607ea159caaf056612da6b4cab90a522e965d28ab89acf2ae40b283208b0b14742f18ab50fa22dbc2c2892f12620c9259cc3f106d20cac65045859672) (ReplayFast.packedGroup 6 0x2fe46148ab302fe29e44dd8a2d083914f61818376868b0bec1a2431b956e0edc41f425b842a0a0c13f827904d614dc29e88470f1a0c6c557880f15621e543c984e9156e26ec07b8aaf060614dc62f80df0e521c9c36785510f82264c1b8880718c6120c5128ba3142601dc551825b15662fe425b81f705c114f61418ab70d9e085413c80df13761ca4393853d059a2aba29eca0d0cfa1e8c46a853d156221746668361156619b45ff85a3154e16e42cc45518f2a1e4c274855109c61bdc4438aa28cdb264c4b68c6284b713f45584215842a1f445584215956e2ab43c6827f04f209cc35686df008218ec36c82151a6e1daa10acaad10c61b3c3c68855106e1c0437a8aaf1566154449884e9071e1d442fb80050cda16940bf89711026033410a825b0e151ab655688630d9e1e3442a88370e021bec37a8aaf156609fc13c86ad02d61fec1d9823d0cd92b663c689bb145a2852560c48317b11dae4668a0c8cdb19b42748755156119b64c089850db6235433682e30eaa2ac2397cb4b07f11a4633a86908daf16fc5a84417872e345434381d30ed61b5c558872f082e20a453680050419127e5818ab0876703cc1d982f91509094643983b4812b2acc24180ab048e094404a89431656127c1bc842282f3058c0bc431b955e0b343c68aac847b235c18d4237846e08f218ec1bb063a2ad254fcab90b4606fc53884e5153705a41724a7195720c0465345c3956a1e342e14a69956e168c491403785ca1fe401b8a68847b08f43084a6b86061f82532cd6d03b5283e4978931156a20f450749b3956e16b44d9898e94a305fc0be82e105d620f41718a318952134232dcdfd1916196c7054a2396b2321235dc8290d75287646c833d1319282e26e817b01b607f247ac12503a631440688c3c855b23b415688f4940b2abc3fe89709397378431243d595d60b841ea82f985f22b7a4d8c16b0eaa304a0d9c1b30682240235dc66f14da2acc0018bcd05c9037606e80330d7525c655781fb15c607f2435c7bb10d608324a6c7dd153d252e1938598926f249c3694319941625941c7429b85360c6238bcaad03461c5a487c3bb14a11b7655580af1665028e04680a30db923fe026812291f30cf43cb468389461a0a447c53f0a8a2b122fec5bd14f217f40978cb08fa70b843428c2883c707fc0b481e28f8f1be452747758b5a2d2c4cd86f98b7a2d52326c6af09a21f1a2b4c5ad0ad2295231ccc690d3a319a2fcc3c3156d14be31c84ab8c9a0c6a234c47314c90e8649389a3119e1af41d089868823022c4ab43db8b9217e21d0c9bb0d7a233c1d0841906861f0445a89a3145a28541ed852f08220daa20cc9bb145a28221d0c1890d7a061c4f288b51346079420c8ab903ca1f04467846913fe23b447c83a117b22ada234c7c1172e28b45a488ed11f20e841b88303156d10661998a9a87b71af44678ab50e7e0d0c0c487c1116a268c0c589bb145a2854297836b00b619343288aab155e23fc51689bb142a0b744d18927034e10641a18ab50a8e11a416387d307b511a6559894d1b422ae220cc88f05560b3c2558ab5124e1f746af8a03083221c456382d508d112ae55982c707b611a4346823f0df20aa41d284ab0ee923fe5568a0f156112ae255890a86d723b447c831b07420daa39fc18b030e11564dd8a2d126d104635e8189030e27941a185e700b619445578aab0fee2aac07684550822226a369ca77161a2d8c527465b9916313c47f8e088abb15742b945cd95a6160e2c68e64860b0af415f83048883100c535865b14e10f7625488cd0b990efe2d18ab887572ab45fd88410ffa2aba165c72d0e690a863e8885d102d00265188008853f0cf459840099362002214ec8b7116a2bba0b3c33d1a6d040e02086ec819f0d044034049903613a2018c03115621f42018c78d155a00f455b8167076e35cc557878d155a281c5028ab70a522fec1a7804902ce0efc39f8d2f053a0a7c5558aaf0f1a2ab45038a05156e14a45fd834f0092059c1df873f077634bc14e83bd077212dc18083ef174a1b044dc82e1019e13c45598053006202ec05982c70b06147428884a3092a12d408188c504090a7e17280930606263a14ec3bd07760efc1dc83dd1256288c2258ba50d9e0b8405d89b91565059e3c68aaf155a2fec294834f156e012450287950f2603dc2438922821f16bc67b40f78b5a168c46540498f1a2ab42948ab7140a2fec55787950f26080c56c8ab102ca1f44274873f01ee012448783c108ee110207bc0f7140a2adc3c68aaf15621f443ca879309d21cfc5568bfb115a043c0b383b70881059e09b86bf15862aaa07bc78d155e2ac43e88aad17f614a41018ad902ca2adc4568a05140e1e543c980f707720edc1dd83bd02ce1e543c984e9140a1f44557886d139626e455941679ae635da07bc037155e080c03c8ab709d21cfc14e829f01ee0af415086cd15560b2c3698ab7060e28d41d5812081ef13a455b8aaf096a059c2a28121146a03dc18382fb131a35bc1758d76921f2abc0268d73155511063c68aad17f614a4557834f1246080c56c8165156e22b407b896107d211021a7caad02d207fc56c40f788ee252c1fc808f01ee0bec1a7890f05c1146628c85fe92c7007c00c893f184228da4a9c3f90f8211cc617493b9a0234f426e45d98b0a1762143c86d10ba))) (q (q (ReplayFast.packedGroup 6 0xb2655b8091155603b41dd828304f223344dd8a2d012a2acc2cc85bd01ca03a436783030c260b24244845312fe1714497832508320b4c466892f064a285420c899d1abe1f744318a19142e21541908bdf10e205ac56386a513da13a44ef863b11c608f2169caad05a605fc49988b70652059458242d384f20a0c55b8091155603b41dd88cd0592114c49784890b8a0c9420c8a451376184c181827f145a025455987dd0b3216f41398cb710220c4445b840506522f44592889707e605ac3b7867f06561c345ce8ab085932adc1dd89bb0c260c0c5d185f4817b0c0c1b88bd901790246466809081eb0214177409181221f44558409184d609e413f80f505060244164835d05a62adc18184731376184c1b4804106e22cc43678aaf076e0b7455b830304fe09e4135878d064a2ab4407800108362a1412d8b4a85bb253442a8ab310e60d9454287ff145a22dc61a8a150eba1b9c6c782cf05ba240c17b4365956e11cc18181790ff6256420d816b065622321aec85d15610c8e2d685a306b90b4e557826b04f209fc141809101ea0b2455b83b70fca11cc18189bb0c260dc459883230fca2adc1818ab110ba19d41698aad106e2acc40a8b6709ae1fea191ca850ffe22dc516875d1206241c1918613156e1e343ed8a15102a21cc50c82f68647203c4ac841b074a0cac2d68d4704bd0bde2b18b4a85a730a45fc825b06450b2655b89951ae62e644d58931125e0b4c4e486c50592117a169c6cf132a24c44978ab706062e6430983690082117c0318371127e307c4c58d73145a106450a8c471562037c3f1885d08ca2dcc5418aaf156621cc2fb8da906f62244488822f096d0b2655680410fe503d655b827904e61b3c0708c1f132a35cc46687c1127e22e44dd8a2d083228545a480fd135e2ab407a8039156230345ed8aaf1566139410ac17b181d03f6243803d0fe50246558828304fe2abc04880bf01fa1e343b540fd956e03f423980e106062abc42e821504fe1b3c1358aad0a6e317c407837b0656256207ec8cd01f90966601888a812b168c1dd80948393155c58a40fd956e0244557885d0fa20854141827f04d61b3c05f83031376283456c87950f262ab407b84e90a6e317c271880f01fa12dc1bd817586562b2a05fc5270a8e147a04ac5b90b3102465a4885d0fa2085455b828304fe09e413986cf04d60c0c29980fd06f60cac33a82c9073e0bdc05f8483012202542d685a30b52135c0ba847306d207241698837155905d655b853316921f440ba885d1ae625320bac9bb076502560b58ab7060621743e8827904e61b3c25b844d07e623544fc8b1507761c3c2638bc3156616f40bf841e81230bdc13f827312e2025c367821510ba2d2455b8303059202fc24180fd06f619d4195826b050614cc3e8827906ca120c55b853316921f4441b8a17143220e4559887310f226ec1d984d7012209640ba80ab048d0246559848307360e7c1ce8ab7083a131c048893f0af20f0c631898b012a267c4c040919a7628fc2cc80910b6e2bda1b2c84106ca0fbc4c785ad0b460b4c4a6870f00022a146b943ef956e16a422483ee898f2adc5a784b7147d10762de8a7701290ece18186c109ce2f7c2d48b4b06ba16f404a40bf818e02fc4b842f7956e0c0c5a4827f04e60ecc17b86b687672d2455b830307662adc5a4832887670604367821510ba2d2455b830305922d241ac826b05062adc29987d104f209cc65482d285930dc424482c886f7040c43242f781b603144b842d385a616f460242d3812a29dc60240fd890e03f2164c36d008219743734215956e09fc13c86cf0e4e1ca410a8b4905922ab43c6883710c6285c50c8ab306060bdc3ed88790df61c045578ac715620d84169821505922ab450b87270e521e34367827905ee1f6c43c8ab106c228645638701106e218c139816b0d46184436d883506f60ecc04b881285a7137c3fd841d10c61e3455b86cf0db61b7c38a849f05a6207c11e84e8883b107441a83750c2219d43aa83b3162a25fa20ec78d0d9e10743aa83b3082d107613c82730d9e0ecc1bd441792fe26044988b1486f725fc4c0893113f22c545fa86ae85ef1f4455842c995622abc1648ab713761f445a58215169209fc13986cf0606131c17b83030fa21224239855116e61c0456f893f08d10bde1b88399082e20445d182f706f61072263c6cf04f209fc10a82c9156e26ec3e88b4b155e0c0c2638b491749131e5a48bf1050609cc54284c7156e0c0c3e88b4b10ba1b3c4a687950f26154427487c11a62201c4c7806d07a9131e55984c70fa22d2c3ca87930aa213a43e08a4f100e3392263cb730e02131c5578ab700ee01b451f84b702f62812263c2e105d2015c40388810d1a1f04234848312fe24fc2748d3b13ee2a0c4098bd50bed10763fc84b4882f0f4c5a74345955e080c6cd42c9956e0b2417d83b915bd0b2655b8279155e096c16486c319f60a0c43f8efb19b6085439287230b0e1ca43938e33098e2b9461e8c51081e34944a48c1b1a42198c00587691ce216f476a8a7714f229d45398e471a5a22443648cc71d8210e4230841715f20d142c683bb1e4e378431243458b1a391c73887e91e4e272a164c3451509096e5fc82c8842b085412d8aaf050621fc4668a0c84b72abc423884304b608543918725156e09fc13c8345150a) (ReplayFast.packedGroup 6 0x19b60128ab8842b0854559464788622ada31ac5491895189616e8aae82670c3c0998aee85af0b5c5564613955e360c559430b8b7a0c2a302c8e1172d173e29b878d155914ee14c85cf0a762e2a2ffc77b0efe301c70045fb935622c45f588ec802f1284059830f002d15e60e986468227044c0914567864a213a2b2cac90d023254313455799c6323a2a8cab7024228d2298cc5d156514661dd83228a0704943598c5289f70cec37844e380260352263c34115150c46173890917b10076011801d062111362fb8566889328b4619441f897a2ae220ec84512f5101e69c8d4e880b07244c0892916290ff641e8d0487ef09a44c743ef8f7e21aa1f1c3b71b550ece5568203007617ea1cdc02515710da642e870f06cb19d41524363890e2ada1afc0ab12c50d7651688cd14250cbe5f8860486472adc25b82e5010e28fa188c4b705fa0cba185ca7916a9094642b825085ef0c3c40842f58b7a16e452a42dd82f607fc4b841d7800a008c00e8ab7076e11cc17e8b9f08362ac419585ad10ba097c35185f702d6040c0eb42d78076080c0ed42d5804a2ae2169c863059107ae0f588f685931e34427428386561c2a13fcab10fa21842135c32504b507264bf8b7512f905764d386911531030668a8848812308140f04077956e0c0c59b8bef00ee009e03683f0804b030404889c10d9e009403b80f100da03945558927134e260455b865314020c8a012c091004a03cc57580c1138224dc558402581820244493826b0182249c04886cf134e1eb44c087c11422275c01282ed09861462012c0910182249c46c8283138209fc1708ab7004e0094181880706d22ab43c6815d0a0633fc5588b1b039109ae55580e915d609ac2ff4283898217fa060c0c10fa22ac2135c84701222704074868504b728b466740c184fe09ac12d878d155a2abc0608537101d030612d8aaf0f1a2ab413f826b0182080c01d884081830304048825b0f2a1e4c4e08ab701ee2adc13cc303083509ce24b8c7684d316f42b2425b818203cc04880f10d0a085a08ccbb11025030604880c1155603a4072868516f203045558091138209fc139826b04b62acc05982690f261e540248aaf175a2b9409981190e3207dc55b426981822aac074809101ca1a1410b425b955603a404880e515d61a144e089b9126224bc1928217919a10620aec78d0fb5030604880c10976058a060c16304d6024455b8aaf04fe1b3c59a80c113822ac425880df10721e3443988cd183e28b44c58c4281832ab4060830315862e64067815d182107de55685370181058e466821682bb01b4342411d979a199c53640c183ee2ab204bcab7096e28fa048cab7012223640ae8aab01da09e455887d106060394014827f04e609ac060809102ba2aac0728b79091e09fc141809102ba2aac5bc8b2911b21b3c558826b0a66034c13c827316f21f44557811d012e02e41ac8329180904765168b7906061b8c0b5816300ba26ec3e8885d04d21b04226832b0e160474457860f13de276c37c411d973a368c3e083f9127e29f44dc87c681832ab429b8a2d023a2ab429b87d106063054614816500760d7c0608359096e0b24557825b18090476170848f0002047439f8a9d13760b8c5578b2109d203dc33a8363101e12944a98bb5096d0b262d18a7d07f1017655784b700ba01342a28c0312b509a62d1877482bb024401488d904e61b3c23389ab12ca26344bf8ab7127e24bc3e0815d042e0cec247826900da20f432986c51a0a2abc5588189138a1f8c5598b4b14a216f40394269955a14dc55b8303012209fc135848f00da0fdc0fb8aae842f35cc20c41f7901e1ff425b803b108105764d5809111b2119c4c6892f04fe09ac4b2815d05da259441e86c482bb0bb460a804108bd04a633d82e681eb2aac0268bf2819705741024091956e032c2d18ab10fa22c8c2d6809115560394074827904e61b3c69489bb14a632a4602893f156616f43ba80b316be091c07a8ca9156605f455740f585c21ffc4668613025236341fe87c101ea3642094c93f0c6a109c1f1810881970b240488aab01da03940748ab704f223341e783031376184c0658aad03ee032c5568091155603b416489bb0c260a0c13f8a2d04d62adc2998303119a0f3c07280e904f209cc367848908fe114c4bf85c51b1a2dfc4978325083228545c982171376184c55b83030ffe09a43ee89350c820b5c16a82bb155e1b0409485d084d322dc4dd8ab706062aac55980b3176a17f418889d502fe1b044098d3b037d085e5d28ae483ef018c0fb8aad156e0c0c5d241f785c20ee43ff81f7080e12dc1fe8ab10fa217f40b48359180904a627a8007111d032e0488aab01da0b244dd8613050609fc516826b156e14cc18180d3119a0f3c07280e904f209cc3678ad916f2137c3608a19142e2e4c0658129156e0c0c4dd861309be218c3c688cd05da2e9404b8ab10fa2339c2588aaf042e24d46af887105a60d8210bc4df02d62acc33c88130b7a01245a7863b1a761c1c2fa8269091213ea094c2e100020ee418587ff116e04a426f816b0d82218c3c689bb119a1f7453c8b510a621584307867f0c760b9c17a8d63042d04a66b2848908fe36345558ab301662adc55782dd02fe07bc4ea8129177e17f216ecaaf156619e440985b31a76223c172810113d10b4e2e8898b12fd)) (q (ReplayFast.packedGroup 6 0x3c00686f11559037e025800f05d2003430f8275161e19b449884e909522abc2a38057072a05fc58d86f11559012e33681c31626089c1128ab1045608a455b857300aa0d1c025861f04ee2abc2a3805715fa26ec0f983950b82217469480df096212dc11d8239146e24fc5298c0114ba1ddc366804102ea1c9c39484db155a1e3444883da82eb010408181750dbd0156555805507ad070e55b866d03861b3438c8aae838719b40e18719155d070e0e1808905d619b41de871d065602342938ab110ba0cd4181837b0e461c9c39287d1038a1c04557854703760adc4dd84b1039a222c3fc838f155907360028d7505ce2a0c58a41c38c3e19b40e18399068e0b840e6861f07320b8417481c3038a2ac43e88aaf0a8e0adc02b89bb072a05fc26784e9158507365568aaf0a8e0adc02b8afd039a0a4226dc66d0de22aba1ccc4bf0c6e2aba1a4c94306d907360e685c084ab095427984da85ff0e6417f836c838b2adc30f85e7038a12fc5e241c58a4e2abc1a485470f2d012e0e2804a8e0308a438048bb8126263a446c5e30976147a36bc8d70dae2c52440c16b1572168c5f44137955604dc47f4141990205042cd45f18be22cea0e9c1d31502336c2bc487f956a03b415f828483eb07d4557486b9a2a2ac45dc86870cde34b463c47cb8f9632fa330caad0a6e1982222c4450ff116de2d885b71285096612c8aae90cb2abc02c82bf03e5218e5558c511292195242bcc8f127a049212cc43508620962427c3610ac62952424cc79127a197a1d8caab058e0ec2423c20303fe09ca063ca91018e27f241bcaaf180607e2362caaf057e1b12415c18717d6268240ec68312b912e62bc8c7887a301641e843a9875212e23b3cbdf16b6266239ccde1192e1e0c4ab8dfd01162f346f48c7f118d04960928a8119b632ea386c64d18fe1c3466241b98ece06e2164c6650d061da44ae82c883af083439c40218042075a2feca770bf91f8e4a98ab68a33146455b41c1879607023c1ce1918751d8670c8c3e8e3f38643c146af9c2e30fa2ffcaf90bfd1aa657c8e028d2325ac2ff44399a9a10e2343cd4d18c1103e2078d228017103c00540d781ae348a341c0d71a49199606b800a872f0e5c332465f872e1a1a326c3971a41074e0e9865e887f074c3b04125824a197a1d5c7d50c9900de0d18036818310fc060410b8f1a0eaa084c10b0211180e00686ae8bf706442fd40bf866a02fa1eac4d307a9152e21f88488a77152c5574075924e01d2271c3b709c50d7e493835e85f30cc417c42c385861a0a06ec33701b9140e2de882a876b1f8c55a402f81d20d040e2802e8747121429d401d861a00720daca1913261aa20bbc1b502ed066e0ca819a8067378401940d599b6103c19688471aae0e8c64980d514461c7a0dcc76903710b2664983a283731a441d140d59a4a2572019c0d50ef200cc663897501ae3454691832d114d03560198cc712ea035c00587691a2a348a019c03319b6103a019c00b1a2a348c3b484570ef235646ab88a7059200cc41b8c53024a33ea019cab31a5a34e46a78aaf156206e408e8c8f076a00cc19e85e708f6336c6718975198a035440e43b595721e3408e8c8f08f6336c6718975198a00f420c88d90fe62ada18cc8d10a0506e6628812519f500ce01981b9067e2e32164c8651ab22ac43e8885b080e314c5578cdb19f60ed46968d39156e353c6a08d430c0604744178c8f19c625d4662803d059223d442b88631ab22adc36689ab06c6355c4b2862f05da0224170884f15710b264d586cd0f1a23341648c1f0a0621e44c58891063121960928cfa90c71e2c45d4857807a23644ec8ab8909f123c59e438f93561b343c688cd0592307c281896510f2262c4c9838f11222b1c5138a14879704943b040d58796035238fcd251a42198a281c6510e3d0ed63e1885b024a140c6298875076a26ac3c3878b09d213f43174407956634ac3378406823b20a404d87bf02391a963e1818d0f0e1d543524847801634943b441e38a6e078a422c9bb13710bde1dc82f690831a1455c4835956a21d467447fb962a28523bfc6230efd1f966fa8dfd0d8d1f8e42d8c2a8e772cd439d86848fb7182460447d381460b923e3caaf057a05fc6ca47ad86562ef23d1cab9156e0c0c1e18d648eff2d5c49c473b86062a2a33eca170cf9199e56486810cce189a39ccec115723b2477088db0f6a1d3c2a1831718de1d342b587470e861cec39c87210d0232047778ed51db91dd63ba8ab68ef728b44ea4775886228f23b5c4f9145a276a0d6c1ad0fa5138e23b84e28e332aac02c8c868b0738cc55b87450b0507ae0f588ec8e1b081c55746c78d8e322a380c5851511018603089d08df31b4435f82848def322c6208c070e711bc617080351aa91a5653f8694888f031c2724445888e111410246eb8cda11aa371caaf03fa33840fd4637866a06ec05f454b80b2152a255c63709551b7e48b86ea8db31d7c30685c7062d1b266348c6715921cc45db401f803e006455b847312b1066e0cd8af28d8b2abc02c8a4a8d872ae429b8ab706062e94239814f07823592357c8a519211ab62448473183d07d60fa83948c8f23345ca42b59aa20ad203ac0750c8e2bba348c8a719250b7655781a305b909ae0c5818704d50ac61588c9e8cff26ac4b2462b94f21f244dd87c50c55) (ReplayFast.packedGroup 6 0x87615e805b095606a40fe878d03ca096c1328ab70d7e217455c85370606156c1cc832b09e6046c37286ed131607a437d821d15560fec32b85530e7a052421684b703a2031464d44ab8956085a282c11b13f90e6e0f486fb0a0a00143fc80830736048a17ecab70ffa096c13286bf057a217402d83f507f222fc19582fd0dca1bb43fc898b03d21bec10e8acf02461cf41cd8741092219640f283fa8abb07a428244f385ae35c2255c52d156e1afc15e885d15720c0c2d1855b09760e6441f8d67174635f41958d650ece123c01d806d011e01bc0358c090dda1bec02f4375957212ec2554221844213a212dc25b1086079415e805b0f1a06a455b86bf10ba2ae429b830309e61ff44e3855d13760dd4280455d956e2ae4181855b06561c2c0b58c9b06a2031425b4375835205ac3cf822106a213a425b89b90d1a2aca12dc3750aba270412d8491057a016c4cb89c103462adc35f885d15720c0c01284bf097a13cc0d987fd05c2256c25a85090a0205ac2af85ad07d6266c55988a50e39157e55c8ab709ba03146d284b68abb0dd455c89c10976096a1bac375042d156e55b83030b460fc2255cab7157214dc18185a306521eb41f8437580b60af41ba849103461afc4cb8ab710ba2ae4181850109e605ac21a84310ffa0d44272855f05c90dd61ba8757156e21742804375857a016c1ba885d0ab90dd655b8997145a233435f885d0a0205ac3aa84e506b22ae4529837509d219ec48884ab086a1ff417389fb12b622bc2ad455f818a256a2aecab711021406385827f065626d2279c85d073224642d68714845b02d4555822d11362e6a26dc025113513660bf8c7c88db00943688b42816f08a45af40a79556029c09a80b68823197c5f28de118921044209445998a230f455784571292081c42b8c7f19b6195222bcc3d12920702227c8af084a20ec2f54441878611cc48d43ef98920f965e6882917750f6e35d8be687af34d4435437386060dca1e7c9c116f90e661fc8a3507e60cac244885d0dc90db65568529069d0d7e5168d52841b2b24106435791b2129422c897a869b23643e0844f12f901e6101805100f102fe25d80be86932aac15f8b70868f0eec2ec4307956a179443f42d98af231e45f28df518921b24209400b80162ae425d833d0a4e0b0e55c8ab70b4611cc3d14287865601bc143850085571db44f889e085172f9408e864284ef37ac324402f896e2462005cab9001600bc55a8701156d00be00586bf157212ec0c8818b09d20f7c3e0818f1ade0c1c0008527005e162c2b8880906823592017c58515122ada005c18b031e06446b78307156613a40058cdf0d7e0f7c2d687c1156e0eec5d1898f0fba29e44e188b1157212ec19582d90b5a0c1c2938321145a1b040b589db0c1e27b44fd8441104a2174385400b957212ec55b8277156629e40c5818f032235bc18388c909d2270c4588d7d0a4e1b045168c730c1e276c4f3800b13561d740f583a50806228c2f6890b05562c2a005cab711622ae425d8aaf0a4e28b45598a790322062c4e1818f1ade0c1c13b86c118e6276c538877b19b635f44ab817f0c1e2aac6298627000216141458c3d00160f2c67188570d061da455a82bf156e163455c8ec11c6606ec6ac8ed51a562acc4648191031613a47388df5031e378422b87810afe0b0c55b83bb1572149c25d8d7d0af608cc1188327091e00bc6b282e5012e0f3c22580868587225437c8cb7155a33145588d1507de193439086230d1e0e5c33784071bd619243638c49087211b471d858317921d1c2388c971d96182c3c78e5515ba39a457f8a631dbe1ed446d860d0a8610f4637835713ca391a145cab5057e06ec0688327150d09de2d18ab884eb11cc3fa4255890e26ca123c5a3129509061de8bb2847317844bd421b8f8211cc4c1420994561a9a0fdc21b0abd073655a84d9161e0a2a0e2c5bb0585060e65d8c7882e7325c3c180df980e37f2061c0dd05c102e60078ab6809f2aac059804e801f19b40078719155d012e2d982548057149c5ec87590f823282007c00f0a8e2aba007c00f0fa22ac2007c04b04f6003c05c893f125e26ec181861f005602ac1af843504d228fc5588d51011a0b841b48af1155d00ae0258b0f038a19b42ee85d304ea09ec00780b9127e249c49880c30a4e0cd4366802b00962c3c33685dd0ba609d413d800f017224fc49380c31376149c19a826913ea07145cc402b81be0bb40bc8b15090635d43ac82e500561a5a06fc5730162096451b40c38606149c19a89c1097e1a142ae80b1163a1c74558832b011a21745578259146e16cc13483f90f82140402080df06da0d244458209090502e619a800f0096178c13d82750cda02e44e08685137202c41de8b1d0e3a2df440d808d0482091c51b80c307ca2b0205cc3030a4e0cd4007804b0bc609ec33689bb039a012c2f18b0f108a26ec1818527066a09ec13a85d30bba2ac43e88a571802206c3608aaf017209240fd807f0202060c0b98adb0be907362b980b1077a2c7438e8c011a52206c0468a3707ca17d20e1c2e10d0a35a2007c00f1561037e29382fe801f003400780dd155d003e42e804b0fa2037c60081c50cda0d3417486cd0c3e09d458785d30bba2abc2a3805715fa09641ca817502fe003c0e188870dea20e20e1c4a916363612007c66d155e))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac08e8bb8801f00a45568b790052217455686bf16861e3413f8ab700b6036455c83030a4e019c43986fb10ea1c44559800f137612c4356864f063228b41c783b7067a0d541b080bd15ea13a462386ef150604a2033caab04fe1afc06c802910ba2ab455b82bd00b611b41818527137612c41c5893f00ce26ec3c6899313160e6c4c58993091226ec42e846d15561afc06c878d156e0af451688a9142a125425182df142e16b42d585a91696158c0038265111e2b1438a84b5041624421cdcab310e221dc68340679b1a22a40938ab3015e18ac65482e90b5a2104033438b955621141a988a915650d864c5899310ea2acc55b8aad057a0d84007884310e621e442e8355126213a425484d10eaa12c4427817f145207f42938ab706062ab4244899313161724383838b0dc22bd46238341067622945ce870a86ab149c55b83030d7e287420e821b180226bc57a835512c10d8629383030d7e21745078a1d14a625ec10d8c01135e2bd44d983b706ab045c6c7406780b60af40918aab156e1afc42e82df16b62acc03386a509d206741cc8431096e12340a486e685bf048c55588a91b1a019c6bc8a0a80cf2adc24483f9096e019c16f4353894a126c4c242df80c2264213fc029155a1afc42e8b4304fe178c5bc427f80522ab45bc8029155a1afc55b827f10ea20345598a89157109fe55c8029155a2adc42e86bf16860b7c559887710e2149c55b83030b4612ec1dd8aab03862ab444086c1145a1e3435f89bb142a286450b835310ba262c413836104fd0d4e4bf88e30ba227b44ed43218112030a16fc7011571070e19e84730fed06861ff8409024d04f62d6849e80f728b454e40298d7e2adc03d802909122dfa014c8cd156e01ec1dd893f00b60af416f8ab90a6e06841de83b9076e2cb44c284a50e222aac52989bb1a5221144d98b4f1566070c2de8a3b115202cc6cf842301321fe404f813d061a0d54014835285bf24fc1dc83bd0776294c2d6811283432adc03d83bd0772068435f82bd00b607f40e1848916fd070e55c893f07760edc4228ab302fa090440381c311b226120e1c4a50e222aac059868a82272ae418180cf038501ee55b807b08e62334089807b09121afc4bf88e705bd0bf65dc8c568227233408982fd15650876498839a83cf079c10e42fd80f612242e286bf12fa25fc55b8485163e11fc19087fd0402239c47182fd111e0e6c0ce83990b522ae217ecab900b61f1c35f848912fe239c17e439b94f213a42548c3082271afc03d8489156e0c8423f8485156e1ff46d688cd039225fc2528711143d03fe07f811286eb130c5d24321957201ec55b82bd00b603140fe8a2d02fe0bf623986bf09120f7c498892f00b61ab44668c1d064a2aac6c688e30922148426d42df937625f45048a9d03ca13a2110c1e70dd904ae430870a818b06a4110407b9572217403d819d018a2adc3fe812b05be153c0a9821685bf2adc1fc830315710b6e247851e83ff2adc18185a307f104ae2968ab7018a1ff458381ff00f601040ce86bf10ba2ae4181854f12220fe42d686a30e2a097c0b587a704ca14140a98c01092224c449384e9073612a4176847906f609a45a58c091326262c4b6848f074a158c0358a2917210316062807b03ce01040ce8ab7145a26ec09583e70c8a18641fd821710ea35cc55980130fe62ae2110c1a3092104ae3d58558818b08840d3852d00f6010455b885d02561e844308501018a19d43f78a53125e0c92062c12b00f61e84020852d034e217455b82bd00b6256c55c8303096a32fc2d68ba315720c0c29680c482572adc55c830304420af402d81a7096a14fc2a2895b02fe14b403d8041033a2174248812b065626cc4c78a5305b613a45c086108257124455b8ab9060614fc2a2852d034e010416f85ad07f20bf43f683211572009429680410d7e2bd42d28c090a1213a45ad8357143a019c095432184b6076a17ec52d0082217417e885d0f4e140217ec8610e150b7e52987cb126228c4274425b85262f72110c22106560af402d81a7145a256c0bf852d00f6079c0208ab710ba096c3d08861197e0f145228a4114862ae45e089d509760fe45d188dd11c61d9c14f898484b721742488ab715720dd418185a30e020c84559816b0d46290c40042218ab62ae210ecc4d07cd01ee03d81a91086079442e83ab0656087412d8265156e1afc55c830302a60e641da8793137607dc274811b1372293c37682df03d21bec1fd88850e35054e19585ad18020884351407b90ba0eac19584ab05fa16b4351816b156e0fb424881a30d7e0af402d8ab90a6e009403d87f9000a1574376803d19a2041c1b389b10246054c272856c87370cac15e805b0735139632884e8895712440d1885d07561afc15e805b096a07f4646832b156e2ae4181802500f6085c062cab90a22142c5ec8da516ce031464e407b8656016c45c807b01061bb437d859487572adc1d587fd0a9e2ae21d5c21d13660eac529892f12620c921d5c217043a0af402d8491034612d464689b314a6096c2a2853f05b62adc1f8830315710b6e498805b03fa2adc55c854f004a16ac090829305b6270425486511556048c0a284b71af2031427242db80b607f40bf899b07562acc274868d04a6194425b82db028a2aaa10ecab7043a0bf42d18ab8843b2adc10e85a31571) (q (ReplayFast.packedGroup 6 0x41c095411b9de61d3c2a1831718de1d347778edd1d922b4c46181e3191603be364863081ab2acc26d8ab915662adc55689cf15562a5435f8b9b10ba1f4437e81a914f226ec5a581d70b1a391c7198d57198e25d41968683080e324c06a820718a6336c65d8c7f152617fc2bf8785089e394c7348ec108a221dc42c8efb119a130c5018a5d14b62fdc76a8cc719762ab41038ab70b1a38cc6fa8ab30cde34ac72383030fc625842398ba303ee046c68a8c3d18f237845f28de905b21f94461874308ea11c45318ec91dbe236c76e87b50ad61d3c07785430d020c5c6408c7489b7130c42241d7956629e455b89bb0fa22d2c556885d0d7e1bf40d487950f262e6c43b8859152a16347238d57198e25d41968683080e324c7198df5040e273c6298cdb197631fc549844f1ca639a406a85ff0afe1e145558d2b1df639c446684c315fe37841108ec1140611f453183030fc637a44c984890ca6296c5d1843103ee37f45fb811b191630f44618ad303ad130e4dd821704d61e4c274449990ba1f44556810d04fa0082249cbf71915078e6f58dfd0d8d024614b803d03c5021e0ca8c4880432adc1818aad0a6e0edc358885d0fa200840fb82d7101e24446c5854f06ee0b942d685a904d21a8c043816b0932124c04844ab956e2ab401e8a6489472ab429b834f156e0c0c07e8477076e248c6cc8bae84a31f44128449f8f1a085a236c42309d111ae0078ce68337350c0cd8d40832b064c0ca846e8033006400d8bba889f378406c4445911e16a42a84401811e30421e6cb7b03a50e3655b8e330b1a2f4a13ecab70776121c01e853703fe22b42164237807a0d3c18187da846b00f4243830301fa2c9c60442238b6216620c1caad198a1eec0c1422189d225f210ecaab057e009409142198e521c9c427421187120e342a683e2841f2b243408a9e83e721943e941e58dee38ea0deca2d0a8e23da0b7c17f03e9055669682208253193449e8c7e815b181c05682e081ff179423983c306661baa066c23704320b9a03dc6bf0252107442e87d10ade21540f281bd156e11cc1db8ab90606054c03d826d0bce2de40fb407b90ba10743e886bf10aa03fc02d812903ca033453c8ab70ade0edc03d87d1156e04a420e885d0ade1afc42a81bd03ca016c0668ab908e60edc1818153086a00942e78817002608445988371170a11ac3fb84b707fe1004555869f0d1a113c4c48a2d155a23dc10e878709fa2faa03dc8df108a25dc4b984e900f608d411181c3145a23ec35040cd8fa221742b786bf10aa2acc40b8ab91566004c55b83b708e606f43e885cf06062cc40a9842f086612dc0bd868d03e607f4556816f019a083c5bc8d171026223c13388c481ff2ae4094841d10ba1f4435f885503ca016c22283cd14f215bc0aa8423137628b42748a030b5a03fc32784fd0e120da46b782a704f9111602d841d02522acc55c815580260f343e8885d0ade1afc40b8855037a173c3c68aad0d1a055455b43bf82aa2ada0a9c153156d084625289ab115104a642e841d04221f4435f885503ca04a402d83be82a7153c0a983f8877f1f4442e86bf10aa15bc2118a0709d221144bd8ab9156612940128817135622a2108c46d04222acc3e1841d10ba15bc2228ab7077635cc1df80ff157111b622289ff0251111620e821115661f0c673421184221f421c5c431096e251467e421190ba107435f8129156e2ae43808704833f019c3378cf482531afc20e885d00b6108c0cf841d0d7e04a442e87050fa1067e3e88ce70e0a0794274884515722acc01282b7119a35cc1c54129888a04a455c82b7119a1074211805b004a085c0f28d73155622a41a984e882532ae451688cd0d7e10745598c0b155a33cc3e18ce7037a2adc54a885d0b4603fc5a28c1f0d5a33544c9865303fe17cc19587fd0aea04ac379810681ff009455b8303083a2acc3e18ce7037a1afc6058aad10ba016c5558129057e0e6409187fd01fe07f40cf89bb02fe29e410844458d7e107442e849f0d7e23ac60e8489119a261455b8a95083a016c2228ab30f86302c67381bd157207fc236826303ed127e38287d0891b1ff425b84b5071a2fc223ccab703fe29ac25b446d956e2ab41d181ff085e10cc0fb826d052618d455244458cda107421187190ca213a221ccd151a3d019e63f806688471f343c98ce685fb329417e4265956e168c13242df9a6a0b7a20ec00f0fa10d561aa83f887f712dc1fc43f5888a0fe21f6c04107310f9e36782d50df90f6e1958b6687af1e34681415588e60c0c1cd81ff166205541b741c7839e071c0fe43c592ce194a1d5c95707b5019e6968d3500ce10e21cdc3030b462e8a1c7c55b00d6049a1b0c3330d850d5655c8537156e168c18187e117461d9a0f4cab7090e023c2ad419f83d2067c373832b0ca50b7e5dc811d10d500a66968029156503666f480d882e734b45598de117921ce40b987bb10d637a2140ca2d0be109fe55c84bb0a4e0cf41614265956e0c0c0ff8bd91b4a2e8c0aa422198fe0f5a105cc7f0b4d079e0e78d96833f07a411041118fe21c1a086c1a90346067a085caad197e041e01e810281ff2adc07f8111021a041c08583f483b32ab429b826d05022aa408181d8833b1c2c0f68800825306740f340d98d5205ca014cd15111200a2007c8cd001d019e68a8c788053) (ReplayFast.packedGroup 6 0x124206fce4701bd04be24b83331709037e3b18e530d5e037c3b0411b98d21cdc633410d9a5a37d4723815518f237a432d8dfd0ec2394c3b140ef8f9a1e4c24840c1955601340a4821c80fb2aac25b804d034101e655681a3052e09f2033cc5301dd014606e8ab7090e0eec1ea817714d10126060804902c6019c42e87d1021a125c55b807d0d620a843128211137601441348ab90a6e01e2060cb79155901e65f8827880a301240b1806710ba1f440868497156e01f435882a10c4a084403d827300a215340608383016a02cc0b18273076e125c197803b169201e4302872b03bd012603e8aab058e019c38c86cf0cda0ed4556885d0fa21bf40d486250f2a1e4c05984a100b22adc4dd84c30092114c6798ba9091a0e241be8a6106de043c1f089b281831d9442383910969019e5bc87d1155a031455c88cd00cd0286391867b06f5019e55b841900ce35cc1db86b100122ab429b811b10ba26ec03d83030d5a028406085ad14ba296c256837708360cac2168309020624541ad85f6818326ec097873f145a2a743e888ca81430c0c5568537145a2cc41a881a506720cfc0b288f305c222c4175845480cf01f455580b3058e314c09789bb156e2ab429b811b187a081c6638a2d00f61f4418181310b5a297452d8ec100ce0edc2398961174603042de85bb01422aac5568b3106a22ccc19c86288143106c0b484d509ba057c27c845d13be155445880a108aa0bac04c40c188e60edc18180b301fe1ccc0d2841b02d213743b58d4480cf25d433281d30d061da44dd8cdb0af231fc3318de10ef23c9c39f8a2d153a2e5c719858d1bea1f4477d8e471ce21afc2618049108a293c20a80ff1a5a019c53a82cf0d22334c5a3857f01821e146f4844f15ba37f47298e6915fe298c2408ec915a6230c3638d150c6104c639f8a2d153a26ec465412f88322adc5568537023621744dd807d00f61afc2dc86070b4604bc6b9813114822ab451683030d5a25841bb832b046e0c0c01d8b3106ce253c1d780b101fd08de21684b702060c2465a85f6826310640978d73001201f435f82a1156e168c5cb8aad0a6e046c42e8a2d13761f4418186ad12c20ddc24c832b0ffa1f2c085871504be010401d81d10bee180425b881509ba23f42c48bda825f01f435f82a1156e16e454a8a2d172e26ec556807b155602cc07f82cf0262297452d8a45148214e41a98a21025e2ea4213861b116e1ff44ef89d5055205fc11f81fd13e601340df4131972e01ec5168ab700fa16e455580b301fe0b3c35f82a10b462ab429b885d0fa208dc24d8a1b12c21ff419587cb1af61c541c58589026108de18185a3152a1afc39f8a2d153a2ab429b885d13761f4411084c30fc6262c4c9865314b21ff42b1832b021609bc38a413191a60b0a08dc8cd157228b44dd807d00f61f4408d8130845b109468e41d791b203f208dcaad0a6e0d3c55b83b708ee22e425180fd023609a419c833f095e23cc25288b707c62f1c0b2835082632adc5568537145a26ec10b88cd04d6130c3c981a91ae601246008aab016603fc08d8487060622ea08dcaad090e08da07fc4af11e6129464c40e78cc216b41fc40d58c7608f203ec49f02362acc55587d110ea2dcc3ca807d08da211203ec0e701aa01f407f8ab682372acc06a807d01ce046c3368ab70bca110208dc4c31089039e06a8ab3139e2aac02c807d092e1f444dd8ab714f2217455680c50ade124415e87930f2a039c2748ab913722d2c55c8c5906c101f63e889bb15662adc53c8c23155a035435f80c5023601f443a8b7306d2108c3ca818f11aa24bc1108cdf13722ae424485ad0a6e0c0c3f1847903ee34341318a0480fb2ae45598a790fa21afc06a811b0cda2aac2508059045a04c415f807d06922ab406289bb156e308c42e8b4b046a075c18181a1145a0fe451f848906561ba40f6873105ce001426c88fa83af0afc2508ab7155a14dc18182bb0a9215040eb8aad140a096c27941d788560e641c3837903ad0aee2508ab70c5a219425b8a5f0645075e020875882372acc35f87d110ba03542b784911ac221dc3c9879509d226ec5018a5d0d7e1f44466835d082a261463182bb11c9043e49f890e81ab26ec51680d5119a2cea06acab301aa130c42240d595722acc55b858d1c8e38cc663897513760354012811b0bca23341968683080e19bc69586650ee237843bc841910861f4466d84391a6a1df42bf8785152a29e45a58ec119ea37d455682070346128c61e85790a6e11cc68a8c791996113c7298e6908a20c0c1fc81f704ce3b541318293085e25841958ba30746237c03d8efb1abe130c5018a5d14b6043c669835b0c4d043e0878a2d06d20a942fd410f9556314c3cc8c270c62075c0f188c308ea298c76f87b51daa16347238c530c6231243a184711d92236c76e874f0a860c5c637874d1dde13bc640810f0dba2ba21adc8af0ced075e704801906b610b208dcab314f22adc4dd87d116962ab429b8a950d7e03540d1885d0cde34ac66389750cca1dc4103858d1c6637d477d8e471ce2085c466826b1abe130c3c98d730442336c1968ec1082a314c4c984890ca632ec3418de1073620fc1958c7f080e3b543bc8d150ff234d463c871719ea1df46658c3d0afe113c6f487851ca637f456e8e6915fe298c76f87b502362ab439a872d1042))) (q (q (ReplayFast.packedGroup 6 0x2644374404589e2054427586d500e9010e02480311572233401587010fa22aac15b80251802294c1a980bb009e02940218049006206ec07f40438a4e0f7c3e0823f060603d4273818f077a2d6c041809905ca027c0ab804500862642054cab9005600c402487d1155602cc15b80250bce09ec2ee85d30a4e0844080853f0a1a02a418181530eaa1a944e285a502fe0c2c33c824b169616cc0ef8b5b00f902a602480311572149c01587010fa2217455580b3056e00946008a5307be1f044d789f5047e10d407a817501060214054821d081a07bc1264211955a01240188ab90a4e174c136807b00561c043e88aab016602e415b81bb137623345168211127e0c0c0ed4211919a26ec13d85e7157200944bd8353149e20b40c785fc83bf1d54181893f10ba1f4409e83f308fe2b1419582530e15054e4988beb0421040602480311572149c01587010fa2217455580b3056e00940dd81df060623340a982110eaa16940bf830b106e07e433c824b180a04f42d9810109ce11fc43d41df95721c0415b8c0114a60f7c3e0830301ea0d642738b5b065605ac385823f077a077c1958aab06ae123c02780a502fa020c172800509e213ac5ce814d04b5077e4fa837b119a077a12dc63d0dd908fe55c830316b60fe46b284b706ae013a0edc1f7045a09a41fc839908fe01046d681da827b24fc42d8911027a0fe2110cab916b6248a08bc093022e0b940ab899080572acc01586a510b62adc3e88ab900921afc4668211180208fc0158ab30d4a01244668211044108fe293897d0f82262c4c983031abe28b426f898f02d60cac3858827046f26ec1eb422184fe2112108c6bf0fa224c449784e910a6003c0d541df95560d4c05441ab8f1629ea0a9c7d10f1a054a06ac78d01aa18aa0a9c62b08d60352015c049006206ec55c802b06da2adc5568297115a12dc5598a7901fa054c0d5848706061004247406783a6347c69a8ab70b1a38cc723857918f2332c06c8de91ca637f47348aff04262b4c4618c8b00ce1b1a0a4caab07a202bc37840df88fe07fa015c1df1566084476a8cc712ea30f40e98683080e34ac559866f0cca1dc4556820703be217401880490d7e336c2bc8c7f1a6a33d423087d115722adc53c89bb1696308c01588cd1ce214a42c68e33004a3b040dd8e471556314c6f082cd06061a446fa8d1516b62e94270857f145a183c5e48c7918e61e143138ccb12ae2b743188de903c6312446180df0e8611d4569874714c63b243a4860b1dbe236c30687b50db2150c7938317001631bc3a58ee914e20524288848f0c5a08cc3e941499aca1f042e281490acd08466b9846483e302bc1e8402b95720124018826d045e16145598a7910ba2ab435f8529156e1f440dd850f0a3a26ec65488450ad2308c498892f064a1c3c555862d096e0c0c04b835909ce0e641fc832b02d601043e086e900561b5c0ab814283bf2ab455c8049156629e455b87d1067a26ec5a586c2831b149c47c4163956e35dc17d8a3507fe10245704143955a009455580c1057e3634054812d96d20b92054caab0152050c0964071876e004c48f4031957201c43e88049006212420a9cab7090e00f43e88ab90606207c3f9898f0676023c089413195762af412e4129891e03f208fc43f19c60f3432a812905bd01c635f83b5157201c419586750fa212443ca80490d7e1f4455b8aad031e12a408f8ab712c203bc07b411f81de04c407b8653044103fe55b8ab90606149c1db833d08e60a7c6b2841b097a12fc49d850704e903d62d689611afe26ca00fc973156e0c0c009847312c2007c1b78c01131225dc25740718fa212443ca8163155a047c3e88ab7060621742b782bd0922012418e86bf031e063402486bf0fa22adc556818f119a047c55980b30fa22adc038830310ba124407a848902a601243e8831d03ee0c0c5568529156621742b7841d057a03bc51689bb09d203dc40d80ff034a10b425b81d11a8a137207ac163023e2acc35f885d0dca1ba402080f4831b2aac0ef848902a607dc0c68d7283bf1b940208167183d06a63648642831f24fc1de83b916fe30042448112831b0c0c2948167053e25bc0e884b714a630042f784dd136a044c0378bda81eb012455685290fa22adc42e856f057a124418e86bf0e0602cc6c680f5085a109c2de80ef09d2243208fc163023e19d43e884910f2a06a208fc1630fa22ab40248ab90a521afc42e856f09221e540d4818d031e047c4988cad1006294c4e08bbd06b106a63e8853501de13a20d0c11b1949058e0b186bf0fa2170a0b1cab702c62ae20cecc49033605de5e6895682c70c0c2d183bb00922ab429680710d7e21740988a2d0fa215bc005849100f60c941758931023e19d43f180b5086a058c55985b90c0e03fc247837b005607c44c44163886a1f4435f811f126212ec29689210b3e202c5ef89fb1a25057e3e08d8c829312ec556852d034e2f7c0a48c730c1e000c101803b05ce200433d812a82930c0c2d184bb0a5a0eec5ae8329012e05ac195819c80e301c435f83b480e301242a3885d155a069c0a487d10ade0af41a287d1156e21742b782bd09221afc077813113761e5446584e90b5a21145278ab9156616f430f862504e612dc4be848915960c0c08980710fc505260248aad157216140d380be8263235446b8a0712aa) (ReplayFast.packedGroup 6 0x149c516804313560d8c00488cd056e009404487010606131c01f898d0cfe24fc4978853107a21cc022829100e201240188ab90fa200ac05c80431356003c010800901322ab404487010606149c26388cd007e263449f892f0cfe20f44298873008a21d41b1885b145a0adc176817d02c213a4409816b0c9620ac28088af106101c624789bb142a147c6b284b1112214fc2a285a9062501160dd8527145a233411288a5091e13ec4dd8a150a3e197445b84b1143221a40de403f8fa22ae4015803100921c0400780b900860c0c0108099155a216c2938a2d119a0094038801302ce0a7c40a865d008a00fc2d6889d188e24c4497845f0eaa03342d240998062009402487e7044e2adc3f3822502510086018827b009216140078ab900560adc3e88ab70112008442d8527090e0c0c263809f11b2233c022893f09d222e417687550d4a1694170850102fe0264177409f809200c400787d1008600842f3898d0cfe24bc4298875009200c40dd87d100560adc13d885b0bce263449f8ab7090e2ae445c83030a4e143c28e861313b219746d282e50072055c1ed409984ae204a022cab715720c0c2438a53180203d404985f48043003c018802b00922adc0448ab904f602a4556400f956e00ac55c8031009202e4021807b119a003c0d589ab095e002442e87d10e020c0c51688ed1162008455c8031009200ac05c8043135601ec46684af001e06ac2938a2d11da22bc18187d110ba004c14f8473102a26ec050878d01ee1d4418840218a26263433f83dd1316264c0a98853107a12c43aa8873158e21a416882cf132201043db400f809200c455c800f119a00ac05c8043135601ec0048c3d087e19944a4885d1bea1f440128ec11c8e2ab4663820703a6345455b8de1031e1a0c68f88a70b1a1c04022803115722ab45f18303009214a401580250376004c36188f908e626ec2d4853f0a8a0084149815a808b1da47938e710a2626343bc8e330f82262c4c9809f00be2ab455c80cf17c60c0c0dd8529145a23344d584af11da069445b88af09f622945fc82b105c2180c051832b16ce011417283090132337204fccdb18a20c7c63d81af0a96067c39a85ff089e37a42bf8e531bfa1e147348add15fe3b541098ad31376230c2588492813317dc081400f8062012455c802b0172010c15b8099119a012401885e700122adc181827b0b0a26ac3e881bb0a26263433f87c11316264c497815310a620f41fe8755138a169409e8873001e12c4427817f086210d425782d1059e046443483810a1a0dba04ccc3d087e1994021809918a2115c42b86830ed200c40248ab9005602e455b858d1c6637842f38e7104da3b040dd8e47155a331c11781f7040e116418f86631a2a169c3bc819f0d2215fc3c28add119a2adc5568d150fa22ae40c78cc7001216341818e331bc2179c2938e710b0a3c9c4a4885d187a37d476085130f82262c4c9891107f2336c5b385ad0a96135c12f844f1bd207644ab8e531bfa0b2c7348c8b15fe230c5698ed504250266018804915722adc02183030bce149c2e985dd013e233455c8031009200ac55b82b70fa206ec289898d0cfe1f04497815307fa1d544e285a5027a05fc41b853f0131027e0188049157200ac05c8ab700861f44556818f119a00c4136804903762adc0fb8aad0606174c2ee85e710ba26ac28987c107f224442d685a90d4605ac0ec81e10dfe1cac10284af092a0ea2021c043156d017e2a281c4809f14942d5848b0535010e55c8031009200ac555804300be138c466870101120adc01281370fa206ec027893f126224bc073815310a620f41768755001e149c09484870606034424782211b3a2e4c2d58a19013d039e0248ab9006200ac021802500be022455687e7044a04a2054cbf90251017e0188049157200ac2e9827b0bce1c040218089056e2aac0598025027604dc3e881bb00be013c49f815305da1d5435289c50b4a05fc33c85b304d2349c0b181350272223c08c405f8062012455c802b04f6010c0448aad17f204a2027cab914a60f7c6008527060603d42738b5b022d010e55b8ab900922aac03d80a9119a010c49f8931125e013c0d5883d0952039c293805f060614442248a19013e14cc0c285ab1ac9039e0278ab900620124015804302a61d542d2817f0d4a1f44497893110a624fc0548aab056e00940dd81c519fe063402985270a3e0cec45281010cf2184c03e8d8a813f28b411b8ab9060601244988031005602e40a987550a4e151429f85a502fe1f4438081ab095212c4352893f01660adc0dd8099045a04f42d987c108fe30744478007800e174204cc0b3024201745ad824f04d2090a030c7d1045a09a41cc404f808624fc0248031157202a4466807b00561f4442e8aab016602e45568529145a013c29f854506062f8c0308ab9155a2f8c18185450a7e06ec05c8529145a24fc4668aab0166009419d8341114a2fe4158848f0242180c051822d065616cc5b3888f008a11fc24a87f9014a039c0a6810680c326ec0308293024208b42d9826907da118a030c30300922ab4294803101721f440dd81da80bf0124018893f0385013e0248ab90a52010c49f80a9005600c442e8aab01660adc3e880250376071428f830317c60d0419d88a517f20ac4247860301460cac5b3804509aa0b9402f80c100c2)) (q (ReplayFast.packedGroup 6 0x26ec36940af8f0a02ba03cc0c7062d006e0248ab5003601e455c40d18f8a2bb448e813a80a3152409e401b80922ad400d822917122de200dcab913762adc1dd8049156a168c3ba80d1020a07a402884870606024c00d89510bd223645168b3a81a32acc3e489bb0f8a2adc1dd80d1145a04141958b7913562334152888100160b8c48e82c501fe02a43288a15115e08f441187a90e15050e43e89ad041104f6160834a8277194411e4117822e074a09ccefb0e9d03fe3e28b15058a03fa09ac6cb0fb104b663c820d109103fe48e8cf88163120c2db80b081a303fc0248ab51556034c2f1889504660afc2538ab909762adc2d180d1090e123c6be83c704c903fe0248aab099a2ab45bc40af95ba03fa024c0af155a2adc55c8235009102be0048927156e2ae43e88c010606121c5bc80af0a4e1afc1a189f50126263a08cc52709cd036e0bd86e301b6111a08bc93d0aad041655b84870ab501f6092893d00f903fe44c80fe82073b543d941019bc21a4207fc7af15fe03545f683171de61d3c06340fb9cca11c207ac7491de103be2be8ee081cf298c3d840df9ca639aa06ec6650ed1035679387b8819b3c9c3af40c79e4e171a061c0e503e503065528aae807f134c01f40bb946e08b201bc037155902460d18090817314f455b40b787362ada014c029156102c605b8ab2815f12ec1e740a9831220aa027c5d3009d02860778ab4813f02641cb409d86620bda006c00d01b902660e9864c80fb070464740718a6e0dca033cdf51bc20b643dd841080c301340fe4049801201ec1af4043955a14dc17f812c80630dd455c401f99b631143218d411a86066c624883308dd003e6fa8c53033a0b62004cab7157201240078b35001200c400f80890d0a009618184c6803f007c55986a50012003c02484bb1382266c4dc84e905d21a14047825480131afc0128009127e0edc5614009803e00940078049097601ec0188067017200243e886bf166a216c4e08043126224bc0a9883d1636087c12887510d5a0c0c4d580610606004c4b78977145a0112030c06111b225b45168af517b223bc2264061896225fc257898b132621a44278367059e0b4402087b680870c0c4d586bf166a15b450e8469174620fc4c78a2d17b23694172832b11de0c24021404595ea2f64623844c808717dc1bd4025801e01240188067097e00945558043127e090405d88cd06a5010e0248031001e007c0338aab00c21afc3e88025008a27040e1804302a62c6c0bf8071090a11fc3e088cd155602cc02f89c1097612c415b84bd037625fc6c689a9152e02ec452868505220c2c5aa860301f629542d9832b158a297456683150b9501c600789c1006201240a98b1b02fe087c1818aab00be0adc25e8b35004a216c3e881bb027a01c415b8267114a23140298d8080e32d54409807d04ae1402021c049008a00c400780671556070c18180b300c21afc3e884bb056e12f459a8025138215b440d83df00e223640218d4502f61374064824280e32aac05982b706a6261405d88a50141019e5598061803e01ec007804909761afc06a404580921454007404386061f044b68da50ada0fea00fc043155a003c02480310376007c14b8045011201844fe80c7013a05b424781710996132408289e280c3022455684bf025101160188aad003e0a5c3e880430092003c4e081bb1566266c53c85ad1572308c59a84aa803f1f440248aad0d7e007c0c78ab8803f2ae403888cd00622ab402180451566019c5f180490d7e1f4400789c1096201ec05c89ab00120c0c012852d10ba06ec257801f0f82262c4c98099019e06940d78685109e21a4058831514522f644c8850900820acc030401f9356217c289898702ce004c00f814f00820a1c3424071809214540074067957201245568031008a2acc0388aab00f621743e880430d7e003c012809f01323b040248aab001e12fc5568031004a00ac120809f038639c425e8045156622946968cc7187a074c3428d151a3e34d438e832b12ea19943418769103a37843bc80711bea21740218e331e4e1afc103858d1daa391c37481ed018218846528cf50d2215fc3c28add19b6019a04cc1bb097a2acc01588a5056212fc12081c317c61a14051871d0166017c15b89c11316264c05088cd06560c0c2968ab3016602642d68b4b04d20fac38a8a750a06109441782ad109d02862528969105a17f4527409f8092145400740718cda1c62022c043001e27044dc892f06d21f4400789c114f2308c55580310092010c55c84bf083e2ab4012802b05c206ec4cd85ad00e2011415882bf038605245f1809f0fa2003c4e08a7918462aac018804900862ae425f841f155a009401582e10376266c2d6807114ce0cac15f80af1abe2cd452e89b910ba12c435f84a516da25a44168ae103da1b9437480410286172c398842d000a28a421482e7116e158204fc8cd0fa2003c4e08a79184600c40248043157212fc20f8aad004a00ac17081bb133616b403880a306062cd403d86bf12fe12bc3e0883f07f206941728433085e223c49d409992fe12bc3e0883f07f206941728433085e048444783ad03f501c6133806f03ee28fa022c0490a2a003a021c00f009212ec55c403f85ee030a015c0530365008609080de801f1afc55b8ab90fa200ac007802101322ab402480310376) (ReplayFast.packedGroup 6 0x336c32a870d02da2aba080c461020105c664981b9020105b62d3893d013d059e0ab82d90336199a0b1ca8f13462fac4bd416195720c0c2d18537006200b41e3415b8d7a29ea030c061155d055e6fa864307de00ca0a9cab500ae34620a7c33f029d05460d08be480fb01f4557402b81d200aa09acab31a5619bc1d3412d97ca00965578cdb026900160128005025905361078ee8828f2f345dc41218242051a0a4caad155e081c66d8aab129231446638d59187a34543bf41478b6632aa08cc6890231015602a8aaa828b0eec119832715d60c3c3ff413d858e2cfc40b40f981f22ad209dce470b1a226209bcc3d155631444a4865e81b7336c5578aab1292036a09ac207097104a6723838c807f314c555809b007d049e35988f10df103460688aaa824b081c556402f876e00ba08cc67b0e461aaa087c10f1569045655987c914f22d3446f410f95ca0afc44141099c8e163446040fd8d6a1acc38c40f980122aba077c59d044503863a285cc81b730f4628807f1091034e24a8c38804b331461e81830049034639289a480c3080c03040c998e60b9a02bc1a30666015c079890081133b9c77484ef190213d40a280888127178c0494075861a01d2057c06b00da049a043c0870c4102ae1ea80a795560afc07281f0812712ec31b405581d20152038c39f00e1012635e804881232b245b2408f81da1102044c147158901c601d807080ff30f443140699bea324c5e4844f192e2ee40cd895680a7078c71d404f95560ae40768da680931ae429a403f8d021dfa01ecef3007d00e61db85e7038500de76580ee8067378420940258c4e197a011cad51b0e110c63687428037249c55f400d9572006c0068235156d006e4dd8049156a003414b81a3156e006c0498435090e0c0c12a88b91822043c44f89408037012455a8025003600dc07f8ab7011238cc0068537119a37d473882970346081c6ac8de1007a00cc048848706062eec68a83670f0218242bf803901a62aac62889ab079612bc66d80d70ca2155c59088a705da324c0948bc91df62de464b88ad19023b0476a8022807338cc00d80331bea012455a800d01222eec3c0857f156e00dc07f8d1501fa378401280891ce20a5c0d18d5902923bec5bc88ad19b60cb46408ec1081e229c6498bc9192e3b540114037806e2adc23b8150806f003429b8a2d1376012455a8025056e0a5c0d1895f044e164455b81d716760d3c01b8301160100965598025007100fe0738ae68073003401e801b14f226ec3e48049156a2adc2438a55169e16b451789b515720fa429b809100e201a438b85d701c1009600d8ab30f92012455a800d052e068c4dd8a7914aa2d3c55c85ad0a6e12ac00d89bb14f2295c4978931145a2364006804916760384162851d0f5622840688aaa8047391c2c680ae801b233455b800d13822ab400d8049156a28b459d85150a2e008c5598947044e1cec55c40238a2e27043e48a7914aa2ae439d8487011e26ca006cab9027a2ab40118025126224bc162893f156e012455a800d013a121c0828b790a8e0cd4293803f00722acc15b88e901120c840be8b831ab62e1c365823c807f0e7c5eb4039956e26ec3e48a7916960882012c049156a2adc00d89bb14ae29e4559808900460adc2de813d155a003404e8487007e22940be817900fe120c5bc833517b1008e55b801b137604f45568049156a28b44668b79004624fc498892f058a28544828025090e041445c804f135600e44d589bb145a0b144668a1514321f244cd80d1028626cc3d487a50be60a0a01ccab3011200e455982b702760894452848f102222dc06d403980a600e411288a5091e04244084039928e14744ec80f90071014e55a8ab701120adc24388b9004a05244ec82ef0072229408a81cc809f2adc24388b9004a006c4dd8049156a2aac06982bf026e08842d6899b15660224059814913b2013c559817b027608ac1348d450486032435b404f973e0bbc08a814c8047013c556801b16f223345168ab7137604f40248ab514ae16f453c8ab3056e022402989ab125604d4476805b0eee008c0558093086a22e46c88241114a28ca011ca2d119a006c4dd8a57026a1d744958a791566012455a889f16f204142938149014e012455a801b1376295c53c8ab3056e16f4011817b023208ac3ef82490a1e2ec208ccc0116b5029e3048bd880a7012455a801b1376295c53c8ab3056e227c4668ab71556046458b80a7012610d422580530a9e09040be8225061504660248ab5009e006c44f89bb14ae29e455982b7026e320407f8e47156e16347198cc512ea345406b8d5918a604940dc881d192604042bf8785155602cc5568b791bea39c40a98a570b7a3514298811916a5054e76a8bbb1bc23b045e48add192e1ebc44c8aff17da3bcc0668317018e18347778edd1d922b547278e3b191637f46f4802919b632ea0a6c8a50f3904ee10a8bdb0d6d04d64d58135137622c44e9813b17550526247851d0291038631587c5145a061c3c887fa809f26ec23d8049156a038409e8aad156e04141db815300262de42f3818d009e0534496853f0a8a11120a9c47b02a22adc556801b15662de44cd833d0a4e16b44fa4151956e0edc45c414d956a0a541444149956a08945c7413d955a012455a81bb16f104ee3eb84ce820b0c0c55c40ff924e)))) (q (q (ReplayFast.packedGroup 6 0x10dc68a81190efe161c029810900a102e61e286de80ef2ab429b830308e60ccc05c896f00ee2ce2028ced500f1013e5bc8ab5156e2ae402785e500a22aac3598aaf0bb60482028caab01aa2aba027cb79155e2ad4555804f15722adc35980510b6a0482028caab155e2adc55a804f15721acc0288121955a068c29b83a306060eec356847903fe05a44078433085e326c14984ed1589013e5558aaf009e2ae406ac9ab119a28b455b83bb0026050c3598b790a261f2410b8b990ab607fc5618b97155a264c5fd832b0ffa29145a485f31831013e06a801315562abc35989ab01a2013a06acaad16f1013e55a81a3156e11cc4d588cd145a0eec00981430d6626ec5bc87c914f2191c5a48ab90606156c0ff804f065610dc0fb8a5d023221b42f9870b02d6326c48980c880ef21b40fb403f827e050200dcd93063216fc21040178efe00fc0a84013802e004c07f8ab500ee179400d4077955a2ae429b801301fe2adc2d18ab3155e2ad40d1858f124e006c65c846700ee1b0a009c0d50025039e07383bb0bca04bc3f58a84802f233400b40d5919a005e51689bb1675004e6f08aaf156e356461e843f155a331c10381d3103a324c0098e711c66005c57f813b01b2055466d8578802f2adc00b8aaf1566048407e801313762ab455a80d5127e295c2de812d07722acc059802d031e0902096cac31555035661e8cc703a635645578aad040e336c2bc815502422ad455982b705ba10fc1648de1103a324c3488ab70b1a391c00b8013137638cc6758e710c6619c469688cd172e2d240b384a100b23b5406a8ab915aa393c6328277029216f452b80750c72190c6298b9914d632bc68a812c82cf16347238e3319d639c431982071bc230f45558c511292190c13b81e51c9e2b540bc4149894226dc1c4832e802f2ad4557812102922acc5558719002e320c5724149956a2adc5598aaf155a048400982b705ba0eec5cc8479157104860098e711ab230f421f8cc703a620746498aaf155a081c6f08df5179205246ac8c3d087e331c0e9881d192637846fa8bc9002639c4557812115fe059c66d857882cf2ab41038d591a2a0432090cde1002604820a4ccdb0af2052457f8d15021905267388ed51c66356461e843f198e074c40e8c931bea2f2455b858d1c8e0b243488aaf155a081c66d857902aa22f40c286331a5a2acc06a8ad51c9e34540e88c65004a0f945f24121956616e455b8ab50452356461e843f198e074c40e8c931bea2f2473882c90d222abc55682070b1a391c6968cdb0af2055445e81850c6605242988ed50242233451689bb14262d2435986ad158629345238a45009e2ae2090cc531c66067c72781211a2a042a0a4cab7155e26ec4668a2d14262d2455a8aab0d661ab45618a4d148e29140278ab882433b040c6410b9a5a2acc61e8166809f0eec55681a303fe156c0fb87fd065621b412f810b196a17da009caad15662ad455782b7156e013c24b89bb002628b40e086470b7a0b745a48bf107c622dc1c8839302de2752027cc3d198e074c6968ab3155e2ab468a88891ab210fc40e8c93040e378455b8df51792336c01285790d0e043445e804f021207445f2819b179a255c6328e32809f356461e843f198e074c40e8c931bc237d45e48ab70b1a391c16486911a5a2acc5578aad1a2a222455a81c3004a1a1c45e8185040e336c2bc810d08fa07340278ab5156e2abc55681c3156634546ac8de1040e30f421f8cc703a620746498df51792336c2bc810d0b1a391c16486911a5a22240128687117a061423e81cd038a17542ef8e3302422acc5578aad1a2a35646f08207187a10fc66381d3103a324c6fa8bc91376070c66d8579021a2adc2c68e4705921a446968889004a1a1c45e818508fa071422d86471692233451683b7002611cc76a8ab906062cc41b78149157206543108ec100f105266248be503362f340d98cb282431d0c07d8e4f03ca05246328be509fe0482027cc53009e38cc0cf8e4f01f61d0c0ab81a105b107460298e3282432af41db812115ad073676a80d4838b356461e843f198e074c40e8c931bc237d45e48ab70b1a391c16486911a5a2acc5578aad1a2a222455a81c3004a1a1c45e8185040e336c2bc810d076e004c23987f7155631440a48949003e393c0848e3308fa1d0c07d8ed501a9070e55a8ab7156617945578aad0346163c07980f1012a2ae20e0c3b71376004c32382dd16920cba0d9c8af053a10c435d41799daa03520a4cdf5187a336c08b8d59198e15e40aa88bd1a5a2acc5558c51029225240ab8178835f11cc0d7409584522bac04a41af8f82101209cc1d11935035665187b301aa0c5c0638aa1027106a6632811f1179039e26083d305f101e65f680e700f1008e2c38022833f30f402981a918c9014e6fa805280f303540cf8078831f2294437418d8b1a2b544558e471c6604a4227874301ea04ec66b8bed01bf1ecc09c80de82f737840bd40df831e063418b402383ca393c06f8aff17da067c0c6843d031e3bbc01188aa822f10fc08b8aae819b3bd406641399dea04e20d5cef50c19067e7798138833b3b2c76e418f9df631c206acefb01a9063677d875a830f32243c241858e3e1e1204cc0990cc5060e63f866282f71bdc3b041798dee38f2024c9790091023e2f2808e82eb2124557416d80fa) (q (ReplayFast.packedGroup 6 0x120a03ec0590d7e0b5444d83a30b2a12940d7807c8147305c3f9409f8bf20efa04ac07b06bd024615e82bf109501f6559837b06e22b3c0a580b080f334b45568cc7040e190a03bc07d1a5a2acc08f812502a901d66968ab3187a065408d81a880a330f421f8117103a324c6968ab3089e325c364811e808700440048aae802328b400840138156102c4d3821b03fd00460088043002629fc4de88b313be249446a89eb054e062c0c88b3b141218fc3cd85930805010e4dd801300221a4c0218aad0f8a2c5459d404f956a08cc07282848087004407f8ab71572168c181804f156a004c34985370062010c4e089bf0b7e2c5466182e9078e0144047804880a32adc55c8303002203fc2d18043138214dc01880130d2616fc17483c7137e2c5466489a319862ae429b85a3060606bc05b805107f101260e487c106a9010e55b8ab90606004407f8537155e2ad402780130d2601d40168161008622d45578059156a05840478ab903460e8c15f8a7f112e1af42d1830303921f0405b8aaf112e275435e817f03920e540fe87c10a920fd2021cab503462ae407f8a7f11b2235c58a804917e22bb43b7823301ca028c0218b6b051e06fc09c407586be23341ec8cc11411015629b81650651012657588d911ae2c5444b82ed116e0f1c57d403b861e0c3406182e0802300445bc403385720152002ccdb187a33142bc8005155d00460608c53009e004c3378d59156a30f45568cc703a600444dd87c914f2293c01984a11a2a00ec5dc809f11122b243408d2b057201d416e82e48077013c55a8aad00661284008801314f226ec3e48ab715722d2c1818c231d8203046ac8aaf00b2068c040803b198e30f45568aaf034626ec53c8c231daa16347238e33087e074c34181b9114e324c2ff8ceb1696293c227813b08a201e457f8e71009201da01dcaad0a6e2d04640867b104a00ec10182d710da04aa019c013187a331c0e98aad0cde35645578cdb040e15e468a820b17722adc2c68e47002600447198c3d087e331c0e9868301ba2ab44dd8aaf040e336c2bc81831ab2324c0808ceb1d82113c09d8451119a29e43e48ab91696293c0278ed500662b243408c8100f22bfc7388473063625cc489856480672ad46ac8ab70026013c0608c53155a331c00889bb14f21f2455c8b4b1daa16347238e33187a10fc0e9868301ba2abc1038cdb0af2060c649810119d63b04227813b08a20afc6fa83030efe014c727810900f205e47738ee915aa03ec63984f91ce21d0c4ab80ed0836369c09a40239bea06146f088bc803337d4635817a80232adc55a8aad0182013c008802d15720c0c29b85a3006202ac5574011802638cc55b8aad187a10fc66381d30d0603740608c530b1a391c027866f1ab237d44668b97042e2abc66d8b4917f6081c09085791ce2060c649810119d62ae418185a31d822b7400c81970332189c347844f02762bfc008858116b63b5468a895717da378404a4011955a2abc1038cdb198e3564347858d1c8e38cc21f81d30d0603742bc8183192604046758ec115ba2ad415f89dd1a2a3b543bf80531c9e0634008803280332adc0278aad042e2fec4dd8aaf024239c42c68e47002638cc61e843f198e074c34180dd040e336c2bc81831ab2324c0808ceb1d822b7455c85a3060623345cb8b49145a37d453c83bb0182314c33780230b0215dc5ef8b5b1a2a082c5dc844f02762bfc048801908de12dc51c82aa81233b545f68de10129008e55b804f155a085c5fd8aaf024239c42c68e47002638cc61e843f198e074c34180dd040e336c2bc81831ab2324c0808ceb1d822b7455c8df50182314c33780d91a2a2ee42278ed51bc204ec57f8bed020630f40e9843f0d0615e40c18c931c66163472388bd012230f40ca86c90efe008a048cc651c9e2b540c688ab1892037c048877e812b163472388bd1c6631947278ad51d82331c0e9843f0d0615e40c18c93155a06344558c4901be1dfc0a68eee802334ac28d8011012903060608b7881ab0eec359811910be10dc3e081fe81832ab455c8537156e0c0c00981430d66013c55a8a2d119a26ac35680c10d662adc3568aaf156e0eec55c81ff009e2ab455a81a302420afc29b830301aa28146868478818326ec3e48a79042e2abc4cd8c2316962fec15f89b3174620fc1fc832b0ff210cc217843703ee046443682990526032402c80c10a9212d2064ca5d14f21f2455685f30e1604ac0b5810709ba1c9465a80c882432ad415f85e501da1e6418389dd0462253a06cc2071a2a082a04cc9a70d660f2449f83c709a6086c4034051834a1d9a027c04f156e2ae400980ff07762aac4d386b3116a1ab40ff84370d2a249a027c0131556050c3598ab7009e26ec3e48a7906ca2ae44cd8a4f169e2d2c52e892f00a2219c31582c50c7619f410c80b880a3013c00989bb156e1f2453c8ab916962d3c5278ec11ab22ad45578cdb00a219c4719858d1c8e2aac4a48c51187a10fc03e8683198e026464980dd08c22ab4103868f0bfe33ac0d186b31bc2036409d845100ee39c457f817915aa393c63282771a2a1dfa028c013009e38cc55b858d1c8e3564555894918a230f421f807d0d06331c04c8c9301ba118455c8aad19b62abc103868f0bfe33ac4dd87c914f22d2c1818b4f1d821acc22789ab0d5a04ec06883f908a2) (ReplayFast.packedGroup 6 0xcc021401f80220cd43568ac317b224fc1be837f15dd000661e843f1a2a035c66d8117114e2ac455780091ab2324c6fa8de1179238cc7238ab70b1a05c4675800301f22ae476a820717c60c0c00881b11a5a2acc29688cd000202cc01c802b00be39c40218049006e005419d8b930a7e007c008833b000603e401c88cd145a26ec55782b7060606c429686b313561ab45618c1f127e262c27d8bd91b4a22dc42881bd01522e9c38986ff120e1f5c34684b3096212dc146891106f5007e1dc82f118a6007c40280470ce5007e32a807702ea043457f847d1d82007c0268063177e1f041d885950da2363200fcbed1bea2adc2c68e331c8e32bc5f280531c9e2b540258026800323345168003137630f421f8d1501ae336c08b88a715622abc0048d59192637d46f08bc91c66391c55b858d02e233ac07c8ab91daa34b44448ab3056e081c18180111556314406d807f12921acc4d586ad003e2adc00886b30d5a033c4d588cd145a26ec55880f9155e0adc0048303036214b419e83b716622f640188015000212f430a8b93116e06f40548ba70fae1a3420d802f074a16b407b82610ea5007e343810d019e39c4561867f15fe24fc497847d003e0c640db82c50fae0bb4268817f009e12f419d8b3d09f62f640e388b7174d013e559889305c201cc03683f6809722ac09480870079011e219804a806f2294023401f9bea2ac455780091ab2081c66d8d2d1c662adc68a8cc700f2007c029812901c200dc01340318362224c027817d0061013e0a78d18809300044978a6f008f2fe408740278f66009a021cab5097e12f4572889280830cec01ac8a517c100c607980f1114a06b2013c19d019a10f4010c0c703563b0407a400380222ac45578009156a008455c8093145a000c115822915662adc0134003955e2ac40048ab5002206ec2f18ab9145a00840938031156e2ac4008888110ce12ec1dd85a30f921fa42de85271376000a018c03500622ada013c5a31562004444087c50a4e12ec4338a79001626ec661800397be35f43078c73004e168c1dd80030c7a025c25b832b149207fa01ac01115622abc0048ab51572024c0108aab006a08a4559801100160d9400d4035955e00445588009156a2ae40498aab13561acc2f184bb0a4e28b40108867156e0eec38087e917be2acc2de811506ca034406a82e7115e183c05484a880632abc5588009156a0afc00881bb0bc6013c44a80e9098a1dcc1dd8ab3190616e4059805f01de339442685a101c600c429180d30a5500c61dd8011155e2ac40048ab50376178c5598c830b7202cc02f80ef05b6223c29f80d2804300445578ab100122ad42f18aad006216bc2da8b2f157212ec55b8035057e27740108055091d00860088ab5155a00ac1d183030b4612ec29681bb0bc622340108201008e0a4c19383b3101e0bcc15a82e4806b2ad400888cd012616e401a4021802214fc010888e806b2aac4d58ab3022a244c01a403195622abc0048031156a00440498ab880632ac4557801100122ad455c803106820cec1938347156d00c60088ab1155e002455a85e303762ab42968ab9097628b44668031156e0eec2d18303068e0e8c4dd8a79001608cc1188bdf1afa183c6398035057e00ac1238b0505e622dc4ea817f0ede018402e8cc30a32057c0ff403587762aac35989ab0d5a03440ff82e7086e0462018cab1155e002455a8ab3157200443808ab6804f208c173867b0e15008e227814700d1006e18c8aec8023004455840139c8e16340118671030d0046008804300361f0c3498aaf119a004c3c687c505a610740ad85bf0501004e00880430036233455786930f862ae407f86bf155a14dc0628027156e0c0c2d1803100821e4c3ca8325000200d45478aaf0f8603fc35f883502ba026402b8333028a004c07340359556024402c80351556000407583c108e61a6424e82e1071d00d60e48a990f8212940518035078e0b8405786528083010c07f8ab9156e168c1818aad004e004400d88cd0d7e21740ee8d111556023c0b08049145a33c2013c01100862abc03d835e8037010c0088027155a1e3400d87cd0f9e2c545578041151e01ec0ad404180822afc021401b8022009c556878d10ba0f9c00d8ab301821c64557401b8086009c556801b0083010c07f8011004e2ab43c680b7066601043e687cf162a28345a482c3145a33c2020c0b7008603fc008885d0d7e009c556878d07ce2ff40978ab6804f2acc55c804301fe004435f80b10f261e545fd8aaf0c0e009c07f8ab315722abc3038795012a0ccc55b83030b460f0c2398071008208ac4aa800107e207fc55c853706062acc07f814f013e0b840b48d0d00d6326c0ac85b9048901065578095066603fc5fd885d027a189404f402781822adc01387cf12aa2a6454689a70f822aac05182c7006a18941e38478804f03fc55987930f2a2adc2d18303155e181c54786bf02ba2aac02c8041066e0cc42698357069a0f1c01380ac80832abc35f87950f260574555805917f62acc42e813d0c4a2adc18180ff0c0e2a3c29b80ab0f82072455186751a9202d403e830306f61f040d786e5094a19a402082ff0d3902ae55b8807078e02aa051c3030a6e028a055cab7060602ac1b740c18022010c04a8aae816f00440218095155d027e29b809e8163233420c40ab816e))) (q (q (ReplayFast.packedGroup 6 0x384010401994ba06d200ace7100022ab45588105119a28b44dd8c3d087e345406b8cc503a6229c0048d5902e237d46498579005233640098d2d1112163435989ab06322e64289867f1c662b0c6f081731326262c317893f02761f543c4875115fe285455c8ec108fa285c00a809b01161ef425b85630e5d00566fa8c3d000233140e98aad0af200a445e8003156238cc4668a2d1a5a2acc68a8e4718f2005456a8e4f03a231940bb8be4802b2fb46fa8021115604a401e8ee71dd20a8c27b84f90755001e55b8df5187a10fc68a80d7000233140e988a715622abc0048d5919262ab466d85790052336469681371566314455589490516006409d81710026000c7198053021211f47238e4f0d661ab418c8ed5020a233451689bb0b1a219c55c8007126224bc27482c50fae1d446f08ec117da00540088527067a25bc02240159ce22b5400a8020800f004455c8527156e37d461e843f1a2a035c0008cc503a6229c5588aaf001235646498aad19b615e40148cd91a5a04dc5598c51155625241458019027605c400980031c66014c084847d1c8e393c35989ab1daa233451689bb0b1a295c561898714ea29cc19e8b311bc2264c4c58ad100861d0c07d8ca31d8222ac01e8ee9000e188200ac12902ae04742084007939a07aa000cab1003e00440038003156200043e48a79156e14b40d88ab906062abc4dd85471696295c5a7801b005a1b14250803900b218b4432817f096e025c2cb83f9002a1f04040808d0c3a2e0a00dcab1155e000c0088007066a26ec00087c914f22adc55c8b4f1696266c2968aab0d66007455b86b315720024008861f060606c419a852d17c61ab408989b307f20dc4036806f085e10cc1ce801a803f2ad40048aae803b2adc55c8303002214543568d6480370abc142401595720c0c0df801d15361372003c9bb15622abc0048ab5004e00040018011156e00e43e48a79169e2ae45a58ed514ae24bc4988a551c66391c2c68c3d087e345406b8cdb022e229c6ac817119d639c47608add06060afc6f08df519262f240d3866f0a5a006c62980070bba174c28a850f0a3a139c5ad862d1aca31cc04b847f12ae199c64b816d02762ee457f88bd17da31947278ad5115600f4640859b0106021461b400795622abc0048ab50002004455b80391daa38cc723858d187a10fc68a80d719b6045c4538d5902e233ac7388ec115ba2ae4181802b1926069c6f08df50cde14b4012800300122ad40088ab700722ae45f18a2d14ba1f2425883030056069c296805f003e008c2738ba5006e1f0423f801509f60b6c45b86410a7e30944f384f503121af45628007082d009669588891772113c09d8aff17da009428584bf097a1a14316893b021e01bc04b4025956200043378d15187a045c4448bb9117a3b5455b8ab90606000c53c858d1c6600442968e4709ce2d6c639866712ae195463281750049009e4dd8aaf1556006e001800114f22ac452b892f06ca26ac3598ab715720c0c3e48a550b5a2d3c00881a70a5a28b4466801b0d5a050c4d98ba307f220fc19587f9086e07dc08c886d019100965f28e4f18922b54094802680472adc55c8303002214b40678ba3003e27d45d28040803f12fc25e8034800300440118ab900022acc55b8ab1155e00240d38547156a17742f385d3056e00bc07e8259003e2aaa00bcc531a2a2ac461e8016804700440008ab1155e002455a85e71ce238cc7238ab70b1a30f421f8d1501ae336c08b88a71ab205c46758ab3056e174c2ee8d2d1112069c55c80031bc2008c09d8aff08fa3b540128cc7008e00ec02380250062331a01dcc53007e34546968c3d022e22246fa8ab3156201d401d86c90d020bf201fce4f15aa328c51685150a1e233402584d50c5a1af436884b700923b041a988ab014a00f401f8088809700445578009156a179c15b85d30bba069c181852d137628b428a850f0a3a233426a862d096e012c498892f058a01240ad805b096a073c0e581e7135e0604065404b8022002455a802b0166000c1ef835314ae1f042de89af084e075440c8240807737d46968ab31a2a2ac432a811f02ea00ea024c92f127e26ec0598aaf00122ad415b8011034e14b427487d7099e05fc0fc81f50396016c1ac82f5017500c6008800115622abc0048ab50bce1acc4338ab3056e069c55c8ab70a5a1454287851d0d5a2b0c18c84d50c5a00c2023cab1004a331c4338ab715722abc0048ab50022000455985e7056e069c181852d15561acc28a850f0a3a1ab4561831909aa018c018c9af127e24bc3eb84e9096e0754488875506b21a8a012cab715722ac45578009156a004400085dd0ba63b547198ab3187a10fc68a80d719b6045c4538d591a5a22246f080230276391c2c6817119d6179c7388aff08fa0adc0d382071bea000c0128687117a00c47278ad5194628b4287851d119a008426a8129008618b40858c530d6626ac3568bd91d8222ac01e8ee71dd218844f881931212185a021cd2d156634545588c3d155631444a48156804306743d980cd00420c5a01dc8bd006331940988052805f2abc15b82dd0022357425b8547034e02cc29d86c5185a00ac25082410d3610a411d803a8047324c011400195662adc558801101f206c455c8aaf00120adc0008d5d05ba187c07e82cd096e12fc0a9801f1556) (ReplayFast.packedGroup 4 0x445a801100160e84612400380222ae455b8701156500060048005156e00045568ab1000600444dd8105000e2aac55786c5014e003c559899b0c5616b455c82e90a4e1a145848572801f00445558aaf057e06ec29d854710ca016405384a1006630b41d882e100ca027425b8132800f001455b88cd000626ec008833500022ab45588319000e1acc55986ad155e0adc0078005156e2abc008854703760cd42f3812f01e603c45c98ab8801f2b0c33f892f09d21f5c16284cf157205fc05e838514950016002800995622ad40048aae800b0014558800300222adc0078aab00722ae43e48a7900022ab443389bb145a24d4466862b003212c452b8b4f16961af431d87910a5e2abc05c8a15060a285c00989690ba21b9413881108027000c558862b0d7a1e4431d823d00b60ba43e287c9126a004455c85271556219c20b89130db6208c335870b05ce05ac398835902460394420400f800a00045568ab10006001e18c862a800b30f421f8d1501ae000466281d3114e2ac455780091ab205c46fa8c93155a336c2bc802919b22adc0098d2d1566000c0088ed5000e00e4738801518a6001455c8ec115ba38cc0288de1027622f457f8bed001e2fb461e809b01161efc08e862117ca00f445587bb0cce019c02980e0801f005c007819f0252)) (q (ReplayFast.packedGroup 2 0x268c11c400b800e00442f18aaf00021784050852d0d7e217419a843b092210743e78b1503921f0445a8a2d001500360088009155e069c00380bf1571002e4d1836b02c5002600186bf155a0ed2003c0ff000100160068aae8007000c55880ff0001000e0088ab90006024c557400380062ac40008a2d0d26) (ReplayFast.packedGroup 1 0xab1000a000c5578ab5000e000403d835e800f001c0018ab4800f00240068007000200442f180a10d7e002c3ca8a07151e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408089008109000000040002000000000000040008020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408089008109000000040002000000000000040008020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408089008109000000040002000000000000040008020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 87, 102, 157, 174, 204, 207, 212, 219, 228, 231, 235, 243, 250] 0x408089008109000000040002000000000000040008020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
