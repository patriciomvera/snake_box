import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44680d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2102202402803004)) (.fork (leaf 0x3603c0600b115c2b054030) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1822844f891) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 120, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be33c4784f)) (.fork (leaf 0x106a0b) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3646b897)) (.fork (leaf 0x14224446889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc758723e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x19623c45883) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de39c53867)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea19422825) (leaf 0xb6d66234)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3344)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 10 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2944682d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1762744d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14e29451883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xc357f2fc)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233448851)) (.fork (leaf 0x19224444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de39c718a7)) (.fork (leaf 0x14227c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xb2d5e2ba)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd259d338)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 5 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021f43685d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2544681d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1da394668c5)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be35c63857)) (.fork (leaf 0x13625449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d452825) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xcad8e240)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2744688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xbbd702de)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xd8daa248)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2b45582d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15e27c4888f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x1422744c821) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e80c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x18624c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4d897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb0d5a2b2)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd0d9a244)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1622bc5588f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da39452865)) (.fork (leaf 0x17a2844e88d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3cc5a8b3)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c69857)) (.fork (leaf 0x1a228448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x120810)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb8d6a236)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x124818)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c71863)) (.fork (leaf 0x17626c4581b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3646b897)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11f80e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x11e23445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023fc7c881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb4d62234)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x13e2644b893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a452889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c66851)) (.fork (leaf 0x1021fc3783f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x115623444))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x16626c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x121892)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5a034)) (.fork (leaf 0x1822c456831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xbdd742e6)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10215d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1131ab) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12589a)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2b4558a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15e2444788b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1822844e899) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c48851)) (.fork (leaf 0x18622c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x110a1f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2644a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122814)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e895) (leaf 0x13583a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc7d8830e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1141d3)) (.fork (leaf 0x19626c45883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e470881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb7d68236)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x132834))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd5da4346)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2b44682d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235c69857)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12222408809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x1c629451883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc4581300)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11a804)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23646a899)) (.fork (leaf 0x16a2744a815) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622a452889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x123816)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128820))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1be35c678c7)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c4b857)) (.fork (leaf 0x1a625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x10e1a5) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15a2744888d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4e891) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a839) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10d1ab) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xd9dac248)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be344678c7)) (.fork (leaf 0xee1cc33857) (leaf 0x12681c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b45282d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce39471863)) (.fork (leaf 0x1762744d893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d83b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11620c05803)) (.fork (leaf 0x16e2d459833) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c22844e891) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xc2d7e23c)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1c234466891)) (.fork (leaf 0x13224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb1d5c2b6)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15229c52889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd1d9c244)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021f43a85d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2844e81d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc5d8b3)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0x340580a012223846010) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xc9d8c240)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235469855)) (.fork (leaf 0x19a2444688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xd7da8248)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c6388f)) (.fork (leaf 0xee19c2b837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744d895) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1da394668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc658523e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb5d64234)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1101d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xd4da2342)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3544a855)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6a054)) (.fork (leaf 0x1622b448831) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844f899) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11d88a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10c15d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b4558a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xdbdb024a)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc33857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023846c8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x1101b1) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844f891) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc05792f0)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e234467891)) (.fork (leaf 0x14622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ea1b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2644a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc53897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a472865)) (.fork (leaf 0x17a2844e895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x16224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59833) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xc758730c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10f1d3)) (.fork (leaf 0x15626c45883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e478881)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x17e27c4781f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x11b806)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1b23542c855)) (.fork (leaf 0x1722dc5a899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4246)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc2b837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c69897)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x15629451883) (leaf 0x13c848))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc3d802fe)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae354698c3)) (.fork (leaf 0x15226444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c71867)) (.fork (leaf 0x1be2844f81f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb355f2bc)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235464859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1d22a453889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xd2d9e33a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 9 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021f43683d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x16625449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10216d) (leaf 0xcb58f240)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b44688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x87)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e899) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xd95ab248)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1822844e891) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x11e88c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1a233464851)) (.fork (leaf 0x18628c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4b88f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10a163) (leaf 0xb155b2b4)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc53837) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xd159b244)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2c4578ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc5b8b3)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a22c448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x120890)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235469895)) (.fork (leaf 0x13a2444688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xb956b236)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x124898)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744d895) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62ec5989b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3646b857)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c62ac51883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f88e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1e635469893)) (.fork (leaf 0x13623445883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda19422825) (leaf 0xb5563234)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x16e2644b893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1722c454889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xd4da2246)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a626c49883) (leaf 0x130830))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235462895)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11d80a)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x133836))) (.fork (.fork (leaf 0x10615d) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1171ab) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x105175) (leaf 0xdb5af24a)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 20 1 5 (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e899) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1141fb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ee3cc738e3)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc4b837) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x122894)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc558a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239452865)) (.fork (leaf 0x1422744a81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c69897)) (.fork (leaf 0x16228448889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc8589310)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1181d3)) (.fork (leaf 0x1962ac45883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc54831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139842))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb8569236)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda1ac32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd65a5348)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1dc33857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2f45682d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15629c51883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4d82302)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae35469893)) (.fork (leaf 0x1922a444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4d897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xb4561234)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722a452889) (leaf 0x140850))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x123896)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021fc3785f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1de2fc588af) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2744681d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1de39c678c7)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1a625c49883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x114a27)) (.fork (leaf 0x15e2a4538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x121812)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2744888d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5702e)) (.fork (leaf 0x1822c456891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xbd5732e4)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f1ab) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12581a)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2b45282d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x134838))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15e27c4788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12620c09803)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227448821) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xc357f23c)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e234466891)) (.fork (leaf 0x15224444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4b81f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb255d2b8)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2744c895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x20230440841)) (.fork (leaf 0x16e29c4b837) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xd1d9c336)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021f43a83d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ba354668c5)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x12e25449883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e84c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xca58d240)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba35469895)) (.fork (leaf 0x15a2744688b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xba56d236)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xd85a9248)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x109145) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ba2744d895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c63857)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc6d8623e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1e635c69893)) (.fork (leaf 0x15623c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e25c4781f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xb6565234)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd55a3246)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1a233c64851)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xce595242)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2744680d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x79072)) (.fork (leaf 0x1e22c456831) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844f899) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xbf57723a)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622b45588d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xdbdb035e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x200459d87fe853b3bd40b48ef6853717244b342978d4e1a940a14295944a1724368428190be0a02149c72b165a1cc2148c565161e159a147ca2115150a363a185090a790a2e0418142850b29ec0c681bc850321740a142758e9e29e2138c09b01ce051a136c64d163e193a12dc833106a2a2a12cca25135a1b44350869f0476050c3db896684ab14f4587853a84a729d430d8b1f0c3102e605c814284a3209c59d8824849f1e944ff892e849b070453d422f845e29f20dec1bd14f5092e34e8a250da109260a382390f5e20b2123ca270da109162e38142848717143264241856e0acc0a2423f8de208e211ec829166e20b211dc915122e050a11cc8371062051a11bc1071216050a11ac479106e2012119c32707cd08c619c840f07bd08ae45f822a845f0444443822b9186051a111c41307bd088642988570285044653e88830222221a10fc3f30d65087678b8f26833b06746b9421b833a35c210cc19d1add08560ce8d6c841b06746b5417382e6320a105c173190108260b98c7e840f05cc63e420582e631ea0bbc17718e9080e0bb8c72840305dc63841ff82ee31ba0fec17718d905ee0bd8c5483f705ec62941f782f631420fac17b189d07ce0bd8c4c83e3002c62241ef833e2fca0f1c19f17e107860cf8bee83b3067c5f641d780b62f320ccc199177907560cc8bba8337066c5d741a183362eb20bccb9f034205e45c841d383422e320e8ca71045506de51187bb12cd06d618482d283630b8416a41af8cae2c0432a41ad8b02160c54541ab8f4225e43e941a59b0a1ef46c3419d9ace00046b4418f978a2f1c0c1c4d514f105ee624815d189505de63485cb18d505d662b8abf18b105ce63b816118f102fe28880bf14f5036661b8c351572303202ec0d91841002e0058c31184205c4005817f033e30c402e8be317e63014005819f00b630c402e8c331832306c6068c0117e206945ef417197ee2adc5fc405d98422f545548bd6801706ac02e819f17ea05fc5f3819d17a606645e1817502e605dc0bd818302e2002c7928f2316a5002e0058b6082e305c45b7418383062de20bdc17b170d05de0bb8b9682e705cc5d34175831e2ed202ec19f02fe016c0cc819b1812302c5fc8bf317c62f945eb8bcf177a2ebc0d6817902ea2e3c5c88b8b16fe01745be41ad973e15545cd41ab833e05fc02d8c1d183e30340d18c0517e62f940d2cbcd178a2a945e341a3981a2fdc5588bf8834306845bd815116f906860ba8b7e833f2fa40af8bea82ff016c0ce8bd080b7067c0d0817f02f205d45d08ba317362e3c5c88b8b16fe016c5be41a183362ec20cfc199177d06760ce819b031e2eca0cec1991781066e5d48003175506665db815b1771063e0b9817f174905ce0bb8173172905de0bd8177170905ee0c1817b16ed060e0c1818f1e463c845a8418f80162d7a0c1c17116d905fe0b98179172505ce0bb8173170505de0bd817716e905ee0bd817f1e423c7c5a7417f80162d720bdc17116d505e60b98175170105ce0bb817316e505de0bb81791e3e3c745a6417980162d6a0bbc17116d105d60b98b7102ea05dc78d8f19169105de0058b5682eb05c45b2417382e605d478e8f1b169505d60058b5882e72d9c0b8ca7116c5002e5368b548013002457a800a82db0024579800a82d30024578800a82cb0024577800a82c70024572800a800f0024567800a800b001454d800682c3001454c800682bf001454b80068007001454a800680030004549800282bb0004548800282b70004547800282a300045468002828f29cc5378a86828b29c45368a84828729bc5398a82826729b45388a808263002c5308008825f002c52f8008825b294400541299496002a093ca490015049651a800a824727040054121937a002a08fc8ff001504763e8800682371f3c00341178f9a001a089c7cb000d04463e48006821f1f1c003410d8f8a001a085c7c3000d04263e08006820f1e3c00141058f1a000a080c78b000503fe3c4800281f71e1c00140f98f0a000a07ac781000503ce3bf800281e3177c00340ef8bba001a076c5db000d03ae2ec800681cf175c00340e58baa001a06fc5d3000d03762e8800681a7173c00340d18b9a001a067c59b000503362cc80028173165400140b58b26000a050c5910005027e2808006813b13fc003409b89fa001a04cc4fb000d025e27c8006811f13dc003408d89ea001a045c4f3000d02262788006810f13bc0034085897a000a041c4bb0005020625c800280ff12dc001407d896a000a03dc4b1000501e6257800280ef12ac00340738952001a038c4a7000d01be252800680db128c003406b8942001a034c49f000d019e24e800680cb126c003406388ce000a030c4650005017e231800280bb116c001405b88b2000a02cc00708ae0012029c00708aa0012028c00708a60012027c00708a20012026c007089e0012025c007089a0012024c0030896000201fc0030892000201dc003088e000201bc003088a000201ac00308860002019c00308820002018c42d001100b6211800880570c84004402984660012013c20b0001009610480008047080c0044021824a001200fc0f500010076077800080370274002401980e6000200bc02b0001005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x156653c86bb160e1ae22aac773001226cc47c8a548aa30f9453f4293852629ea1efc3df14fd153e1f28a7e8a931adc53c45398d6a29e229bc6bb14f114d6003877c85070a0c53e453180021e420b4c169147110d600287d282db05b421a452d8e5a29ea294c72914f5140e0af85028a4f222453e4523910a29f2107c001041d14764438a7c895b000c256451b82ba03da144c28914f914660b085e08a23056c03a402f82a200ba0a0c14114e904ee09d8a74827b04f453a413f827e29d2280c15d0b3913fe30d8a7489fb05b452744fb93da29fa26bc9f114fd12063978a7a887b1acc53c43e187c229fa0e1c1c314f507060e08a7a83ef056c25f41e18e6229ea0cdc72b14f505c6004843c808f011c2408a74815307dc0548c3f186a15ec61b40a989ae0784610817103c2308426b80a90336304c5fd81d908ca063c0ea81a1094a074c5c48a9f171505c66068c1102e2066a054cbf701522fe227cca7b0e522c8c3964139827229d227bca7f144a1a7420b44f5817602dc09944f38e7a134c2a0430b88f60c2a278ccbb0cc232f2277c33102651376004843c88d305443eb849308d112962528b9c83c30784614449b89363baa26dc49b1dd1135e0f08c2a831f063c5e4446588ca2f6226aca7d0f4a239c44144c194f2134425eca790dc61ada177ca7d05de1e9444542639bae098c6ec44bb9a1e1b9c68844b99c56231471644b78cda06140a38005028912d66a687711a9512ce68e8d0f159a3442258cdd710723762257c4ed01261b42255c2d3155e0b62254c7650e4d116611c8459028d129e4fe89f915150ad616e830105b1091e275824683e30f141ce41e394f6072c1af41bf94f6072c0df81d7832e065409941a38b9219320cfc5a714f105fe03580730ffd05ee0a8846882ef29e435d8b170d6d05d653c8a0102e7169c359405d8b821b8436a405b856a0ac4544400b82ea129c0b981770332319c0bd81e303ae002c02d817f033e311461a8c4717ee068c02e8bf9186e146c5e3405d979a2f9402e8bf9186e15245eb405d97e62f7c5f88c071832017461641d783ae30040f880d91829078e0f880d903c63064617800b188d129e6428c8e82eb329465184a7192205d464944a78332318c101820b03f73214646419983f6129c0f08c2f0332078c60d44a7988607846148c21188230dc55d8c3483c3066460b8c150346066e0bc8bfc833305e40eb8c0282f3078425384a90332066c25281788953063c5e544a788ca2f6a252cb99092e2e6a251cd59000e356a250cd93000a365224fce5b11f6397224ecebd133e3aea24dcee7080a3b9224ccf0702da3c220f7cf0f00123c420f1c1d7180e07bc232817f17c5075e0f18499031e075a24cc46517bd121653c8a0108fb16bc35944678b921d7c36c446597aa13b45eb4463986a30dc2c78589028d11866e88de51bce375c6ec8dcb15c2370a125c5c90ebe092a22fc14702be051222eca7f14021a2c4f8445b844a083a22cc79f1011115e47188df1515115620289c707c9114e37186e1047111464218a8a889f2094417848b0892051c41e8a8a889320ec224444d899a1af2225c6b914f10e1617582e1070a1502224c841028d111e20184458a0a141c0a1444389be159c04d86d68883133c0ad885b09b20b2221fca7914061ad21c3ce9f070e3a8221dca7901ba034435a443994f201dc0a380e501da1ad221bc651084a01dc0a3443394fa10ac59f8888886324cc5998934885f023404e8566885b108c379825a8857220453e44298d6229e2212c64d01a61942211c6f70df608e220fc26704ca051220dc76b0b86193220bca7f13d22cfc4f8441587c629fa208c61d14e9101e06880e50c9d101650a8a78880715a41e983f78aea051a1fac2e905d6150a055c0ab015e04ca1f9c345068604ca1f6c3a107522a221eac84b10a2051a1e9c569011215921e8c88314f90f3e1f8832d07cd0f362c5858d15150f264bd897712ea25e40a385850b0e2a2a1e3ce9f12fa3a821d9c8d311b2051a1d8ca7b03d607021d7c91307290eb6264853c873719ec33b8a8a871f29ec3a1838e84530ef4114439194f61d8434e872c871f29ec2f285090eca0a4a1c6c97f13062a2a1c2c4cf14f90e0e6608cd684c315dc2bc8318845308a4130438189be1b5a1bfc5c706b50df657f856e86f729ec2f2873086ef0ce41de839286e7222c53e437193620d221b6c7bb135a0942188c32706210d9e19c8365877e0e4a1b0c76b09ca1a8414a428f94320a3a1afc1bf14f50d6e512823b06af25ac59b896e869f17a41a6c5a50b390d2e2a585550a7d0d261c98ae7072d0bce1de82f2868f152c2aa85448683021c047856a82cb3b3c0b28ed0867f2b240df428594f607941424337865a0f9219ace2b057238b2199c1470f3e222a12cc5c904b10c8e6fe8e1282c7399c0b18e68863b3bc418e432186720f7a18fc32d07c10a7614e8efa863b0a7477c4287850e29f218dc97712ea2a2a18cca1f142e2a2a188c3f107c902e608380b886070c0c2b5430b8e86142429f430395fa15b217ec6e10db50bce192839285e328f450f876714a90b4653a861d01ca186a167c969168e25b2165c8fb092a0a42164c505097d0b1e47582d4856f1a3c2ce4287850e2b4c14442af828e08e43ea879310090a9674f83851d410a864da8392853f) (ReplayFast.packedGroup 6 0x9c2375c4d30e9e14f2374ca7b039207740e046d5878a0e4a367c5c909d628bc36846818e861a02366c43d012e112a365c573099a1502360c4d90c711afe1d58a750b5e268449a46bb94fa284c26a438585d215cc1c246b98fe21fa449b46b7815a02c409946b5935e0e5a359c6d90dae16f426f82388d63289430d845304721a9e2e086d88d4706342ff468389da02442b246818bca1cca33fc9af072d19f653a813b157a050233dc9af077a209233cc7a3125919de48683948ceb284c53c467388e205ea338c5ef0bda050a337c4ed012a1592332c7970f5614c2331c75b0ece0c6a330c3d30ad201cc26c4437904a20a408484368c9717ac2f481428c9311cc0bd460389ea180a323ca130f4a24c21a6c5e90699191626785730a810bf62e082fc8c77051c11c87b1105d18e649b89350f4218de2d68146822724d4089892e8c6b114c11c86338b5a14e2311c9091216050a310c79b0a61187e53e84d10a92027c28e461d874a0e5230dc4df0dc6186636d8b1d0dad17fe05985fe81ef062407b44d992f225ec0a3445b89b2116a277c32f09dd185e108820e8c2b00e4058802e8c27089c1074311862229fa307ca7f08260f7c0c9c193032204ca305c213041d18260b3816b0481181e05e860386120b6a300c3f107cd17fe0f281cb038917f628981f685eb0bd44738a7c8bf7243c48881428b3b1a2c53c4593921e1ed4298410581f204144b34591820e03ec4b3458f9c6e38e419a8e1f1c02382a2c6ce811d29162e7408e90842b39dc72982148b1338bc72045879c0e38822c2ce071c35160e6ee8df08b0306946e344c59b66371a251cdb31b99128625184a0897f345469544b79a2a34c225acceb19fd12766758d0484cf099c66b41f383e632ca24dcc97196512660f98cac841b325c65641ff83fe164c71841ff83aa164470e41d583aa163c70441d583aa16346f941d583aa162c6ef41d5834a12d46e441a5834a07540ff820d1af906960d28db483ab12640ea85891a85126624c85871a59126622f85851a2d117e22f85831a01117e22f858119d9117e13384c519b1099e10284bf198508160f98205195d07ce0fe81f319310996133883f108a099422f44278cce05f425b442194f617bc3b285150e4d0ade2f6890b02ba17142d382b68593217c263815b0d2e139c164437f807600d41bf434f82ba2444352834e87f710841fd42f9884e0be20bcc1790b3906860bc8c250342127461e41fd82f207f424c8c2682cb059424d459982ca16622cac5950b3117e674e8eac8bef3a6c75645f59d3a3aaa2f9ce9b1d5517c673e8e8c8bc339f474545df9c96086a2eece291c79176e7138e3c8bb338a471d45d79c4e38ea2eacdfd1c29174e6e98de88ba337546f445cf9baa37aa2e6c2091b7d067669b819c8b7734e40ce45b99a1a34822dacd0b1a4116ce6868d228b63338467b400b8016333a2cfc00b1999167661281fc82f316740bc8bfe8b3b2fec60941ef9dfe07ba105cefd03dd080e77f8f0283f73bf478140a9815232da0e9c0a91969002e054800b197106660e98c9a815316740fd820b040602a40cc8c648b3b074c650459b83a632720f7cf0103dd0a76779829c89373b8c24d45999dc2126a26dcedf09b5165e76e84da82cb3ae40b245959d6e0592252ceb50949127e75984a488cb3ac4232421b9cb2086a10cce570431058e72a8163093e39820b1c1631cd9164e70c85919c0a163e6f7858d9bb6162e6e284b5834a36c2104cd830411081e6c08206840335fc10044a19af607fa0d2c20d096a12846bc81a51b1112862508d96896b36846d2419d9a9206720facd4703e907666a281d8894735040ea420d8b1208342518d3f096a353a251c4a31ab9162669485879a26161667e858399d2160666a84c5997e12fe655820583e632520fecc3b034107ce24e84bf040a07f462d8c3903e512fe6428c86893b308c24ccbfb181d063e5c5818e843b2e240c741ef843a07bc24c8f0c83df07bc78a421d843a127424c8f0a893b07bc789416582ca3b3424e8ec282cb059476b44a5894a3b2c24e8ec0894b059476a446588ca3b2424e8ebe88cb0594769421b8436127c732421b82c639c210cc219093e398a10cc1631cdd085610a849f1cbd08560b18e6a8413082410a81a51b2108562508d9e841336846d64207840e08240d28d8e841312846ce42079b4236aa100c201040e06946c642078942366a100cda11b5107fe0ff8201034a362a100c4a11b3107fe6d08da6833b06740ff84b51aad07fe2518d6483eb086c0fa84b51aa907d62518d6283b308640ec84b51aa507662518d6083ab08540ea84b51aa107562518d5e83a7074c10480a918be08020e9cc85191506860d0820703fe07d462e41a1990a32220c7c1d908ca063c0ea81a103a61292228c5b114f1113e76289af1d8d112648885a70d2a140208ac6df0dc61b94370844f0f62051c24588290892114207bc15d022a03da177c2e505dd116e0ad84c5097d0f9647d82d68657000422d40fd82ba0cac07e80f6866f29fc1f88336879b29fc1f883e4869b05741a6407582b6024c03a43c992ea25dc1e683c8875b14341d6457f91f60b4a178c15b0591002600482f08357088c53f4005800a06aa118c23114fd158e61b857b186915861548ad70555157e1568aa7054d156e29f8b050a89))) (q (ReplayFast.packedGroup 6 0x127e227849e8be321e42f845e190f2178210cc8770431086e43b8e4d043522de43c8e78916b21e473d44198a1a143c0a1431391d213f20fcc41907760c4c0fc8170915f046428d48ad826622ae11382a2895312a453d48a994fa050c44d879907a1229e6728cee8dfb013c24484028df31bf437c8146914b0c1416948a394f21a14450c6e302ed22760a384d90f6225b23e0c9af0725148e3db87c08a3b148c597851c9137216442d8142901f2894143c9ff101d090653e8241050d09966eb82651bb10b0624a89ad10490aee15d82c11511226617282d6912f28942e486d8912b29f417282868af730dc2bd8c3491272fdc2858bf88fcf29f470183350fcd1c9e26c890706ad0e4653d869d14f60e443b08b210e4d224648384d91269223e53d81e583ca070a445c3c71d4d22263d18146910f1d3c27f44439d3e110c7504885831e0874102838309e1220e1d58881872a2bac1cb426384c6372c6d78db690eb0a742cb831d10e91b4e3698b250da121fe3b0869b02f121f63ea87d702851a363468a7882430484091896e90e70ba416a459f8e7629e2005c21d0b3e21f4653887b10e6002a43ec1d3001521ee3e88c9090f339cc4868e74843b315c2288c58831f063c23f821c90ef39444758e4e90eb3c140f74873833202a237fc6ff14f921c653d80a503d61e42437c4f1192521ae4f189d712cd21a6059876890cf29f426888d908552196041807f0ac9218e53f840d0621110e4ca8993028d091626f84430da2124412243b194f602941d8486189da13ac153410d821a25ba428c79b125d213e01c802e80cf019c0388566909b29e42d6853901e224c2425c57508ee1c04424cb030a7d1cae26f872a908f15dc2bc8a8a908715cc26f856e8f4f29f43d384d307a1208e4118b030c6521060a3848b080520f62b984df0ad520ee18288fb04721ddc31d483994f2013402885ad0c7203c4225482d877e0e72178c4e505e118ce53c86e10c65208e53c86e10b5a112a129ca75133a16bc12948218aee1d2c2a2481f8e961d4c12d481188fe00ba3cbc7550499039e21e80e70a9116a653c874f0b511e1601e802e8d6313ac14841cf839e1ac45008a788f071edc0a146b381ba193a358ca7b0166204435887f703c629d425582d50f2e23ec18482e905ca29f424a82f50f0a1acc2df8782873723e40d688f1073612b2086c10d12cd20761ff83e907cd1ac653d86b1039d1e163f68784902329ec059881115920b5406b824c903729ec0e5824c90330e9c1ca479781661e5c16a4815860a12aa0d7c65b0b7a06ba359c2390d651d8e6fa8e111c461d8a409c239028e1e844044811839e1ac453d480f920e13ea358ca7901660b5417482f505ca29f41ca87a5133e1ac4404480d944a1a9a3cbc2e514fa0ba41ca88370f2d202e27586dc8ff7103c1f347f9873e2a223fbca7b03ca06f23fac65b028d1e563ca85308fdb023c04385668fd73a4c75147e994f21b8c26883808fcf382c3ecce1f1c650e0653c8539162615220d0c23908a60e020bcc4e50da103660bc80d903411f4e6db8dca8fa332ec0b78cbc858b38ac1628e2c8cab16fc4b780ef0ca91f3e53c8a7d0f8a134421f47cd83f6082a3c0c1a30b921e023e5ccbb0cda32f23e4cce719dd0ece71583b31c591f1e04680870a391f1604f80970a391f0e2de86db01da193a04cc37301320f423e0c7990a61062e0c4818b02651efe4148b3510551e5e23c89a50e711e4e2d181428f2329ec0e5824c8f1f0a84327478d9976199c65e478b9aea1ea46bb47878f4a24e20e7ca7b0166073c18282d2839f073c025804d04721ddc255478180ce19523bbc8fb091608f23b1c5dd0b1e177c72385e104321d8a397c4ed054514ce36f8776839f29ec05981cf060a0b4a0e7ca7b0166073c17482d4839f29e453f853307be104c518840907fe0f8453d80b3080a1a9c0f18a75039e29ec05981e314ea1a9c17282f514fa1e042e486d90dc61aca0e7c2d711f60bfc30d81470c7626bc1af81cf03920e64544839f134a1e844bc872e8d67051c22c879f15f6201a299ca7f14f602cc0c68a790a6612ac16a82e505ea1e1c202854f146226b4359478794fa29e44d687868d671e2422986b28f03114c11c87810dad1e2647d849510511e1e47d8309092a20a411c84d10f0b10bc28e453394fe063453c87071462115429947838cb60a84327478194fa1344046851c8eff16b44bd892c8d4f1b84353453394f21b842d6844b0a6614e23bec4cb02851dee28081428ef303ac22547778dca2a2a3bace231c6d1dce53d81eb03791dbe05982e905a91da617282d48ec717cc73d874d0ebb3a1c3abce971d4d1d4618784aa8e9b165424f829d0b2e07ec18e820a87630ec453d406980d201cc2b343b183960ec23a4c6e3028d140e37185028e8b178c2f381428e8333bc681473990062cbc4024737899607da398c3bf07251cbe2d7892c8e5b12541b6472b8dc61b5a2d4c5a908791ca637184e30dad1c7647a84eb092a159238dc4c703ed1c5e05982e505ad1c4649780eb126d1c3e236817a8e0f16f437086d88e0703c406f86d886671e94037c80100de2022117ca7d045e08ac26883328e0311dc2ba85428dff08ac0a3879f0a4d1bde1d383948deb0e9c0f846f394fa1e9450983d08de30edc1ce46ef91ca11ec37546ed8aea) (q (ReplayFast.packedGroup 6 0x4e20fac4bd1411046653e84d3118103f608c80fc83b322d40ec419d916a16cc684819d1a3a173469985d303ea0c8c45b85d71b9e26946f285f31bf2285c45e44a1916a1282534c8b503e916ee45a85ba939322d40ce4581916a1602460ca7d14060f420a2c8c10289031606282d48bf33a3c1048e970bf222f41e38ea6830b29e426989c8808301040c2894282db0fbc0b64a678ed6172426f86d294cb170c224401b855a006c1514a63944a171c0864a6194fe280c42a84fa94bf0f141a44a5d8a121cf439947c99a3a12cc25d87c891ff093419f88fe94b7280453c4a59891e28fa52bc3ab0729295653d888f155a1fda212c4950eca1092422cdd7108a3762526cd1b19ca12d24b4c5e5149a0e5238ec76b0e39259e4b38b4312d1294e1e38ea28dff013c02986fe89cf139c2b24a51891e27a2527c3ab0729178e01a803b0bc616942e18a38949b0eac53a4a4b8d2a1a5c0a14a499bae0f546ec4a478b8e1402522c09506120a8a45acd3d0eaa34ea054c8b50152290c65840a981523322521ccbb197a2b1c6534a4194f2280421e4a3f8a1e19ca51cc5fb0ef528de2d787a5146b24b45a1892e8cf3284c37186e109b219e40a34a33935e0e4a040c081019a050a516c9af077a25ba514c4910285288616d82ed05be2a2250fc931166224d250ec5130a2a050a50cc4c903ed272653c8a030e9e1a544e44a179c1e3a9c7118e971c6e270439f49f7860a27da50acc93093629d46628cc70fa2329c1064a1194f602cc0e5833f94f60cfc1264a0d861e0b4a505c4c11413039c0a34a07944a1a2c35387490db1281624a89e893f31b8c370883a897338cc71a84b91c2e16124fbc2e105b127a63b581a2924b02cc439488993fe136444889250b5622224ddc33b067a231a2dcc8f50d6116ce2dc85b31a1e34446838acd19f526e61f983de8cc72804497466194f22804366408f8a7e023c29e46359842224c06c45f18cc619821cdc48b0735178631a8a788bbf177c2f8421b843617c2100c21b0bc107660ec820083a7074c66448b58152332a2f8c8b50be1082645a8e8882c7058c7178e44840f081c3c582091b8125461038dbc916f081c6dd416382c622da10cce490431231e06089ba8eab1d5453c4879809a26e243bc03f10f1208e09984ef12a1187e30f8a78901f23944f4479794f61d9443b46fd809a1bf2291c7d50a450a1e1438a7e84d3203c53f4025804a09a41564789904629e23bbc73d0f2d1afe18287888bfb0c143bb45938a121d6c2bb8568874b0e9435f43f990ba164a194c691099617f2113c329044e182a051c40507f1015602a80a288d30cec463441f907e107c42288c0871311cc23443879d3e3a841c3838884270cbc109832a92c3258453d451d8a3a29f24f9c4051396105224dc59b093527c63b88761038127be05e82d693db0cec19e813293d729fc1f983e093d3134c4e649e58472276623b8806939f0fcc10749cd8f4a284c44649c98b4610f24e3ca7f10aa288c14349c594f2134c3a7848493870e941ca49c19c8e08624dfc4950c9910de3af8436937b170c4db49bb818604ca4dcc4d90b5a24c24dbc5a70a0126a608681468caf01c40328656934f06343fd498794f2261c21e49a58bbe1782051c0a3109d099e102826707061f4465349a39c66266645b8e4302c526562a08af70a851fd632e87f493271a6c34c814293230fdc2b8488b9116127a4c6cdd715c237622c4c5890429262634484e90e35261e5928428930b33ec25d8d031a31221e53a847b110d1d7624f88b50eb9260e753849e92ff280449b46538b7e26b43278b230ca525ae50088908ff30e8c3fc44b39a3e12cc67d8d0292cb104c1e7496183862ab40de495f920e257626c896e92a3089430549478676184a2f3c133015600ba1c4c389151111a62f384688df3343c37c8d10928729d40e5813a81230244288473f916a3a1a27ec73f133613f24a0c7bd0abd24f64b88b1b12d524ee04a82a8886b1ec44698434924b27fc483891c92431cf4269853c921f29d41d5890e923b24c458a893692331a7451289f49227236426c800380060afc0a2490f808a04e2482c5e514e9240e501843c920313b404a824a836f26b40db4851828617ec42848ff8ee21b62479c8f314f123f6228813c91e71a4c242428b80c2040414548ed8962378246fc80900de045c0a3481b94f602cc40d48dd94fe063411148db91d60b620beccbb197a05f40c28144919b025415143f78ae60fda010c139004204ea465c569161215b2464c4950ad1231e1138616863f29fc1f8831e8c9314542f584910c9123164d682430f060942460c161028d02fe05e80bf03c121e62fd86208f4f23844748a8a8e9b29f450187a6889f113c74c85f911161d3243bc50903c11d8e227887710f2379c6fc8de10ec522f6227874c8bbf21dc2ef421590f221dc10a4465889e11920b1c87702c5166e10e859a89431e2c25041a5843a1e2c0c781a51b9908063c58200840f1e2c10345cd8f1617320e9c21d03a5066610e819883e7063c10e81f28153087405441d5831e1e2c10e81d51c3516060c7821d0f16160222fc21d031e117a24cc18f043a1262133c21d031e099a102c21d031e08120fec21d031e07f206cc21d031e03622d8c00b0b611656227859482cb113c0b24599889e1662252c44f0949) (ReplayFast.packedGroup 6 0xc2405e82d297231a1439e852c915710344558132971f331457a4427884e32f25c6cde115f52e2e0228942971325dc4ba8765092a15a41e98b87835a13625c2c48b104d2e0e10683828e73239439c4b81861213d416945198b8225ec2d686e10a312dfe1c18cf083a31ef40e84b7d8436266410a4b7b8eca26fa5bcc383096905167158e2d058a05125bbc309017a0b4a57fc4df15fd2dd626d831c96e7131420f858284af095c6d74b719b72372a0a2c8d902892dbe1fb84ed0add2db625a8aaa96d7387c5b4cde115f6382a58ac9ff16292d9e18c89f48f8f15cc3e3856e96cb1e0432a4b6389b225b20afccbb197a05f40af866683b3385c68387c91a6629a445b8d031a3217446e78d2f1bca07645798db70baa2d866e5876290eb1cfc76d887496bf34bc0ec4b5d870633c468148759d2e3a9c24f8874917b11440a046558caa26a23abc5f30e7e1d5c45e4b5b8f7a0a8a39cc2390e712d6623b8802835f1d7c0d74b579d3e25f47504b27814e21ca308ce0d1c3e12e43088e32936f171c4db4abb943a050c248817a895312441e944238a9214e43aa8aba847f108c11f432b865604ca0cdc76509522c9c0cd4b55943a0f4a5a9c4c50b052d463b5861a969f20ec169447d94f2284c23e46e79a1e1b9c6884023837a008c1af4b4d80e214ea2d4ca790e9e16a430fc61f028d156e3d8882683cf079c05e81bc88eb11d42ba855a96732c6459c4a0b8646282a5a5c0bd15a9043e087842a8ee729ec05e8772969329ec3488a6e964b1e94215469b8d362c925a3c77112c12d162d78986968729d432e847508212d0613e8ae49417175c4d24841963a2102035ca7909a6151429e806b14152c7e6538b1e9673210441e4b3780d6150259ac68b14f12cce53c84d302e905ce2698a1302e52cbe47582d4965729fc20686131653075c1ef403d807a1e140a6813c964b13a450c4b2391f60c2441e4b1f89322c7a577c4d315dd2c8647c88f10635032606580c88bf3059426d85f8857f38ac15f8e2c963f0e0c43781fe9083013c0298b04907b20f44204b1b809e2102064c0c90271000e7158e2d058a000c1d94b19809a014458242f189920bc258ac7a507a12c4e3aa81c28f47013402885ad11211e763d18aac8a631e743db85308ccf199c336814695ff014c02883f70ade2bfc41e4b0b87ee1bf42448b0b0add2c1626c897106ae1ec42e0814696030fdc2a0465180ca01c43284afd8b820d5a39cc73908ee1162574c8e514f2134c12a847701ce2b04563879f105e042c4464429880e10a4359c0ed0d651f1608887c5028d265647288a888ff26542a1847f02711a5e57481468d2b1a5434b88a89127224c53d4acd94f6071c0ed81c29577114409f4a53821625b2417c82b15fe20ba45aca130f11224e0e381dd038519ce24886728d131a24178483f907e051a3e6ca7b038e1e2e0ee824c831f16240c78611866a38022fcc29d063a1f322cbc74f0dd6184421e42679d1e3a4c529421d8b2e0c7210acacd0bf107fe55d889304cd063e6f68893157622d410a878b031e08740ff8e40833b37b4566819c889f2b3422747639bda2b343b148859576224c44248bd959a22f22c1cded0b05069655d8893116a06922eacded0ba90c8e6f6832283e7224c0f941d59bda224c55d88b503a916064498abb0b01117e4498abb08bd12664498498840b224c10240d9912603621c1cabb070516c655d85b080172aec0058ce119f10a76566829c863b2b3418e4afb9bda37d257bcabb19b92bd655d8cda95e737b46fc4af185fe0b62577c8e50de52ba63d8863b15fe20aa2b5c76107ee0df61be856a885b11dc25643e994fe0fa41ff854e84b710644c4423f885a08fc12d4ae594fe153c56583e095c314f428b82d295bf14241fb8546956b0b5455a82d895bb04441384adb861e02f41694a718b7e25ec5384ad98d1a063427c47498dc21d2256bc4f505a52b5618482d295a71d5419f4875959a166443a45ff831617fa568c5a70cc5120e241870e896f12d41acc4b703b10c5620283590f4a24da0b8c31502e10d761ac835d05052b3e4c68dc2959b3bb45188eee959334242594ac794f220c441b823915871334560cabf0a891e4e33887650e6515162a08af90a891de6078877884e31aac279853d00d609c2237c46f0f252afe21e82710a912af653e879f151d2aee668868d19a52ae61d58394956f29fc1f883e0956729fc2098a8594fe2a141ef4aa58f622a92558c4ef07292abe39f8e96955b25e449b4aab897e1282554c4ef07292a9e2c28588954b124c415491d92f22472155c7b11055046e1558aab05590426084811b12792a8e53d81e7017a06f2550c10b023a24f254fc45112612a6e4cf839695330cb430e4a9791d60b6254ac893184215ec10241fd912607f2526ccf11a0629321f1c41307c52a4e45b8dce951f29f44728a8e952329f416c88e7151f134c2154a8d87e20cb418f8acb0a9d2a1e05382d6950b2ba420a4a8384d60ab2348c68f0d22050a0fec57b03f92a0619686f694ef1a341f04a7387560e5a3eec7db0fba14f2538c96d167225ba367c76b0d9d051615f88d30289233620e88cc94df29ec39e84f894db11444c34a6b94f61a4c27c46f99bca11846eb8dd9108a36dc41f86f9142f076468c8d2e883f375c20f8dd894131f9c4cc48c188a2)))) (q (q (ReplayFast.packedGroup 6 0x286413886c50216259a082ccfb192606640548cf51a0e1f2400585b319ca33bc4c28a69040e134c50988e50f4a26bc53a8a7b1a4e2d7c4a88bbd1c2e235453a85c909a612ec5098eaf11ca33ec71f87a51032295c1ca8e7f1b5e267c6db877f1ba211842e785d50bae26945a58ba50ed612d45558b0715ee388c2c789c117923b6c3458907144a093c30d810d135204142d3883491ab29dc345863311a929de50987a5176a284c3d289af0d1a29dc1ef8ab704fa28c41ca82d9133e23ec182877f14ce08625dac63311a92d462f089d891ab295c1ca899f16a2237a41ac47717691db65d9887c887f1a2c26988e50dc6130404e843f0eaa11441af850b08fd0a3e34588e511060e544cf88090e7220cc41a84530982023446a87530e96207c147876d0dad307e2068c068a431a2c40784d314261b8c260808d087e148439b8c1d8b4e21f2603c54f165609f406182d49617013458548298ebe20a411c8395074e301a60dc87d0ce2106a48dc81b037e054c42742198472086431d41f58d0a284c3d284d30e7a1e244c388a30e7208e448d8807108211dc0fa4219891608f20e2ce330431029605281c4850b29ec463828498330d7c3aa83f70a89305e4cb8975126d3056040821897871d945e14c1392a2373a608c48d1055303e269873d01cd2fb62de86e117d9302e1ca86f7133e0eac3bf88de86570fcc195469589a21b8c34a86da819f106c2d380cf125d123e3af85ef091e068a3bdc6710ef52c3658686da94a72434196887914a5046e12e811a9813267c1d583a7126e24bc07588de800f001c54548c189b2188c4b7450191821402461c4cf11862232603c5bd080e193c0778a1e94a7294c0a34c0586462bd45e5417f88ee05fc2a14bff97fe17245188a25055a10543de868d12da186c26c493b882624ea601c1430c46169c4974c019d1e349c67d898509762d7c4a88dcf1bca17545ff8a251db633943b184b51b962aac6dc4bff94ce2a840a34bfd8d0a1d242ac4bb789a61cf44c34a6d893a2eda06bc0d709a61cf4536813897f719c40a184930ebe068a5fcc6850e921af25fbc26f05512fd62e4810c97e7030406183f314ad082e51288410ec22c6441e406189a601845258175088907ee0fd820a97e317245ed484190822a1a132c26502ce0e025f7ca7b0d0a1d7c0f04b858f66259a45dc8c70afd01a647a84eb0ec222ec11580691709132626483d08ca319440a34bed8db62c343834beb930a2d7a5f4c8e508e224825f3c0c510952bb657683e082e729e4347873d02e52f9639e8796838b072c0e24be381b208325f0cdcf16db379457a45b985c22ad20f2c1e514f5162e20683de854b12543b585b8840729e467284bb16d907be7428e931d52127c0b2820303de2dd42328ea31d4a0a9473f858a97bf19c451c4bdd9b5e2c1a5edca2f0f76259a5dcce251c6d060665d818119792c1e25184b117190c76751831c8a4f2c1c293469b8a1a1a6a213c4271975057e0af84c495e70e0c56eccbb0cce32f2354c30505a519ce53e86a915b900f601e8a748bc71f5c28386728b77012434f85e2840f16ec10349c99392081a2e6c5bb0b990a764e485cc84070a7410141fb853a07ea2eacaf30ba92bde5798e1095eb2bcc70741d383a62bda054c0a915ed29a669a8a688b53331c57a4423822216a2138c6a904e10e061c08422937326e453f4b91972229ea58acb1514f9066e0cd8a7a8a6324242984a8d951a29fa18ac99f06290f8e1f18a7e8083010453a46ff80b21bfa52cc5ef14b12bbe1d5899f0f4a0a7a43cc05110f121de01b88768d332ee453d468792161a1a344c4c70d1119265778a7c8c231f5c324434d8d32242c2e3834c810318443f3405f80be02025ecc451115d2f5e17286ba97ab239449084710d212f4e1e484d9099e15125e8cd2516bd2c2e0278b0a979f0e344b84bcd87e20f82224c5c508912f2e2eb8e23134a38dc4e08bc99d1e39fc1e3875694e329c45e3c22b101d2f161c1849c9787123c3264bbf977e29ea5bec9c116f917e624f84650bf12f0624f831c977f06345514bbd945e13ac3b585c90da51f663ec8218953b266439f8e83089d04fe4ad89570da504f609f8a9d0279285650a8af497771aec25f4bb98a121d845c84bb78976346234ac08d1119187e53c81110d2a039c30f42eb85d60b8408c4bb587ee11142a146358c6a07f44388c0c95c713b416548618abe0ab443088fb0521136e5778ae3101d0c760b28465053a136c101831d03dd26de17f8a8891fb04ec47e89b683d703544a141c583d607125d9c4e506512ec63cf8831100d26a635389a8975f186c3538146887729e4501843b12de03ac078843e975b0c141694bab961201725d4c4b103b1019603880650c9d19f650981418cfa0504228892e815f29ec4b081c1015e075a5d3cb3308892e966068c9314ea30842bd81fe8c6f25e43d88970886318dc2184a8780b2013c029889c897f0c2454344a184123a5a0e3c1c70389045629988f10229057e250815f16f212fa4dbc755130d1a1e34389b6907f375c6ec8845107d2e8e3db82c09743122c4654b37966e14f25cfc7bd05452bee31a81fd07623032476c8ed15f52e7653d80b303c52e6e6e58b8c858738ac71682bd857a0b0c5444b619b8612c45b04b9980b60ab25cbc4f515a92e566998a689727) (q (ReplayFast.packedGroup 6 0x1adc3b4864886530ca4223828486530d141a18b970962370c6498199015233946798a750fa230340fe849b171e33bc68484b3001616cc53c898514d2081c2e9890d108212ec67d84db1c56192440784d3065a284c3d288791cfe148c1a283431c7e2e9422384b514f6349c1ac8aab118e22ec4a88db9036211846e58daf0baa2e342628af70b06176470689a51c4a38dc4e08bc91db60f7421f835f18320864030c75500c1083e53c8a13078a29d44d7832914f229d41e289af14220e54255899f074e23ec1848a130f4a2ecc10784370a2a12a2194c8e5101e0e544cf83a715de11dc2388531007e183c2828a7909a62394342873d065213cc560854b0a9a042c128460f94f623744838a4b08821b02298ca130f4a10dc254c5311805083e3d28a130efe1d845d984370a6208642548c0283ef241c5128b1913ca2c12034ca7500ce0efc3d289af14f2284c0fb8a7500ce0efc1e289af0c1e01a453d80b3123619bc107460f94ea019c1df8ab91b5e33ec64981990152002c53c84bb0b6a33946798d071a3a173475783c7078a12c47478dc30fa238fc3d289af072a12ac4cf83a7061239fc61080d909362e3c677860f14f6349c40d81cb016607640a582d51db6239c4838aef008e19f20fbc8e5101e07dc5ed88c3117e17040a3847715de0e520fbcce514ea1f446498c0d03fa126c5c78cef14f2239455c8daf19f60664054800b097616d46798d071a3a17345098eaf077e0f1c1e284b11d1e370c71f87a5135e0e544cf83a715de39fc238867514f2134c4728a130d0a05cc39e81f5130e15243ea887d0d8a1b0c20c81f68ceb349c0ec8edb0d12241c2918c028cdf0a64169406997b6170451787bb00d2029c56a460f8f4a284c3bf868517661d8430d883b086f1f543eb8c02819f169c2254067819e29d44d7890d06860d141968aeb00ce10dc53c860f14ea26bc4868343068a0cb40338437102a0c52307c8e514e2134c2ba8477109614ec285850915a510de53c8a130f4a21e42098437102a1aa4182850b118e0b644728649101e136c4258a7b17ee1cdc15b873d09e62fa449084ed0c8a0fdc19486c102861f8c3ca4437972e104c53c8a130f4a21e424a843709b6111c53d88bb0ed6094414884e78f7a13b4153444791ca148c53c85090e7a212c5ea89210c8a1b043f18ae8886f284435b84ab056e1d943b482d50d7610dc26583d790fa20ea033c06714f22ef2033caeb1d5e0cb41c58345068626bc6498199194e32c45cb8c2101b208342d48cfb015233d468387c9001616cc3b583c71cfe243471f87a514f23394509887919de2614534820700ce284c5cb876b0b9229d435b84ab0ed20b5447d8a0509aa125429188410fda132c32786710cce111c53d4067974a2394324880f09b6019c35483050a160b64425827d17fd019e34484d311ca1dac70b85c9121a370c25884950a4628142e9864f0ce229ec60088c7117611dc033825104aa13b43de8755054e0f5c1af44cf89ca1592223c1bf0072250a18ac8f50e5904163b285ed0ce2287427340cf820a1e9453a84130cea033c22381050cea26bc53a8a11102a12ac47d8309092a1d94128836d0f7a083c33785e114f2205425588fb0612125412887b71422104c33a82b7143a133c43e84cb17ae1bcc16a88e301621adc3078191120e00241ca83e717120c52267c685056e23ec24a82510f6e1ec435f883b1052194c2658438888f239426789af111a2394209867514f205cc34284db09a6203c39e843d0a92039c22383050a120b6439b8271168209f408e890707ce24f44ea8ad8888f104c223488d8c9229e2267ca7b177e063446e8819072a0f9c483899f062a1e744bd83f711be136404c84cf04fa223416a82d9011a142c47d830291bf239423b8aee91ab1cf40bb489f892628fa337c4ab11f6104c3b486b70a2e064433783e704ee0a9a41ac7bd0f762912414ca1d0ce2050c21284830edb08e434b40cf820a1db453c89af019e29d23b6ca7907760ed453a86490eda203c26984db077a104c33a89af0e7a05cc342843d0a92039c223476d94f606344d38acd07d60fbc13e8a8905fe0b6239bc7bd113e0ab2223c495013e08e439b88fb06121afc41387d502161d942234737813e08e439e84d311ca0b4c570851708ee09c4115810b055220ac276873710f91a56184893a820b04144d78a7514f2033e0678521056e14c45d98bfa886f284c2688bd717761474046809d092a15bc2b3851707c903fe414843701fe19c2067ca130f4a29ec40d80b30ee22e7434681cf05aa0e5440c8bd7133e132c24a80cf10f9178621787ed0a3914863af84ab11f60c2424a82eb09ca144c2b242eb892a1f5460d428f8132237c1b94105992606646538cb10f4a26bc60688e503fa08342d48a791426192426d84d3101e38ac0828a79101e134c50987a5135e29d4206828f0e7a1a140b984c10c6617843b686bf0a421a1439e84c111ca0b6417588df133e0e52290ca130d0a0ef439e8649135e153c13e82d70a2e2ba2147c649101e134c50987a514f60a3c2068649101e134c50988e50f4a1f5c40c8395133e2bbc23b8c070d1618cc2908147023a25fc34485fa851f307c3458633051d04162e481050ebe1cf434281730d2a261c2a486330d8a20ec47282d905c207d2362c685101e23943ea887d0832) (ReplayFast.packedGroup 6 0x38fc0308edb14f212ec67d8c93033202a46728cf31a0e347400585b51a4e2e5410380ff00d2329c6588a751b5e22dc1018a7b1695080e61086cf01b2385c10685a919de26145af8db708c23abc0f58305150239fc00d41eb9a4e29e425d8cfb192606640548ce519e6341c68e8b95116e002c2da82071ba2173c2ea8e3f1b8612c46e58b8d15ee388c2ee858f1382086c53a8eaf17920e9c1968394834b2e94101412592aa21e200dc3c714f212ec67d8d071a3a2e5445b8ce51362172474785a919de26145af8db708c237442e785d5034a28c470b8a79131a09743b182a30036128c27682030db604941c141a594f212ec67d8d071a3a2e5445b8ce519de26145af8db708c237442e785d5078e385c2e48e8f0da21b643538967011629243b184a30f622bcc10141258dc6109a030c76b14f201a444b86df0c1e03fc4eb89b10b92278c4b78125052a13b40868a0710d61ef442c885513be29ec53a8453091a193c036866b0aaa115c577839507b20f741a1834505462e7446386bf109601841af417f944a172414a88970f0204fe045866e81ff29ec3078a7f135e3abc42a8e171c7e01a45128b3f1db2349c2e48c930332329c6588cfb0152002c53a8a7919ca12ec67985b51a0e34745ca820701fe2ddc1d58a57124a30845d283af181a1dac30d857b040604344d484d3152a2b7424485a90c9e293421c8b5f1bb225446dc85d108c206942ea8b8d15ee388c2ee858f1382086c10a8bc9133212e41988081118e160c4528dc30b0103fe53c8a7f135e01a451285c901fe205445288e50ed6142c14a88970116212c4af40ff8c1e29fc42d89af1d5e215470b8069144a3b6409f84b11b8636bc3078a7f135e3abc42a8e1700d2289476c85c913b604343b580fe827f105c11d876b0fae12c46e18daf14f2225c07f8453154903fe53c84bb19f6324c0cc80a919ca33cc6838d1d001616d46938b95040e174c45b8dcf1bca175453d8e3f0b92329c6588a75140e1f2c2468b8f0c9e33bc336898516be36dc6e58b8d15ee388c2ee858f1382086c10a8bc913320e9c0408583098a080c1c1820d01b207f46108c0d03d612fa034c0690a6229d2034c3bd0f7620442068aeb07be1a3421a80ff14f22f94408860f086a09dc20687bb136a125453a806914f22bac2a785ed0a0a094447d84050ebe1e9420d852105d60a2c1ca82d900fe01f41d3899f11ce2bfc09f817f0d81106e53c84950ebe26d433d882f11f620dc418841b0c36051a282c75f01f619c403f85c912c61b4213bc7bb10222bac13b868d081a0f7a13bc0ff14f212a407f8d250f76183c408843515d617b42f78221081a153c20283091c7e3abc6d78a79097633ec64981990152339467984b11b86002c2da829d1db61d7c4da8ca7196229d43d2841b04ee14841ca82d9181a0e9c13e8a8f03fa39fc700820d0a0909de575840d0a9e10142de894104ee157a2dec40514f226d439e84c1047220ba2afc7a514f21c74547441b94f216f437086db09da0de415140ff8f76183c408843514ea2d2c4da840d092a1d7c575872f0d1a106c24a875f0e1210342c58551032a101426089471176219412882eb01fd106e20d858b032a251c59588bb02a221942af825080d3214c03447bb8c1e26d421a885b10b21eec33884950836296444d48118c1e26d421a8a7f0f76216c42c8671092a106c55d847111351eee42d82ea8f2b012c1d9473790b6226c2fd89bc8c272394238829e886b183c21a861313ce1a34206872f95d60f7a309c43514fe1a2c53c455f81f6050a0afc15f1c66016402783b28a632bac52b45059c2e174c19184bb19f6341c68e8b95116e373c6f28af51c46176c4d285a919de26145af8db706f2372c2af8b8d11a6382c2c78e1f1382057c54e4435886a29ec30789b514ea0ef457587a50a0a183c59f885510b61cbc3d28aeb14f21dac2988437133e0e52282c505167a29e45098c1f151d1416472840d0b1629e42a8819514261e241ca8b2b0c262bbc06184771022125c28280c315a914163b588bb0522094427684df0f7a0a9c0a385050e591cbe53a8aeb10311cb64698abc8e3b1e243d28a7909a6239443388d316a2051a362ccef130910d657586c51cfe183c53f88551c7e2cfc76c8d27192606646538cb10152002c53a8eaf077a295c6e18daf086a29ec05e81b4886b308406c820d0b5233d42d9829d0962174c67d8d070f922e5445b8dcf1bca175424a876b0f4a385c53c8ce50f1233bc4c28b5f1b6e372c5c68af71c46176c2c789a513821cfc2278e83133202042c184c504060e0c3e5837906ea289430d8baf09b221840d084348e071ec44b946c595d629d437b4531936a14c44fc88968d871a7427d467d8612029c16b4675883229ba337c96f021a1c0c0a3460f80ce29fc59a82688a9721cc05680b1156112e61978394840733ec101415f9c6612e415f815f0b0514c61bc829506ea1cba282c277055a157c57182a68233239408c44db89be1b6a259c25508ee1a5a052c1d7014912a65f28a7a888f303c53c443f8cda193a194c2391821083e23b80650a75035e2028a0315c9035653c80d501ad04163af868517d901a624a88f5020a1c7420d8a1c80cf019c757832900ce083c034435991861362194c3bf078a24341c5832d068a0d0c4d78a7914260ca453c83450686))) (q (q (ReplayFast.packedGroup 6 0xd0c1a286b701aa0b52035c73d09a6239422388a3072a2434420827100d6040428b8b4e829f26bc0308a790d0a03340338a7513ae278c59f885b10b2053c1d3899f0f3a1e8c3d28271086e12ac47d8309048a20ea0a7c0cd00ce216459f89e300360efc4d78061029e03341968394829f21041388b3f029e035425f414f877e2cfc4f187a5182e275c4d78b19108229e442d89df0d0a1d8430d8baf0916053c05982d30afe20ec004887d086e0dfc343899b12ee1c840d642458ec20912138ca790d0a05cc39e84d311ca10642a48271130d053e53c814e84d32ae44398343068a1ada0a7c85910b61a1433884210e6d033653c8a7f135e018434e80cd10b6216413480cd00360efc4d7806114fe216c5128a7914061a7448384f70e461c3439286870982226c43e814f160909a633884a883d733bc02f414f890e1c3a066ca7f135e018434e8a25050d018600d83bf00c1021653d81cb173a02cc34688fe80c329d400d87d11926033457d849b171e33946778a79097633ec0cc80a919ea341c3e4800b0b66349c5ca82071d1e018475783c500ce053c76d81eb1cfe0f1c3438e3f010a38fc1e28ce519de29e425d8a7b1a4e09dc40d8b9d0166017c2558153032e246c14c884f139d02161348a7914260f1c1e28eaf14ea1f446498afb09362e3c7478a7b17e60212134c05f0bc608820fbcb3d151d07ae53a80cd065a20620a7c0cd14f2019c03086870bc6226a066ca7914fe1a2c1348855167e3b6400d80cd14fe29e4345826910b62cfc512806114ea006c53d83a7120e1a1c4208b191136055c40d84d3029e134c1d384b915720cc446383f70a0e1ddc2a2414f8f4a239443e814f05d607da066ce7f120e0f1c6728a750fa2324c31a849b171e33bc53c84bb19f606640548cf31a0e347400585b51a4e2e541038e3f1d1e29ec75783c500be21041d58925019a134c0f543819bca1752175c6e3070109a653f8a2514f21a2c14341eb908a1d240f542658a162bfa0eacaab097629e20c7c1d5031d07ae3c48264835b06b4465415f94f602cc3c841599b5e12c46db8de50baa2d82042c1b10f4a12c45478b3d0199018600d863d02ae0f141df8a7519262f6c042868d12c2303453c81fd0d16126c53f81590ee62a54030408580360efc0ab80850c7a0f145ed83c70c8218fc3168e8f1d5e29d469387d119f6324c0cc80a90016057c53c8ce50976284c67985b51a0e34745ca82071c7e206c606878903fa126c5c78cef03d60e9c196839483d739fc0ac805f03d61e943eb8b3b1db6226c12c885b144a225c4f18a63011610dc33787e304d10a2e5c58a7484d30fdc256415982b2055c53d8bf3157206f43c2834303ad07ae1e38e8f00be1e944728edb052a225c04581f6834b1d54269843c82bf2f6c1e38e8f14fe3b645128295112e241c4b78b19011629d43e88c93103630340fe849b171e20fc7578a7b14f2134c0668e7f074e249c25c8a410eee0e54083c331118d03366e18cfb192606640548cf51a0e1f2400585b31a4e2e5410385d314f23394677898516be25446e78de50baa38fc70b8a7b0ec6372c5bb81a51b710216033826914fe1a2c53c4083908e0c0a02fcdc319f636bc5d4401b8036017c3428a7880d31e94400405f80be26c4502405f8ed629d453d801b0d1a183c03480cd010a26c42e48a790d16284c53f805f060a1aa416c80c3018223ac4dc83f313d61e94518827d0b22299c548814300c6302a02fc60f00360334041850b00be0a2c07d857f0581020e53d8069003629e43458a7f177a29d43468b9d09a6284c6538c93181a07f410689b10b920664658806116ee2fcc52b8aff06be15fc48684950eaa1bf4214889c80c3349c2d48cfb192606640548cf51a0e1f245ca8a7919ca33bc4c28b5f12a2370c6e78e170d1629fc6818edb1b5e36dc37c81ea8037006c4d88a04803701843af80691362183c53a85ef0bda226c53f801b075625a433b8343068a2e04041860f00c201a4083408380fe020c20d401b80c2183c03482eb1a4a17bc2f6889b0442041c03f875f0b921b4451886db1b5e29fc76d8eaf1c7e26c46498199194e32c467d80a9001629d453c8ce509760bf43718cf30b6a292414e815f102a0c1460681fd041a006c0ec8e7e8837172436d84950ade1f0c032809b1139076619686f682bf36bc67d8c93033202a40058a79097616d414e8ce519e60f1c71f8ca7196229d46e1815f041a07f460688e50a4207d20afc4bb19f6341c68e8b95116e17446e78de50baa385c76d8eaf1d1e16a4677898503b22d7c73f8db7066e372c7008b8d15ea382c7118e1f0bba163c0af8b7c820f29e420d86a90a2e1cf4083441b94f2284c2e489b10bde188c33880fb12da25ec080841b0e0a130419484d8883729e439e810685d717bc2f6889b0e421c241d7810794f217244d88671020e03ec4b6875f142625ec26082ea875f1d7c2e4815b00fe1b445188b4b075e0b4c47d849510c90ebe0dd80c313710bae2f789b10ce2188c08080fb107625b426c80650652205416c88e709e504fe368813f0db101864d88061140909de53d876e84bb1e343e5876c80c31dac0304203880a1e2207fcdc309622d4a030ca7914f603fc30789b114ea018452b8bf3065a0b4c47d8a130f122d2c354861b043212543d2806302021f944328c0280c3) (ReplayFast.packedGroup 6 0x29d40f18183102a1f5c3d289ff121a124428a857f047a20cc11c808d07a610cc3ad87670d72238c18d408d813a023429440758f4a27fc60b809105de124403a851109da1f5c3d281e30ec2145436b86830ade0f9447c811f013601bc4cd853314f10bbe53a855f14f106d615b8a78816b14442e38761095d024e1ee834506861adc05a832d036a29d40f182d505ea0b9458a81830a2213b4049824a836b157c53c40b5868a0d0c35b80b5068a0d0c09981510d6e0cb43d289ff06720f74486885b13ce226c40a885913ae06d416a82d30a4221cc17a88fb14ea213c0f18497047a0bbc3f9819f125d0bbe2908a75109e125c11e883302a21e944ff880115de266c35a819f0c3209440048a1f04720c6c4a585f10eb628e43f687050ef902d616a82e905ea1e9449d82e505ea0cb43d289ff0132222417282f5065a1e944ff8099121a0bbc53a8c09068a0d0c35b8a7910f202d41cb87f3135e1afc169493b900e0cb417a82e50f4a27fc04c890d14f221e411c4889933a11e4444425f91f6097c128491b8eaa1cf41af41d383a632ec0548199192632445628cbc85ef29f447382f681d70ce4529406f80de03aa05ac2e9016919ce3568672898b131453e440b806a102a340c04d0d01143e2878a7a86530134194415980b2056241fcbfd14f119d633a8a7a8b3f167c41f43d9874e0f62310c9090c410a6614c8a7a8b4b14242d245058a0a29ea44fc5ef113d1cde5f28a7a8b17162c53f4119823229f20f7c1ef0e6d240e58686d885bf216416f469b90ae1a6a1f2c8eb07c923fe4db8b9888ff15043aa847e91e729ec0c587f691bf129c5b3454d94961c6c263854d0a8918664bd861912dd16862d08a1e91af241c50086c088ab28c422a48cf865e18723f8ce030b091eee53c86910f9210f2397cb1f0f7516de2db85a10ef51bd619686f48cc320dc256442d94f22804330872f047210b2047c7f304721fc404744d78d26280426b48c394f228043c444bd897a29e230bc1b1118e26ec30b460b8182030c46384ef0c1522fe53a85a3110d2236425814690d72be440244bd899a12f2433c14707aa2d62144c7a9051114fe39e853f0a8211dc26684d8851729d41d5828a822716bc5008112908b1a4c50084fa8d8729fc51286c2907f060c47948298b5e280449a41178216045c41345818b0229e2108ca7d04220a22408c41305451f964cf83948f9310145008ae48f8729ec2848a6e8f77329c53a8c9109e22e0a3dac9ad12cd1e4671a89988efb240c53c47778eee29e2331c5af0cc50cce19981468eef1a4c39d84848edf1ef43da82a28edb1a4c0a185fb0b4e1dea3b1c7610da51cde7478e851d26099c7548bc08e5f1b343bc81468c831d540e5853c838329ec05581c08a4733bc68487c8838329ec0e581c08a3b26b45f844e794f21d3c5a2445b8a160b4a22bc33d06761ada1ecc99f049d0d06753849f0c8109ce1d384b8829b11ec4ce8624816b239c172828e800f29d4255830911f60d9c29182690f4a001c0a684ab061223ec29187a50a2e02cc05880ad07e60e544cf892f126e1d8414980b5057a0f4c22d8a28829b1da416a88e709aa0264139899f072e0e5435a83d9068224c41ab845101a2028409e883b10fa05340ad861507e50d064bd84d908c208e4245852909ce209a139c7a5125e24dc14f84d908da1c7453c400794ea1c942558309060e23ec3d28c17000e0bbc16a8517016202b41f983950726267c033893704e625dc1b9851d08ae1d6c1a082bd89b211842458568800f233c15e88d7000d1c961dc872187420e5a38ec5a70ef91c3e599889a81d724bc49b80eb08b103566e1895101a91c3619d83648df320dc4ec461981a224c2044c0890c311a06027847715bd04f609e8a748cf7243419684fa8cdf23941d6466d864a0efc1cc40ff9b5e03fa320c599043a07ea310c7b70c4105f60be8a7509e118fe35b82e505a918d651284df0db9183e53c8a010a7117f628b80b30525177653c85dd0a2e22922eec8150ddd16f6472847b0a7516963b2868089bb23ac55a440b8476291a186c30d08161372213c345084d160e35b82d48b03132c23e456d8fea1962117ca03045d157e509855e8acf0e1447d82d88abf267451b45318ad20f4c23045298ada2c442b3452791ca11ec14f450f8e86143a290c99d0b4a2444127450f883214a2282c7430a120a4a262c22f0456149a254c87b171d1206757849e88131024544446192ea25dc5c344399426300a21ac3ab03e1109e1e2839288430c3c56b441b860a0b6a14cc6930e760a621d7c8370bf90bae6728cef14da29e216fc9150a450a662948b1109010a1e5db8a7884ef29fc48384f684e3346453442458dc611320fac971163a25b20d6c8b717c103566e780d482b301342d68bf8829f11dc2ba853e81ab385c0ac40cd8a1e2fa2035c37f113501863b0883c80bf0b7c17f82d680370334033801b078a0efc74789af00c229d43e88cfb19260664054800b14f2339425d868519e616d46838d1d029e3b6c03583a7133e0eac73f8daf1d5e0f1c3d28a130b9a017c53c83c5135e12ac18484ab11f61e94509877f0d0a1d8430d8219086e219424a405f981a23940b9861303ea07f471f8221086e126c5c78cef00be34941d7406b935e018453c868500360efc0668067142601ac53c8a13072a)) (q (ReplayFast.packedGroup 6 0x29ec15b887c907b02c427a8ba48bbb29ec69385dd16bd1a960eb8bd10326171a2dbccb1171d133e50e84cf028512de174858285d72e5453485dd1a4903a653c8ce505d62d7c25b818d1a49012600f8a7514f6349c5af85dd142a03640fe8c21181a03a40e04035806a00ec02486a50b6d07960c681e481a7034c077835683b7076c0f48a889067243448388dc90431a3434e81c29017125447c89b304a10f3653d876506f50c9e53f81930445038653f840d064e0f3206dc0db01c222aa151c0db054520266838d1c8aa329fc2068550900f370c2588b9a900300cc53c873d0d22131c2d6843c8c9b1ec4030420384061a743268517017a1d843d888c310791fce1f986d48fdb26ec2d2441f883e2e323b1c14f028d0bce53e8e03066a0bca397c04b0e5d1c166d788b705e5080e53f864d0376145c06180c1017a0fcc3d8806104061a1453c464d817a145c382864c8eb729e434988d48e8f1d1c51d83128dfb13644b9464d8eca1bf448689ad0eb60ce42e4864d14fd1d6e24a83d309b226b42e4896c8e5f013458d471b87ee1892179ce7f1b8612c46e785d305e51176512845c8e170f14539457d921a26bc1b48970826304c42be846086430c8453f47058e0a26b424a82508e0b0e4c1de8395133e1c1451982cf01ee1c2c05980bd0a2e1d9437e814707ee189453c42cf92f616fc167470b920e1e8452d8aac8e0b06ec51986af94fe0f7c2e482428c9b28943b0897312f2193232fc22314fd195646b85730c4919364bd883c8417241c105440984860f7a0b5c48b081104263d98aa102120012021c04302d604ea312c73d05a1182e3d080908b97241c31b45a5877a0e4a2c8c73d090d138e0a3874909c61b72101c20307c1146e3b0880a898729fc20783de882329e4349844a87af1b541c989af091e188a1a5c937162e24ca1a3c5af0c490c2e4cf86c085e7379460240f781ee0cbc19888c685a313342a242af94ea192c4ce85af110d0a365e68a7e84c30fc4119416787e2104c1f3410d860a236a07bc16714fa06ec40c8a75156e03dc2d2869314f103de4e1881914ea02cc23d874302ce29f40dd8349135e1f9428b87230e2a13fc168845114f222fc1308a97051a1cc439187e5103229e445f8a75021a18440dd8167069226bc53e8ab7165a1d0c23d82d109fe114438a8a3d1476145c54b88e111f603dc05988c70c1600043de814304a2131c1a3854510421c6c1fb89d313b62f3a146c49504be19343de85cb0a36182a130c61108f61d0c365828d029e131c157814281ef146c07b85cb144a186c43f83d6821b29e43918819016629d43a187e50daa2d0c17981bb02ce0d244d78a7d156e11ec16884ff08a21c5428b88bf04c2274c4ed830b0a36172c5e18591021a19540a183f709861512185c0c10186208a130c7230fca20640598a750e8611ec20886d50cbe06ec0b38349135e030c53e8ab7165a13fc38a8a3b0182208c228847b0e862adc28d85cb178609b418288db15c20c2c1a584c70d5e09843b1823b12ca13ea0b3c0b3103229d40b38a788db30c1416c4651935e0e4a076ca790e76160206ec4250ca1034606880dc81cb039407686bc8da7050c43e889e8d9f2cc440140dd81ba112a039c3d30ad201cc0a346c5864a0e621a0ce970bea0d02353c41d11591a0e47d82d6885f10bc3f6842a846710341194321881a0c82045c6d901161b422cec74f09a616bc2ce8a408b7b13bc30e43c18dde1d3c2698b0f0b79094e53a847b04a50c360f483c10619198e3b18b470da51866346818d0d9d17c630d86a703421a5a2eec18d0b8f29e467286c48adb170c3af8749120505a650986e511a2263c0b4453394f2280c26985488a5324dc4cf8396848329f41728240849b1dc43af824c8a43267c4d783988a2328c42e486d289ab267c1ca40a5899a029225bccfb097612da11fc221178d029653c8177047e283c4cd831280ab029402a44af933a198a24bcb31100d124e1d3866c87730ee41e18a88890f29e426688a2881320dc11e43ff8b9215b20bdc48702f50db6249836c85df29fc5768414852f28c420685c706ad090e518840d12cd07fe53a864b09fd06d63af837a833f0efc19c839882cf1424377411f94e6177453a4103867a0e4a05ac495135a090a04cc75503660a4a004c9ab0011024e2638544801323e4004409190d62022046c3ff081101ee53a810302ce04f203cc1fd0e5d01d644281ff14e9001e03a8093068a0d0c35b832d0f4a27fc1ee87690b060bd417484d50132060c003815b00f221f453a81e30d3e289405a400780ea0d141a186b70ed20cb43d289ff0b060bd404c82d311f61354174808d121a04cc003881505be01e453a884f092e01ec498871d14f1001e40a800680f7251449f825080f31e9408f400780ea0d141a186b70ed20cb43d289ff0b060bd404c82e9023e243419689ff0f4a01d41a283430d6e1da42c182df02660b4c47d84d505da024404683dd14ea078c14b884f13ea125c51e8a3b062a1dac03c807b0e161c7c00388c480f32e242b2893100f2067c0a1411f933a222414f4091868a0d0c35b8ad4811b01d43eb809280eb0d141a186b7065a1e944ff83dd121a279c4eb8873012205441f9807503061da4426808d172d02461a283430d6e0cb41ee889b0a4229d40f181b4811b0f741968a790abe) (ReplayFast.packedGroup 6 0x13643d28a131271168e2f287f5068d151e48386c28a1f217c4c441398b6604e2239c1cb067d117e5ca89c8827304e44e4445d81b2166a205ccfb097620221ecc685007617a42d1840a84eb29fc486845c8137026c13a889b0bde178a13ac173013502d62f68765016906960d2835e813709d404d89e313ce29e41ec845f07290f662d383d888df2eac2f8445f82ba29ec1a188c714f20f7448d8b3284eb026c53d889b10b209d41ca834307ba0d1453c88c709a611141af88e508e219021dcca7909a61df213ac3ab133e1e94309409b8136061453a41d5903a0ee204dca7513ce277c42d885903aa226c42d887d10b2111404d41d594f6192c287417b88be075204dca7508e6279c59f88e508de24945d8827514f214cc269854701ce10f404d8abf0e7218140bd446f94ea216442d8b3f13ce239453c874f09a61bac237843c82df17140db409788a205bc30683a70279021e04380970dad125e11c84970d750ee61dc87f90731173e184889887ff26b43af83fe897f0b9425f45c785be050a2a6c54d0285170e1968a568b6f29ec33887368b43284c592457191d60b622b4ce170fcd0aee15d8a7e8abb0e9c1cc4543965229fa297ca01120e235c0a38b3110f114ae34287610c3513be1df86c48987167453f43278b921ed200ac015001a004453f83f3064d122619c83e688db17b452e446b8e9a29e2227c7a71095091e3b585c3048d0bc635082f08837239437c43d794020bba1e8c79b02850ede11c823d135a123431d43b592f616821c5ce7f1d06113a1c1c9ff182d0d0603b841a831723ec16c417b88d605ea099c4ef0ded03f60c580fd026507fe4248542806f169c323403394ea00dc019899d08e607fa17eca3114460f7a179c85507c10aee19c84c2830f061c15d42978e7e0d020efc3b70e41068e53e81a300cd06ce26c8623052d068e3d483d08327329c27885b68273148c5ca4021804204e44898a9e81f3077c0e340f3876a0eec54440778366064c0dd82030eca0bcc1ca899f146629e415b807714f206cc1ca899f0166080c47d80f70a2e236c15040778cbe0f7c35786850b92123c518851110fe15741eb81430346193c09f80f301f225a4036807710090bce0d986d48543212c32a4225880a28041f0407980f212d2106c46d100506ce0d98a7f06860d1446341b9946227ca021c04314e906ce05e87610166030c0608193144a06cc0dc8821041a26bc486820311f6145c1e2838b07e617245fa82d912ce25bc475897b07ee089448680fb14b61b0a112c22509ca1b742b784890e9229e2112ca2517ea17244b7897b07ee123c3b0867114722d942288635012e11fa106c20d0e7a29e2106c0b301ee080c28b8a9b11f6236c0a7865514f1082e47287a50c8a053c3888146832726ec1de839281d308940c9401f85ca160a009c5cf0ba22b3c6e7400f94f2003c61080d9142a03a42ee8ba5003e324c1058a75001e308406c8a1501d22e9464981990152002c67a85b3003e154c1758207102a12ac47d84950bba1d9428485690a5e14ac009420b994e08341c182a10bda18ac2ee878d0eca32f4284820b05e50a8624a82a085e717743b2823909560b2c35f84e510f90a861c989af13d1082e34686e31086137c31486310e6e063436d4013854a385c2ee8509054238fc7578013072a0bf41b38daf15de22dc179820b1db5154e672852288a728bc5c284e285fb0e9c1ca400f8d1a003c0c8819508a629e453d8737142a07f4606875114f20bf447d80a705a5003e53c85530d1a003c5a587368aa72d2c53d4487935a2812007c68d001e154c007848703fa1a9460645538e7a142417e85530f5e15142638b97000219c217ec4950a121dac2b887b70f6219c427282fd1321121e50a85c716be2d2c692400f801e172400f8c9314ea1a340c68acb14f229ec39b873d0bde121c50a81fd10263032243c0e9090e07f460686a51021121e31586430dee1b3c3f28ca7090e08341c18add0092188c26381770d92259c3de87b31489190e0c68a790d1a1cdc53d8acb1022142453c873d172e20d400086430ae1204e352881195961ebc41a85708f5f23ec25546cf878a0e4a112c317012a089440846a5861e12aa321c6710aa6024a2b8c495135a0942275c1fd0419056627588f50ae1003e00781fd181a029c18482d281b71cf42698a1302b1004e1d58394801f28540748c930c86329c10683830d9e29e422985dd0f5e004c00780db156a23ac56a8517014e1cf424a88f50d960ddc3528adc81b7036c56a47af88a62e5a352c7af04a1190e00f83bf0725114e00680150d49075e370845303ad0676453819c8c57190c3158ca7197a2e0a367c9af003e0e4a35dc23903af2d6440940498f4225e41a5401f83ae003c00f86cf03ae003c00f883d03ae007c024884d14f20b4c47d82d50eca003c15b8b97174a1da443e849514fa219426586ba909b075c0a8801f00920b4c47d8765001e2e5c35482c1092a1edc53c82b7099d1b3e0748a1501b2308427a8ad48093075c0078a7b0092030c16941f58df220dc23b86ce83af21ac44281fd181a03646108a79109a243464981990a121cf419c834307e6075c352815b090e2fbc338884f0f6e07d426c87510651221653d819707e521ae50a83430d49213e321862b194e32f42db484d94f20d0c1f981d702b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b466498c0d03fa3394677458f8b1e190471146439c2e176c2eb8e23066a380408f46418c821b44321441b91ca106c59b4011802620d4191801090c72c84298485f801e1b8c06a42ab84720aac0a3484f861227ba41acdc3182620d2426c23d105623ec5cf45018ec2133a0a8ca7502a200e4280889a9093216c5d948459b72372c476483d80960134524428994fa0b942cf88950b3e0a24257483589622db2336c35d0cd9151e2a38a7e905b29fc48386c28f8f29cc3e38457875621cc22b882c8abb0efc192855c850729fc5128282904339fc70b8335179512a625481fc903f0e4c54d8349121a0122251cdaf17ba128c3214081810226622b4ca7d1c060cd455342159db629f42b4899904120854431838a8dc718842a982ea89b71b8c26d475793823b6c3ab436386c6006a0cec3351d5e3b6c0ce457d8afa0e521cec3bf06720e7240ec6c10fc91d6620083e68a6b1cd43ac86df0a69067e4cf819e8837106c3cc84189027267432a4811860a0b4a405ca250be118964208049133e1ad2044c6850dc602243124805978a13a2382ceaf0df62ae4382477d809a1df21b6ccb106d9200e47d8a968e37014c38d4801809a014436047fd8d2629fa3e3c9af160911363a4844c8afb15f41cb447d88fa003a304c4bb04e108fe0b98447047d12de3fe8920889b11340a34439971a190a189c73d147627f4189418194fa21540c042118f4a10e2099cc13026504ee5bf8bea823f36dc3e340cb96fe2f12064c3c5023d031e53e82e1008a031c06480cb003a12dc09d8609042114fe4ba87a70a7d1f1e31886d68b07160c1988394842f060c10b463b8a4218ea303c2e10c0d1ed63f286788f670cb440c478d8b5e053226bc90d15710fc62d68a1e850729fc48384d682ef131c0bb421794fa085c1f882828f0f0134028877d80b214ba322cd2700ee34921fcc7d507f10ab63b288c884ef241c15682768b5304443e381468ac7329c2d884990b51105e2d88262852f105c04d89f484c7329c6108c0d0af612642b1422f981a15ec0f9418786722d8a099cb6d04c61912008ce230bb238dc4d289c1052d0036008800d026506061178a7c80f729d41d3807a82fb32ec65e8181030e05f23a8c73d01251c5e2058ce70a451bee1e283928d7336dc31445918b2229e2307c909126115462028a010aa118161d38880835f17940d7455594f21a4c1dc42cf81161c9a07acb13097902960528a7b14f2181434989df0f85029600082cf014a0654463857f0ea102964d689150f6e18144ef809b13a203d408089d713ce155453e882f05820f3c47d871714f221e4418823907ee029426689770df605dc30786b90696246c228899f0ef90b3e20682ce8efb142c23f4751892a26b43db82508537289414d42cf8f6e26b416789150c0a1f5440589df13ae279c417893d047225dc052ca79103e0292193ca25064d1d0e19688188e7315ec25a43d7880a0f5a390c549087a1bb42a243f98f360fe237cc6b710e51bae43e883a8807142420146dd91ca2c52129c25314f5158e61085630b510e761d5839c8103385c04046db87021b442ea419383fa064c64945b1994e16c236bcb6d0c8a1b465678dca8d9f29e453e84d3140611dc238861e899329f442d84c88d8b0f141ce46a18ee21d940de42a988260aa230bc18d12c916a65bf886f093511662f68a64841b08e4106845883fb07f45c785a9148613aa274ca790976285a1fdc405140210521bdc7a112390dd6610857b09310db65c7887b01b107ae53c8ce5097607aa17dc99d0f0d0ab64ff809b1231094e3a1837a805b00b417d825314f6241c4a982ac85f7139431142ad94fe0d9c2474253921a094c1de839284a700b4272862302a224344838a7f07260dd401684ed12b2094c0ca8197055a13a447a836d0c450ab635288ac84a7241c486858a833729ec2f7819a805b00b4486839281471d3c129402d920e24342c583bd062a241c4ad83bf0d4229ec30b837906ea25644a9890d0a9e1a94156802d092a1d941368a75072a12ac16c83a707522a0c01582f701460fec17d46a5892a097a350c68d120e29fc4ad8957031a1dac3684617877e0de4483895b12a6243453f858b0d4a29ec0ca86a10c2e29f2352c96916f51a864418a7509cf29e42698a1309cd0da63f2836915351a3e68182708ce7265453e464b925224ac14f40d981b22e3c2d48a4317c516c622e8cb10b52064c6498be283ef07dc53e445f89362dfc64984f083ef1e9450981f70c9104e62d881388367127431085b30816117a0d2c1a514f100ee01d81b283af1b8c0eb41f388ba07ca322cde715e9190e6f38af68bab379c2ea46419bca2bda009c951002518c64a88dd08c5722dc0094629916e37420e9c1d319e9002e0e9800a815302a46794621815233d224ec0a9001501d603a849c896b01d425a449b80ea33c20fec1fd0935166e0fe859a81b3036424d45c5933a17121ffc5e507fd1836355867288db1a3c236456d8d1e15b213ac3f304e905be48b816e8b43168453e43b592160ed201fc03f1001088e1118a7e83cb079453d44d789ae29fa27eca0f09f915be18482ca8a23104c2884329908a29fa178c04b065104c642d82f081c71dc427680e30add00d64888034825f04bc09840998a2e026212fc9af04bd18163ea86208ba31f5c44f45c58b5e) (q (ReplayFast.packedGroup 6 0x8f2063c011003a009c43980b1015a16f42af40278022007453a83ab004e2ae40638872804f040c013890714021e9443c80c8804f00740088a750756152a00ec509035a29f400e8011097e009c39d81030d26241c14482b9000a16bc500841111861b1c2b540058f6220c400241ad804e26743d2852682d320dc1cd41658e76134c4728681084504be3d8825e804f00440138a7d05ca04bc28b82d4825f1a64008802714fa049408182e5147628f424a8765120e28942e483570a62218c3418735025e14d431685fc804f040c01389070f4a280443c80c9935a0b7c48386930e7a134c47285b70e6e1a04220863d1139009e53a8011074e09cc064810305be1e945008027002229d413983a705ca160a064ca7d05ca160a027c7490c69009e34988e5099216da00ec04f0206009c53e80110b3e16bc50082e50cfa00744ce80c9147a28ec3088165009e009c53e810300220074172859f0cd905960b2851307b221420b2c73b133a16bc5008761052617a4272837d140214ac4838461126903262d78a0107220a6428985e906ba13ba04ccdaf1b8612c40d640278206009c027406b8c92216422c86d2809f29d400e801108ae040c25d8cfb1926066424e85b50d2600446928e171b5e0a740278a7d1c060cd40358e7f0ec214ac4068a491c7e0494610881501b2370c31085d308160c8c5ca85d7152626945b68e231c6e270439f809902061a4c0088815014a0d842db40999db23abc1c589990fce201c6db8beb19ca33ba035ca750aba0072027c103144a29d400e86930022280c249890704ee1e9451e8a3b10f20e0c3af872b1092205411c82df02d10076081801d0e761a4c28481b4804f0f6442486110b8d00760088a7502ca0eac00e8873018e2ae200ec16514ea040c3498761101a14ac512801114060324004890704ee28ec4398269164e2ae4539882d0f8e145c255801b009e122c47d802700e60af411e86f900d6007448780630131059624883c71d1e38fc2168a7d066a385c701852b02061a4c3b0880d1492004440a8dc31b5e34946498199024a308406c862108162e545498b6d1c4638dc4e08e7f0e7e3a5c75384bb19f612742da829d0ba60c8c2eb821b0be63abc24f816503f62dd42328ea31d263a0c4cc87e7100e36dc5f58ce519dd12462168a7d00220b9453a83a704e6160a216c1030d261d844068a2500222124248810314ea2124349876100220b7c34c8671099e276c39e81e10a2a12542e489ad085a1dea267c3a714062894349867b0729124648382770f4a28f451d8383102a0b7c0d081698ce21a1c0a1887d143a1244241823d05262ebc478873502d22a2a216c0970cb1040e08186850e7614240da42c189561f0441d4235933a188c11a85c4833b36dc403410394fe040c1b34125814e173a081ca75020600441348a7e82070b040928a7d1c06040c6498199093a004469284bb1c7e0b9433e8c2101b218840ce42c1902a0042092ca7f14ea04941348010824b040c50983c71cfe3a3c6498a7f002234943d28e3f102a0494209849509563abc47d830918420364216890d10f21d843128402824b00443b081250fae1f5425588fb0612125415b84ce824b1d84342852b0022205408187a5142612ac47d83af135a0b041db81250be1035664981991db629fc00786e301a910b62588dc31b5e324c0cc849d0c4216cc14e85d31db629fc1ef8ce5001e148c5ca80d486671e945098a9b103e1dfc199410394ea29fc3d940118022040c21684c70eed10b600881030a0a10b41df83488a0b28042d785e90ec214122f4c99d0bd217ac428410394ea142421683bf00221d842ae871b02062a6c38688fb0e5e235a386ca75085a0efc54d80110aba142454b82a0820710b41df830905a61c3408184f48acf20c43d5882a885b00442168a25092a1cf4284871b0ec21df414982390b9218b439384770aea12b2216c0110e7a14243b082930d261c6c51284950e7a17244d6862d120e2c145438b1906ae15d4493842c89af17243934011802229fc1b344318ace0f4a0f5ca130f3a1364218401183d6142439e8d250d0a20840da8a7f15320f1c73f8509092a1d844218eaf1d1e30342cd849d184208bc25486210b6615ec71f873d1c2e29d464987d10756135c3858a95093619fc5648841172a081c00884d301b6051c5918a97166d20860f585090d0a38fc39e8d2510421424342885f14fe29d43d94821836a30342cd849d184208bc25486210b6636bc14e8509092a1d844218eaf0af61cf453a8c930fa22a5424d8ac9172a18ac41084d311ca2cdc6d7862b078e39fc7578e8f1db6036c0a3881f078a221406a40119db629f47018335110a0042410cedb14fa380c442882083d707ac53f836683d71a1453f81eb0a121cf42dc8a7d09a60c2416980bb016e0fcc55a88eb166e221c4448a7f153207aa444c5af14261af41ca89a10cf1221e55c8a7483d714240f5873d0369217e39e81b483d734946d78c0d0b36127464981fd0c4216cc14e8a751d1e29fc76d8e3f1d5e2b543d980bb016e39fc1f983c70df6370c25885d303d6217c32f41eb878e34946d78c0d0b36127464981fd0c4216cc14e8e8f1db638fc0f5419d878e39fc6d78e8f1c2e370c258819c910b3394402486b8092051a410c11f0646208238dc50900a21c6a2c7ce170b1d) (ReplayFast.packedGroup 6 0x58a104c2090be908d61048e98845f1cfc2fa421d8e7e3a620f9ce251c71079e71185da836b388c71c41ad893a16d20cec49d0b65002e00585b2830f3b642ca41739db216620b7ced9043905a676d859482cb3b6c2cc41599db608720a8c8eb05ad04ce3df884c825f24340c341218e76168a08ac68d08f9044e57c86ce821f06d453d41038e9e1e3207bc6dd14f903b60f38a7a81ab1d942364075819201d2069c133106903260fe849a812f07cc5c7406b883e382a02acdaf033900ee2fd8ad08067001c019876111ea12543584033800e04940fb402782de1b4a00ec48b0aea0562008ccfb09761a3a003c027000e0ce453f801114fa212403540118022001c013833b067a18fa008c033004e001c19c8a7f003a004438a832513761c6c284836f06d6125401d4033804e001c19c803314fd00ee16a886111d60ae442580050a5d0076013800706720a0a003c03b00aa29f400880c9004e2434003801d14061e9460b850914061a4c5128761109213dc3618723147a28ec42c88150d0e17243b6887d090626b408a86351609007601d8055012e184453e8a030d26007442d8164812f297c01d8011004e015453e8a030192002453a81cb065e2b9c0038693121a28943b0884909ee1b0c3918a3b135a172424a81510cb217fc04b812108ce291c43e8114819300ec02a8a7d0a12134c39e8a030d26033447289210d9e1554390889b10b62af4050811d06b5027e4138117021d0156008803b00aa21a42848027121a1c6c04f820311f62a5c42586250a5d031e0d880c6813f00ec02a801110d21c6c24a850905a60b1c42582a10a5e04bc54d407d80ee204202ac011004e00ec284849500a90186501844680ab002407b873d0d26243451282d300aa23ec18485c10b26232c1ab85790ef22604253405585a60d2447d83090c9a097a01dc01114fe009c196803b169612542848761108624344ce804907fd00ee0138a7f06860d14486801114ea1424463803b07562ddc0d886b50afe29f442080db00c100ee008802714fe02b41a28343118e29d4284832d092a243401d86a300aa1d84295807d0022009c1a18345118e15fa03ec56509ca01f443e82b6807700440138a7f015a12c46d78dc3068a0d0c4638e3f1926066424e8509065a12541e38e7f1d1e243460686d103fa18842d98ac90b9a174c3b0871b16963abc06a803b14fe0d141a188c70afd00ee2b2872f09ca027c11e87d705a621f43128b2300760fec1da407d847a05ac03e8a130ed229f204fc23900fa14641fd8a3101a501f626c83f10471009e076807d004e157c53e809f133a241c414897712ea044c50087a30a1211ec03e899d0626280434985af0e76113441b8125019103b603e899d004e027c483882912ee25d4189847b00221424076820302d2204a076c07d0a12009c4ce809f120e20a44bb8975022628043d1899d062611ec50086930b5e1cec226883701920c2416940c98736018204fc011013e01f4013855f14fa21a204fc09f0a120044342807d0b5e1cec01380c90376080c112818b05c229f426984750f6a1af2064c09f0a121a1403e85af0e76009c3f281b114fa11d450984d30cf21af2063c2e10163062c101409f80fa16bc39d847b133a027c1b2807d002214243778a7d133a29fc34285af0e76009c1a68611016206ec1f08225043e28d426383d08163004403e88dd1c7e33ec25d8c0d0b3612742da8daf0a121bbc53e8ce50152102c2e683351c063b6c0138e170e0a09c46818cef095208bc610830905a5027e27f85e480fb29d452b80b1120e280401380110df601f4059886914fa1e9416f82d511d6027c3f287d7086e093c38e885b1629027e16a88eb004e28044838a7d0f4a21e416084d10866027c3ad407d920e280428480270e361df403e87e500920a841fb87db0ea210da03ec0270e36241c500850900fa031c47d88da818f07d440e40b194ea295c0088a7f015a370c6498199093a237467d84bb0b6a38fc1e380271cfe36bc25880b106ce2d2c7578e8f18420364310840b0b9a174c06a83df1462031a058c01114fe2374013849501620f7c51889ad0b920adc3578a5910fe1e0a063c5c9056e21fc43e40b1815a1d84295868503760b4c3e0857f075e20ec41285f109b216b422a8955143d02b603b86a880fb05ac38d86550efa18ea013c011015a29f43428a1300fa03dc3d28873004e0d3407687e90c2221f411a40ad80fa004407b876880fb1424008873d01ee0b1c40c8a75133a11ec30e853d053e131c3cd82ae806729f432480cd02e6226a013ca75074e0e5200fc7b104a10076501818509a619ca008c01f0b5e1cec0818907140200743498027006602b40088103003a007c2ce82e50b3e1cec2d780270066241c500866d095e287c3cd8949129e0d3c0a18367065201f43bb40ad94fa0b7c17d894f069e16040a14027803e16bc39d8103120e280400e8693092612bc50f879b129e0d3c50e83cc803f009c53e8011003a02b419e833b003d02b600e8364804f040c39e8027056e0b7c50e40278022040c00e83bf0f4a009c4838a010eca0adc14985ef113602b40038329129214a2056c3bf056e17bc44d89070732267c1a5894906520d9a013ca750aba00760818011003a009c43982e9016202b42de80c714fa27dc16c88fb092a241c25787ef0fbe))) (q (q (ReplayFast.packedGroup 6 0x1fc05c41d583aa29e453e82b5059a0b6e53c80a314f62b3418283d8859b1cf428480ad14d50ad60ea8a7d14f2028c200835d14f60c3456681df056a0b7418082db0182030c1f98222856b2a241f6846482db0c3415a82e307b22a241f682cd02d90d7653e81d5080229e4051846f061a01dc0ef841306820d74236446f8d3229e2236c2dd038d0b8e15a82d505c6071a200c3eb080210520e3c1db038e2a221ecc2b507b211b20baca4b02ea1112236c30d08c20fb43788a8908cb0b8c0b6c1cd02d911861f5875887f70434209884b07f61b0222bc50b0a121fda221c8d712be26bc54d44418ed6022a21fcadb08b629ba0eaca7903aa1a640f841718d16136c0b8890d144a10b626c843e83e31a2c3b585c909b60c1408683d908b6212c05181718dee1f9446b408d860a0b6417183d90d8a0ad40568893074202340b883e707d607c20eaca79181a36bc7018a7d063e39fc19a83211d1e0f1c757857b0d320c142168bbd1c2e12ec2cd8cfb035a052431087170b9a38fc3548adb0c8a30845ca856303a9028e0518a74887f2ebc516881e8867243431183df146221fa0eac62b03a910b61e2869907b20e4a1eac3d50c16219a1f8c33517710f2e19a85d882cb2abc70f8ea713460f2c0b243d1878e3a3c5578ea70bb2268c4d2820907e107163ba81c507a1108e4bd8afc81ef29f404d80f682ff19c40bf441f8ebe17244d6813e829b196c2d585e5029907c615a83ed03e10ffe2bd8c21181a33bc04b841687e317e41e5ce8307950fa67058e1f05250f661a18345118e0b4a149c9c10bb2086c2f9829287a308041a643cb9d1e0f1c3f543bf91de22c418d893c876b18a436b42658ee209921d8c57502a10ebe2ba8ba08427084c463881082a3122c330408787ee15140a880870ec5015e02b80c30f090e8e17082d8873f1c040a3439b89460af21c8c30505a6030c41142c194fa380c19a82c0863b387c18e417f8d3a1d7c0bf438b815206721bfc0bd061e0b4a1bac30f09ea0b4a1b9c325077a0e4a123c69f048d0a6e6538c0d192613ac14d436f981a0dd214cce83046a07740b481fb078e0a621a6ce8f06990dae6d78dc309620a2474f897d1d410a6e5bc886f05350d6e5b682bc804f17440df8026869f2114705433f91ca11dc577888084b31dac4d68907144a2c1457f84df0a16141c19f825884db26b42e4826c867717241e4835686533a0c2c683c71d450bee741823503ba061c0fd888b02dd0bb63d2899d0a4d090e2e489ad0ebe29fc20a8a3104861edc4c9813f121a0f8214dcc0d0e710a5e73f825e849f3a1411a83c70412093a11ec3ed01e60e620f7c907135a1dac5128b3883cb17ec33241dd878e08ba0e4c7b705e21bf20e0c5730a8906fe3db823b135a0a6a0d9c9a30f220b145b98584832717244d684950ed609b20afc48d087d054e2fb81ee82970cd419441498b36064a0a0c9c10436082425081871d4e08f40fd411d920e02aa057ca7f144e2982055ca030d16289414b40459b8636bc5498055008901760b781fa808f07243c540459b6e190c2c7825e807300cc53d805d14ea072c08e8045121a0d0c02380af0072185450987a502a6052454d8140808f0d0c1a280aa808b04740198a7b00ba29d40e5804503661f943d983930166057c0a582d51676284c3d288e70ffe28d402388bc836700cc02e8a75023a06cc04d868b0382073a0d9c8150066017402284b10066349c1a7805d192629d41d88c2101b229ec0e581e5036618842058b951b5e18ac6e18a9307023abc71f80b302be2e7437489f105aa1da416981ed0d1a003c1b387250c360bb470083af058636dc7478443013206fa022ca7b008a29d2055c0ab14f506fe2ec81be808b0114145896102960e4a0eac32317d6047c15e41bf9b962e347058bb90676387c70b8bbc823b00cc53d8a7d06d502ae05581be80bb20540198a7b0716157c196805d12c207b40ee8395023a0e8c0ea411d8166017a02ec36f0716157c196803314f60bec34687af06b6289450187e906ce26743e0816b167621a405982d511ce017423c87a50ffd017604d805d14061e7c08e811080bb28945d787d71406026c5128b0913e201743aa81470c3e1e7c08e435b80660e2c2af832d06920e541e1835a823b132c1b9887d023a0dfa0b5c16b08de08621adc32d14f602cc37483e906b50e2e0198a7b14fa21a21c1c9af103d0dbe019892514f50c765578ea7093e17644d189a51d060824749831c86d702cc3b44171879605c21b2c075142d0d761f7841482e307b40b8435b873e1fe417f8a20869f066422e8c910762308202ec5c100ba1a3433141c18ee2057a0b2c4a502c9011653d8197032a2ae453980450686179c0a981c085f729ec0c68a5482cb059417d434d955e0f1c1574289982636dc3218dcb134a2e342f9858f05110cf62588380852705a44d18292867727044d185df09420abe2f982ae8527128414943298bb22ee412f4313972a026217dc15903f50ba670f883d16d1025e06c887b012d0b062eb8b6d134a1dd42f989c110e90af62eb8775134a1d5a157c16905273a9c14981fa854317dc127428982d2270414481fa8533260c0ac4293893e0562144c75d02b109de0b781fa84e73a0c10e42699b8612c42e9425f934a27042f98aaf049f061c75381fb047b127c0b741639c66) (ReplayFast.packedGroup 6 0x6840ae8bbf062a29ec20982d1079e0f1c73f8495135a3a3c69384b11b8636bc606859b068a0d0c14288c711763394653814904c606f41af86a105aa094414880a906de148c09c81e9039a1ef42768b950ba60a9c54982b304de05f41c08e03100a0aaa02dc3e708c21f941ca83ef00920e841fb82bb0a16016c500847702a2212c334866b11d623a447087db0632062c21b89f500fe0c0a02dc147099a15143aa81c303d2076c071805b05fe0aa215dca7b037a0b4c17f81da8557026402a8e0b057509660d08a79006e023c0ae8bbf14f6104c41980a503ea012c266857302ea1d5412c41f5892a26b41db82ab04720bbc478847703ea15d40a881330a1623a4334866b09da2c8418c837d0c5e0d5a0bac5450a0e05d2177c9ad076e0aac1f281f485a3023c07b8a78834329e405181a084db30347058e0d1c0603fc1768aab192612d20d0c15d081e023c53c8339091203dc1c98acd048e0fbc07982dd15e105760ae81a1135a17245ed41a183420cb453c82d0849323ac42741a1811e057451285c9006e26b474784b11b86349c6d78cfb181a166c53c84bb035a0a742e982ef029218842058b9515260e04653868b1cfe03dc48383c7023a172c3b5844112ba380c56e848d013209b46498eaf09d62dfc5f580551c1638fc15d418194fa23940c0415d94f205741308a7d03420f0453a41a186720e9c1ca415d811e29e434588c314f2023c07b8a7b01461dac50083390d1600dc24a801d081a12244d68295144a0d841f583ef09da068409983950fca10dc43e839307421ea40ae83790776251c463802311fd091e1f583fd0911007624a868b144e0b2447a83f90e52091c43e8445003a0922177c08f14f200dc16642d181460e9c1ca42cd8ed609941b38327014a17241b087b1140e0fdc23b81510c5a178c5328142858320c411c83f705a10aee1f889c11c2e0cd418e428d88ee0ec213ec68b144a2eac40642658d16230a12ecea90bf1090e25e8755123609940e140f794fa134c07b422b880a111a110ca2f0b921d7c27141d594fa08ac0ea822105e615b42028abc811f023c01b8314838b39fc0e241d594fa134c47286ff020a15b434d84c50f321b4a047c08f14f207541968007135a20644828a04811f30342cd8a7903aa001c0a48621033a00dc2e88ca71c2e12c46e18daf1cfe0c8474789ad078e3abc13e8e030576023c2e687d50ba6142471f869106462d241608b4b15260dbc131828d0e361d9452e8011197a2b744198627150d023e53c81d5006e303400381490b36188413e82bb1c060c8475783c71d1e39fc0ce8e170962370c6d782cd04fa00dc0ea8a79000e0c8475783c71d1e39fc12e80bd0612023c47582d6811f1d9424a8a79135a174439e81f5011e090c2d684250d66101438c844a84bb001c4d6871b04ba380c606859b029218840ce8ca71c2e12c46e18daf06de098c56485cd0ba60c8c1468a931c7e0b02166cd25053a174c1918b95152638fc16042bb99ca148a146c60919ca2f1213eca7903aa26b415b873d09a6239414687d510fa10641d684f3166e1f8c06d871b07ee09f40f5428d83aa00dc53c873d09a60adc20d88e5135a036c047427d800a042c48686ae84870c841f18242811f1cf4284871b0d2e023c35d41d584fa29e453a81d5063e0f0453e427d83aa0e9c1968399051a06ae53e82ed03560d8c1f041d59a4e00dc2588dc31b5e30342cd81d51c063abc67280a904160aec1c58ac9053a2e542e98a93064609f418a42bb83aa29f4672820b181a166c0548eaf1c0639fc69380370962370c53c8daf19f612ec0d6829d0ba60c8c190840b172a02641e58beb00aa382c1f88201069a08dc28e427d85760f1c7478e7f0962385c71f82c0846f385c19a87d88417303467783ff0ee605220eac0371d5e0754080831483ab00dc53c811b03aa1472080cd27181a166c1768c9303fa18845df857b184203245648b9506423a3c6728075078e29e42588dc31a4e36bc606859b05da324c0fe8621033a0a742e98a93070239fc25d8a17020107560fb82ed05de0ce413f801b0725046e7578321078e3a3c2588dc31a4e36bc606859b05da324c0fe8621033a0a742e98717172a2a4c1c08a791cfe33946778beb020338fc144403794f200dc10582cc80c7028432b4037806e018c2098a84806f07543d28a791426109c10580cd0e7a018c47284d30202142459b811b14f2075426988e504161cf42848b3709fa033442b8853044208dc34880370a5a1d9c5e9411b939a0d6411585ad10f2183c48687ba8203075453c84270416018c20983050446105428484650f4a284c4868879019a2d2447284f309a6040416c827d0e360fdc2d0833311a6046a232c64904fa0b62213c0ad041729e421381d5041629d2213c1d5084e018c53c8305013623942698b1514f62b341ec416d88022b340ef816c884f29ec031865f0d5200541f6c343118d082e377850b0d51018e53c8063023a07520f8ca7903e101a63778a7514260f1400386f50df6109c54d881f14f624341a1820b118e246a031ca79177a075453c835d11ca1aa419080630d5229e40038a7b0182030c3f940638b921dac5c8884b0182030c4dc82751462144432884d514ce1394460847114a2018c034435d8a161aa2027c5c90ed6013a180cc9301910b8e70f83d0856b)) (q (ReplayFast.packedGroup 6 0x324c5ca84eb15260e044d685c9078e3a3c2588dc31cfe36bc219889d1c7e1f2c09d828881e701a453c80eb00f21a1439e800906720f5c190840d13be27744ea8ac701e61c8c04340f3867200242068a7900d21cf407580790d0a0f5c5638591064227744ef875f03c211642e8868910fa1b4c0b2815d0492212a043c4590ebe1a1439e86890b6e21f443b866502ba1ef459182a3010d03ae284806880f329e45de8a7900120ddc03485090d0a1cf4086875f0b92022403c89cb147a27744ea8a3b112e110c23b8b3703fe1aac1e48a1e80f329e4034807906ee0c1408685090e7a1c6c0a7814709b2172405682d917de17bc40f8433135e25744b68a310f7a2a0c20a40bf817e02dc05d867107e61ee4519896680f329e4034873d14fa03dc26988e514261e9421585090b9213cc59b809d028e136440f810b135e03ac2044069801229e4034807901e6272c4f089dd01e229ec30b80f681e316b450f80f10ef22c0c29c40f394f2028c03c800900d227844ef89cb14f629e40798617023503ce079816d0629046e1d38a7d02321e7c47284d302360fdc0a8847f08a21f3a0b6c07914f201a407b82da81e73abc53c806901ee0cd403c84131c2e39fc53d800913be349c6d78c0d0b362a8c610857b02da370c25880f30382142c06180c107e60f9c67280a907160ffc564829d172a174c54983810356002403489d513ba26b431b83f7014a125453c80790826223c3aa81750582133426381f50a5e21f423b84ad0c5a11220d5cca7093200dc6db80550c82163c1c98e3f13820f4470f8e0b1c060f040d541c180f200245518a7900d205b407989d513ba26b431b83f7014a12c46e1857b18423abc07b83351c2e39fc6938daf181a166c3fb891b194e05241318ce502ea126431081390a46134c01b85d3172a380c6db8055152620d41918e0b1c7e163c11b82e2835709fc03340f380f229e403480f708262b3419c8489048e0fbc1c980f305fe0b7416c416d81ee29ec566830507b101e653c807904ca01a203cca7b00f22d2a07ac0bd0d5101e61528a79014629e4034800914f605b43d989cb13c2275407a8a491d5e277c3448d271b5e12ec606859b19f606b414e89dd1c7e07c46e1887d0ba6169c50f84d90aea122c03c850b1096200c465407994f201a407b83351cfe385c00489e1123633941dc80791c06282a0b6ca79001201a44e589e113aa03d45248e171a4e36bc25d8c0d0b3633ec0d6829d02da23940868a7d1c0638fc6e183350ba60c8c2eb87b31d5e39fc4d28ce500f339fc53e83351b86380c70b857b184229e425d8cfb00d2349c6d78c0d0b3602a41ff840b17d62e546db80551526163c50489c11d0608d40ee81a10b12161407f8aab00f20b320d0ce830b1a0ca412e416d94f2002403489cb13c2275407a816d08ee125a0b6ca79001201a44e589e113aa03d44ee89df03b20594238849682cb051c34486650286169c4bc8a1e82a329f408c84d311ca1e7c1cf411b94fa2394269850b161e246c089853a81eb1cac3b880f4820713340e041018a222a12034c06914f2028a06ac0c301821fca046c0c107e501a60348a7b169501a6034831f065a0e9c0d5839880d329ec53c806903ee2ef418a816c80d336bc606859b00d20524310819d04c62b242e68d27172a18ac73f8eaf1c7e29ec70b83211d1e0f1c046865f002a0d0c46386a91b8604042588a9314fa380c1c0833506b502361908daf181a166c03481490c4206741318ac90b9a349c5ca862b1cfe3abc2bd8c211c7e29e467d8beb097636dc31886db0c8626941a689c10b1e2c1c5558ce500f101a653d80690fee030c06083f3044501a653c8bbd09623abc53c808d14fa035422b80690201035653c811b06ba01a2046cd271b5e30342cd8c210af6025c310819d053a33942918b950c56082c73f8e3f14f629e470b8321066a02347478dc3078e2a4c1c085d7134a17cc06a87f7002a0fb432f40d5878e3a3c70b8e7f0af630846d78cfb17d612ec6db80550b1e09b44e08164811f2a54402405b8fea040a01bc80509e21b9c6498364801329e400480a2806b11ec39e823304c2101453e84d311ca19bc0c288a88013023c53c805b006e002450080f7006a02943c389070da625940ed40098012023c53c80d500b503e6349875f101903561fc86930e7a1424164879281230fe42e884590502096c3694009811e29e402d80370012103402d8a79011e122419c86930e7a03dc12383ef02a20244206848907de091c19c873d03f21a54158850914d608f405e80f8812302443e180d510fa0e541c984c707420eec10f8451115e068410182d305fe071a048c05b006e103453c808f09120ce4349873d0a1212543b282c114ba07a4202833914f2131c39087a101221f920f4c6710f36024429086bf105e159c5b7876e82a329e401b808f00b6103424484050ba2092c2e480a5005a05443b64009814a0adc369873d0a12131c2a28907140226b4349871b07ee00242ba85770af21e842e587b311ae305c4eb899b11bd076e0a8824a8343062c45d8279128d057624a85090f36024429086bf105e159c3b784ed0ad5054603f891880b729e4051815d011e29e4209805b0f0e0f3c07b405b82ba00dc5df83150826125453d808f14f2029456682d1079e20cc12c87d71496016c01b8e3f1d5e) (ReplayFast.packedGroup 6 0x1b6a008cbbd001229fc4838a7b002202f418482d28023349c6d784bb181a166c67d81ad053a002453f801d014600d46e184b10ba61dac7578e170d1638fc5008e7f002200245128a7e80231cac0088a7f0d161cac2bd8c211a4e36bc25d8c0d0b3633ec0d6829d1b8612c42e980970c42102c5ca8a9307021cc426b806308ee0ec45f5865d060100460a4826300e21884564801117d63a3c5498db700aa0cf432183c70b1e26944e0822f030e07ec0b7849f1d4e08747418a09067e01de3f286c080e330342cd814904c61884564801117d601c201ac68b021a009c285803480e336bc6e18a931cfe12c425d8c0d0b3633ec0d6829d0c560e045ab8044803b002453f87870039013e4dd8026803b013c18a804f0962370c00e80ed0af63084757890d1c7e349c53d80091b5e30342cd80710a1626ec0348ca70292158c1b78621159206742e68b950ba62a4c1c0806319ca00da038c04f0962370c00e80ed0af630847578e3f1a4e00246d78c0d0b361fdc65381490ac60dbc3108ac9033a17345ca8ce50ba62a4c01b838100c62bac07686a1123629fc500868b04860b541698a9b11d615bc35d86c709ca033c43e40698962370c076857b184238fc0048a7f1402349c6d78c0d0b36223c04b87550c423394081820b0272148c2e98b9515260e040318037040a324c23d85af133a0dec44887f50761014e08483f7021a212c0a384e10d960c0c3a5875311ee0efa027c00914fe29ec08680270a1626ec425802f944a1724221802380a6007a00ec02300d20072011c00914fe1a2c4868a7b0046142c05e80c3018226ec13a8a250ed607bc4d688970b9204b447886df12de04fc18d81291095008e6938cfb181a166c25d800914fe013c3458a010146246c67284bd0152082c205801117d6008c47582d48047002471f8eaf0962349c6d78c0d0b3606b414e8dc30ba62a4c1c0806315d636dc02a858f1382190c73f820119ca0d7c2bd8e171536220435d8137192601c453d835f110204dc6498135039a339401181bd1d5e38fc693800914fe30343b981ed02aa30841368e1f0e4a0b0c01789a313da12d4127815b1556162443e80ff16661fc2038c12b194e32ec2758b79155603fc040824f031e308418482d2803b002453f876b003901a6004804f14fd018e73f8e8f078e0112027c68b121a0434013850b006b28944258a670ed617242164027860a0b4a00fc68b009d005626685730a050026013801514f201a40048063003e041401a89cb165a2774038840f088e180453e40718b7e06da01aca79001201a400a802700c6007c32f8104803f001c3428035139628f44ef89dd13aa007c4b2844714f900d655b803514f9018e1968026806b08ac1f040318d0a1b842e0851a804f29e403480150012009c53c80150b5a0024486833912f616fc50f81b906ad009e1128685004e277407840278d0a088c1ef8a310dc2119a00aca7900d2002400a8031006a01c42878027002a002453c80690e7a00c401a807104c2018a038c50900d1018e53e818109a6239459b4035802a2acc53c800900d20054018831f14fa033447284d3065a1cf43af81d5091a11dc59b853b0e3e01c42e489ad0cb100c6196873d000e1a1401889cb147a277c4ee89d5003e059c53e81190226134c47280cd077219bc3cc853b0a7a187c33881430e26018a018c007065a1a1439e831f15662a1419083e114fa28c420284d311ca033426082870ebe119c08089ad006217243af850d0e3e1e045b280b90f8900c659b860d056a107a00fc6850ebe174400f832d04c200d453e8a7509a623941d381a30731007e20f850908ce17244d68477091a1b9436f835700ca193c09187a703fd005653c8069003e0054048402b8096014c561401f802a0c5403c865f003e0d141a1842080531c6c446401f80d229e400a80090a1201e438d823104460434486884b07f6051c0938997021228ac45c88b31436020a00aca7900d21cf40048077003e0adc4d6801513aa142405285cb0da6131c1fb8544802b29e40348007003e3a3c03b800900f2104c4f98e170446005420a8343013a03ac5228695061213d401481d1045a0be4015826b0c0500ae16b803100560bda075c90d135a0f1c2588dc3181a166c0a48621033a39fc6d78c21082e2b2471f85cd0ba603ac39e82c10e36134c4728921166e12cc3f186c081d729f470183350646121c3918eaf1a4a0c4c15e409d8a1201a200fc06914f201dc2e8800900f21cf411889df0a12007c11880f706721fec34a830904d60b6200fc765092a0adc4d680a50a9a007c201407780d20024284810d14f217241bb807713aa03aa03bca79001201a403c80a306ee02742e48509021a1cf411183e3080224342c883ef10960fec0a3899f00ee164448686850e7a19fc097895d0f5a1b240bb867080ef2fbc03b830d0682077c236409d8b921424086841313e61cf453e80f709a61e94279822308562cdc486809d0d82051c26c899f021619fc4b640eb8e36212c221407980f2147403c806914f20244190407981d601a453c868500121d7c07985c9135a01e451e89dd13aa28ec44b833b12de1b9436f853e80f301e453c8069000e03cc075875f01123abc24384b11b8636bc67d8c0d0b3629e425d81ad00d2001c0a48621081617342e985d1194e002439185e51a4a)))) (q (q (ReplayFast.packedGroup 6 0x38fc7018a7d001229ec693837f172a30841b7862b0af60c8c0278e8f078e02c453f804f120e0f1c7018daf181a166c67280a900f205242918d27172a29ec1bf857b194e0dbc6108a79014633bc71f8a0100121a341648a23021213ec757803710ba36dc08f805b192600d404740b19c2e0cd401385d70032030c757800d1cfe097c3ba8037023d023e7478e031b5e30342cd838b0152052429185cd172a18ac191857b1842329c53f8a7d14f239fc0a58e0b17ba05ec3e5802e809f29ec1de804f072501e653c80790e7a29fc50080090d1a297c284802b078a02c453c4079878a30342cd8ce5071602a453f8a791402380c53e8daf14f6349c1bf829d153630842bd80970a4633bc5ca862b064603ac48380ed0fa2297c40f880107ee01e453d837f054901e670b8335060a236c2eb845b00f207fc3ba847b023e324c047405b8b5e1d3c3a286cd00b503b653c80a281d729ec02786d4819f3034610857b0969024670b856880f33a3c1e38078805311dc3c080650e3e07fa008c3bd064a0e4a004c011001229fc0148a7914fa27fc47287a50992134c06684590ce500a60048a7f002202e40148907144a29e439e8283147a11642e483270ba20cec3db876d0832024a040c5c90e3628942848907021a212c00f8371088501e67578e3f14be0a5a014c081002200a4184809114f2002453f84590ba2280434e85911186033c18488cd00f1033e48089ad0a8e092c2b0807f0572050c43e80050f6e0bc40a3407986f201e2041c0bd05a5020604e80298022002453f850914f211642e8808111ca036c098889b01d600a2040c0911c2e0cd40678dc31b5e30342cd8083192607f4310819d184215ec0648ac90b9a12c42e98e030646175c0088a79000e329c38d8a951c7e002453f8907144a0a0c2e489ad090e1c8c6928b9501321dd44e0821b19ca01a402a8a09010216242c280ff02f61f2c0718adc81d7050c43e81e481c7136438140cf802229e40048a7f0a121c6c50083bd021a0dcc1c9884b121a2a6c36040b993f6266c3a340b78c96268c23b83b2812300440048a7f012229e2006c00d104502c6500810d120e2a6c42586c0813b0c3c1de8078810700440048a7f071e29e44ce847b0e3604843d0829f11d602c416340819d5e093a03cc2d3072602dc05d89ec8023004453c407789420a82034cc0d00d101c61e3814080d315ec01b4011802200244838a7e80a70d8443e868b112e1b9436f880d0c3608e45128295092a202c0b584770aea12b447c85570cd6113a01ac00d0dee0cbc46388a4802300d418a801114f600d405181f7001a084a01ace1700220f1c71f8d2714f600246d78c0d0b3612c401a88e511d629f47018335109e30842bd8eaf021a370c051807100d2329c0a4841706de1884564819d0b9a2e542e9809906460f2c3ba82c7018603040298e8f0282282402a8ce5006d01c60518011074e370c7578c2114fa0cd47018e17078e38fc69380091b5e30342cd8cfb097606b414e85d30646175c0388a7b014600441d384b910320cc446381bd02ae0d22038c149082e18845648beb172a20d402a877514120504747888080d329ec1d384b91032041c3fb4053844e03f201ac01114f6002453f80a3135a00d41d384b900a6142c06180c1109603f400f405381da15ec61080110962002453f8d271b5e30342cd87f7004e246c6538149082e370c672836f0c4200dc09c85231b6e01542e98b950c621b6c2c786430d163abc24a89ad1c2e29fc50083c71c7e014c74781411412134c16f8b3304aa11142388721113600142a6811680a7028c1928818808b29f444d8648806b028c00883a714f600d406180c1155100d675780a300220e9c6938daf19f630342cd84bb035a0a740048a7f0d1612c470b8a01078e38fc013891b1b8633942e980a90416102c5f58b951b6e015454986db0b1e190c01a8e8f064a0e5201ac141141204c40d28533166624a443e81d6803f17245128bf5003e257200eca7d0e1e1922008c011003a002453f80ed006a01143c382fd120e0c54408850b00a5011601a8315003a169201ac01101da15ec6108e3f1cfe349c0048a7f1b5e30342cd8eaf00e23a3c1e3890700ee370c25880350a1601a4653814904c60dbc3108ac9033a17345ca85d315260e040228ce5006d00d603b84b11b8601c4757801101da15ec6108e3f1a4e00246d78c0d0b361fdc653814904c633941b78621159204e401b8b95006901de0048a7f00e20434013850b109600ba038c00914fe01c4004878714fd01c6483801101da29ec00e8495001229fc50080710a16030c06080770ae6040c3aa874b0ea6070c3b880e307a623ec59080790d4d01de00e85a50962370c6d78c0d0b36004439881490c4206740768263159217342e98d27172a2a4c1c08ca706de308471f8009014616946d78dc315260f1c7578e170af629fc5008e7f1a4e303467280371b6e0154321858f134a2704117818703f605bc24f8ea7043a3a0c504833f00ed01e65ec8a1e80e300742d283c7002203b42588dc31d5e385c2bd8c211c7e39fc693800914fe36bc606859b0fee246c653814904c633941b78621159204e401b8b950ba636dc02a8a930db6163c3218201138208bc0c381fb02de127c753821d1d06282426982df02ea0fdc02487e4806b36dc03185d31526) (q (ReplayFast.packedGroup 6 0x177402a8e3f0031009e25083c7055d009653d8b4b004a3abc6d780051b86349c53c800914f600040c68c0d0b363394054840b172a2a4c64881fd0bba36dc02a858f09620e2c14e85d30702190c53a8e17097633ec06783c103262aac53e8e0306ce03fc19a8e0b1d1e30542c385851c7e086c4d1858909423a1413385f71d260972012c00914f200140008027014a277c1ee80250f4a1a243a187e50c260842012ca7b1696009453c8001004e277c32480051a4e002453d818d181a166c67280a908162e547018099002e0cd47578e170962370c6d7838b053a174c549838107fe2fac3a180551cfe382c70f82371c7e0f42012ca7b16960024000868d1186009c75789dd18421d0c1b381931c7e0092013ca79023a29ec5a58a7d000a349c53c800914f600040c68c0d0b363394054840b172a380c04c80171c2e12c46e18daf07160a742e98a9307020cd42eb8027192207f42ee80551c1608dc10d8e1f14ea0f7425d8cfb019e064c55580ff0b0a38fc0b185891d0a08d475787311d1e054a013ca7d000a349c53c800914f600040c68c0d0b363394054840b172a380c04c8017066a385c2588dc31b5e0e2c14e85d315260e0471f8b4b138230841ff827d17d601547058e1f1d5e1d0c73f890707a20d9c0c9802594fa00146938a79001229ec000818d181a166c67280a908162e547018099002e270470b800f00aa28242588dc31b5e0e2c14e85d315260e0419a85d704360f1c1048c93097633ec73f8e83046a068404880ff15560a6c25a819f0092118a000c005062a29e40008025078229d2012ca7b004a02f418482d2804b00142588dc31a4e36bc606859b19ca0e2c14e85d3015200041768c9303fa148c5ca8a93070233bc53c8c21152a01a453f89070f4a26b475788e5004a1724512801f06ae38fc23b806312460a7a012ca0311ca04c4440899f15de0e9c23887a50bf62b4443e800d00dd00464e0821b1d5e01c417d8e8f092639fa000ca7b00020c240414001854a29ec00083090105000653e83351c2e00147018d27181a166c0008c9303fa18842bd8c21152a117c5648b9501321dd42588dc31b5e067414e85d30646175c53a8a791d5e004473f83c719ca18140348e8f00aa382c11b821b00ee38fc504401194fa0cd470b80051c06349c606859b03fa18842bd8c21152a117c5648b9501321dd42588dc31b5e067414e85d30646175c53c820119ca01a402a8e0b046e0bec71f8a08801b1dac26f8aff0596116a000ca7b00020c240414001801229ec006818914fe29e4346874f08f616bc4ce8a01090a131c008829f11d60b1c292851f0316231c1c488c900021d1451c862f068d00463d08010802b137c00a400d94fe16ec4d6876b000a014c53c4005801a29e400283c114e90016002800d14f20094066873d09a62394004868d0a122cdc509823e800b00a40ec8daf001200a40068a79004a1424377800f1b6e009c6928c0d0b36001c0a4862119ca148c5ca8631033a0a7431586db09a6239439e8b370d1a13e41bb8e8f060a0b647578e3f1c2e39fc50983c7088e2b041d98005013627544ee8aa1101d001615e83b51c02001413d886d00ce207a014c025001a29e453f8a03019a116444d8546804f009400481bb004d00960048a7b004a062401483a70972231c4524029860a29ec0048025001a29e40c68a7f09a62394169850b0fda1c040174025804a29ec0068a7900121a3430c8a7f120e02ba012c00d11ca29e40128bad0a16212a012cd2714f230342cd8a7b001200a467280a908162e5400680251502157c0078daf1b6e18c467d84bb035a0a7431586db19260f1c2698a130d1a18cc73f8eaf0b923a3c70b83b31c7e03d43b580cf02e22aac1cd4029801a29e40128a7b14fe0c1426988e5006a116c380802e804b29ec3f68026803329f400b83cb1c06382c11b821b1c2e387c19a8a09053239fc07083c71d1e0a4a008c79b00b500360068a7514f2009453d873d00121a3428483cc801b00940088a7b001a00241bb80190322142453c873d0d1a1d7c51785c900520c3c5068375152e02fc1a184c70ca21f2459b863308a500a62e48a2f0ebe2c2c01882210706114a00ccbbd14f100367578a79004a29ec39e8d250022380c53e80090d1a36bc606859b1c2e001c19a81490c42067414e802b062e38fc3548377021a142c00c80bb087e3a3c1f9800d01d2194473f8717078e1d7c2e4810f172a0224014800f0c561f9408f832311ae0af2015c0251a4a36bc606859b14f229ec00381490c42067414e8eaf0e7a00447018a7d00121a34131871b0a120f34564800f172a04340ec862b023e212c73f8323002e0f2c1008e3f06ee27041a683dd09aa235a012c0250022002453c818d177900960088009032a065c53e83911cfe004453e8009066a385c6d78c0d0b3633941c58a79031a02a420585cd032a065c7018e3f175a03d418286450186231c1ff82d9172a2fac195862b023e00941918017081a0f6c2eb820113823abc1a640179c2e0cd43ba4011806e004453f8a790101004653c80090d1a29fc50080370e7a142401580b9077a0c1403e802711b629ac00c8a3d002202741c989ed121a005c4258a9b045220e431c83d5028e262c4c78817108e0ab201bcdaf181a166c672838b015201e40a485230b9a33bc53c80a3194e) (ReplayFast.packedGroup 6 0x8a030ca790d26018203cc5b108ba0db203bcea702e501c6753848080df36e431840699d5e05a2032ceaf030d018e1c081e680b717540f340558646079a029c3810bad013e0648ac880932dfc564403f921a0e52004c00914f5006600c8a78806f081c1344035827209a2018c339081a11a42a1402f99ca303464981fd19de01a453c402b80da2d32014c73d14fa134c2a4843d09ba1832013c00111ca12da004c50900021d94129800914e9009606081b0801f025c0a4400987562202002c00105c20e8c0628b228003001418a8a79014600243468a79000200940188a7d00121a3453c80050002001c0158025004e00a46d78dc3181a166c0a486e315261cf40a6800f1b6e01542c784b10c4206742a985cd0c560e0432185ad159625ec19b8e7f040238fc4e0802f1d5e0d32018ca13088d00be01683390f92287a014c5ad0ba21cf450080d1007e02945ef4027800a00240158001004a29e400381af001e01546d78c0d0b36052437184b10c4206742a985cd0c56370c54983810c8636dc320868d0ebe1c1c5188e1701b629f47018e0b1c3e03e419b80db14fa0cd470b80271d5e0712013c68d0ebe1c1c19c84550f11009653c802f14fa134c00284b11b8630342cd8001000e0524310819d1b5e00240158029031a349414e85d319ca148c1758a9307022b2c012873d0d1a284c0138e8f06720e4c1bc85090eca1254390872d10c100be00284b11b8630342cd8a790002001c0a48621033a36bc004802b00520634692829d0ba6339429182eb15260e040128a8d1cfe0f1c70b83350bae36bc6e18a93031a1cf4258868d003238fc28489a5021e3abc0078db700aa0a242c78e8f138200b419c8369042a1f2419f86c08053385c0028c0d14f200040038149001200ac2cd86210e2e0bac0148e01013229f44d6875f0b922394269803107661dd40178e8f0962370c6d7819d0b9a174c5498381004a0f1c1768e3f001e015475783e8806329e4000873d041d00be53c8001001200ac0148a7d0e7a1a3450984bd142600b419f874306d21b02014c0291d1e385c00284b11b8636bc606859b14f2000400381490c42067438b85cd0ba6002401582eb15260e0419a85d70b92009439e868d078e00bc53c8001000a002439e868d0376006411c8030805f349471f8ce519de2fac6db80550b1e270410d8eaf0512085473f84d314260cdc21e8a31124e247c1ab40299c2e00142588dc31b5e30342cd8a790002001c0a48621033a1c5c2e685d3001200ac1758a9307020cd42eb80250e7a1a3420683111cfe00b419c854f080a339400c8cef00521a3439e8019047206ec01840299a4a2fac6db80550b1e080471f89c11d5e085447284d30abe09fc284801b166e0c2c1cc4025805600140008a79014a1424004873d004a2b644ea89cb005e00ac00480010a12063401a804f009100960008509001229e400389ad0ba21cf4346875f0b92289401b802b00120f6c0128028806f00dc263854500ca0b3a017c0090d1a29e4000873d135a0adc2e586d3098e1c82013ca7d09a61a3439e843d022a385c70080551c16387c6d78dc3152636dc2c7809903ce29f44728e3f1d5e0dac4e08e7f043602dc013402994f2001400080090d1a1cf41ee85090f860b044ea89dd13be021a012c009000206ec53c8029004900ae53f8a790002001c015804d0f0e26b407c8765092a1acc203802f0e7a0c943e48410805f241c00f402b94f200040038a7f005600bc1d3803500a61f5459d850900b5014e000850900a5016e0008a790e7a002434684f9147628f400289ad0ba202d424a85b70cee131c2a283f70af215dc3d8838d104e25c44e9854c80a700ac00289ad14f2000439e80090d1a1c6c3cb82c1105e1a5c3db8575012619c201ac3a7064a0e52017c03514fe00ac4d68009009e00bc0298035000214240244053834e06a45ad8326809f29e400082b7120e02e439e80090d1a1f5443e85090cea131c51e87dd0a8a0f241a587e30fc214f2024c41d14f2000400289ad0e7a1c6c3b2849505821a5c099857509da02541be403594f200140008a7f0ba2092c3af80090d1a1724512808b006900de4d6823b037e05fa01aca7f144a17244d68a01120e0adc2a3807f0eda21f40e4402b94f20004003802b0e460a0a018c9ad0a120b4c47d8309055a0fdc24a855a805f000453c871b107500ae2e4875f135a26fa014c75f08b20b4c43e84e50add009653c80010e7a00243468881133e006416386ba8003000453d8b4b0549006626688a0800329e40148a750782349c53c800914f600040c68c0d0b363394054840b172a00142588dc31b5e0e2c14e85d315260e040148c9103fa177402a8db70c8200947578e3f003100a60048a790d1a00a445a80010e86349c53c800914f600040c68c0d0b363394054840b172a00142588dc31b5e0e2c14e85d315260e0401482ed001e190c73f80551b6e163c1008eaf004a38fc5a589c1001a0d3419f8369005a21aa014c0010e8600142588dc31a4e36bc606859b14f600240008ce507160a742e98a79031a02a42058b9515260e0470180991d5e00940148e17000a12c46e18d271b5e30342cd8a7b00120004672838b053a174c53c818d0152102c5ca8a93070229f419a85d71c0602643ba8e7f04023abc0128367069a38fc4e040298292))) (q (q (ReplayFast.packedGroup 6 0x1cbc07140078412009a002c005001229fc53c8001000e2e4c002400794f616e439e8693019a0072002ca79000a29ec0038001001229fc1d586930e7a1e5c05a85ef11360e5c030850909a6004c17082d90a8a003c1fb401394f2002453f8a0309a62394041400f8f621a92002c00914fe29e43458a25000a00043858a0307562ae41cb8883004a00fc27d8859001e233c19888c7165e004c0c2844500a1004e53c800700020d541a9803d11e6006a007c00914fe289453c868b1406000401f84fb10b238fc269843b1d1e30342cd8ce5071602a4610857b001e148c0038d27172a00dc42089c507ee324c03a84e900420b8443680c5031600540094021878e39fc0048a7f000200fc53c8a0309a6385c7008835006a01544d288e50f4a16840ba85f30eaa019402181fb02de01c455789c10eea38ac1628145009e0082009c3af16090016653836f092a26b4606859b19ca02a4610857b001e148c0048a7f006229e450184d300020eac70b803f144a12ec345876b0046064c24385c91c7e193c649872300ea220c69382711d1e2fd421d8139005e001456e8667028e0fdc52480131c0205ec47e806d00de2db4031804f00520c1436c845b07e9014653c84d30b2d00a6700808f1c3e07cc4e085df005212842fb806503f605bc1e38070809f095c4728be6806b370c54987d3106a016c4d285f300ca07ec0b78071155e01ac4e04031801229fc53c8001075600fc05540299c02023c70f8050804f01940388276804b00041d586b48013000400489f714fa1b64473830508b629e4269802514f61cf459b8029121a0cb41c2802703d500a653c8009004a29ec03e4025800227dc3548a7d0182030c1f9802509ce29d2012ca4f000100260148009000e29e2004ca7b001200040128343068a231c0d884e714f900966938c0d0b3629ec5bb857b1842003c3108ce50a462e5401a8a79004a00246e188dd00ce33ec25d8741142e304c0298030804b00a4012800714f1009601289e1001227140448a7c8017074c005402b80f2074a014c193001329d40008ab9004a002453c8007005229ec0008343068a231c0d8804e805329ec53c8a750002277c4e58a7317e606c416a8a7d11d6134c0d14009800229d402b8025001230342cd8c9303fa18846728523005234945ca803514f21cf42848ca709d626b46e18e3f1c2e15ec3b2849500fa24341a1834506720cb45cb8e8f1cfe308421883c7005e304c0158053134a17cc03481fb02b201c455789c1002e02040bd884115b900ae6498c0d194e13ac01783c7092a166c0fe862119ca148c5ca8035135a29e46e18a7d1c02134c509842901a601544d285f300d207ec0ac8071155e27043ba83b3051a2394015407d8e7a000434289690f2d00a63918486801329e439e8509135a1a4c4ee89d5014a277c4e5807d00521d9424a85b70012131c21e854901ce18dc20186ed11f615c42a04029800214242dc802880fb272c4ef80010a1226b45bb80c70e461c5452b8bf3084a0f7424a807c80af30342cd8c9303fa18846728523194e13ac53a8dc3000238fc70b8a7b1a4e2ddc01a8b95184215ec0178057000229ec5bb849514ea26b453c8025014a27844ef89cb14ae2fcc1ee81b1123629f45d3809c80af220c2e18bf31d1e39fc0d882d305aa0f1c04a4025804a015c0038a7880af009402b876514f202b42848b9080af0004012850914f226b424a8057018e0b840cd82d9169223ec3db825080af009453c873d0002015c3b2850906860d145cb8495086229f4509869914f229f426984950e7a26b428488c711762cbc39788c9010e03740a387190125015e39e80010a121a144b487650e65009653d8097004a0354354402580ae29ec606859b00022ddc610857b001e18846938dc3011a06c401280c307e629e46728523006a2e54045808d0112015a045c8dd19f612ec3a08a171826014c018c001004a06c406183f300623a3c71f83c709ce380c41a8017138639fc0254089800229ec01281b101860fcc53c85af0e9e2ddc170818b0a161f941d7868b0112022a046c05700cf139c53e4057812e29ec0008a7500ce10d435480570119019e0008a7514f6019c5f981b080cf025c0278a7d013629d453d800114e62fcc0338b2f08d5013e70b8c0d0b36000453d8b77184215ec0078621033a324c0278d27172a00dc7008a75152a0244274883500aa0e747478e3f078e29cc3928bf30b860f0c16a87cd1cfe012c17382c30ee9025e0c9809680d71dd40da8e2b1c5a0b1470f88d900d5027653e84d314f600045f9876b085201f204bc00114f629d404b8bf30d51025e6938c0d0b36000453d8b77184215ec00786211926013c5ca8a75078e329c1b7819d1c7e385c6e18037012e29e453a8a7b00022fcc53981b105aa29f4475809b0e9a019a04bc8830b862fcc7478e7f03620b4c16a8ce5005e0256700830705ce034c02a804b0eea06d471582bf1c3e05f40bd808e80a7385c19a805280a33804028409381ca194a029c4b100a502066e18b71010102463e88ce50195022e3458a01048a25aa044c00109ce085c242405181160144044408f9b860d3a045ce0114fa268c3ca80899b8606ca043c7b1013d020e0888b00810312c421c407d94fa134c597891b166e16a2025c9c1043617cc03481fb155e01c40ac40238096) (ReplayFast.packedGroup 5 0x1eca003c0b3000e0c241694007814602cc0e5824d002229f450987a50026000c007851d0146004400380b3124a38fc6d78ca7184216c40058e171d1e0f1c73f8dc30976349c239829d0019006634687191739004605982e505a9001e059800706120b4a003c003001e147434589ad144a172c4838a011d1e0f1c73f85c9014602cc0e5824d1b8612ec6538c210326121c011801f0b6200ac6498a4915ba057c0058be300920a2c6d785cd1c7e174c0088a7d0f4a04743918d2708e6078c5ca8cfb06c22a4c5ae8a17000e0f7404d81cf0fca10da008c0b30031003e2e480a30166072c126800f0166004418482d2802302cc00c80a30166072c12688830021003e53f8339005a26b424a858b0aa215fc346818d04a2136c4a68963076e287c0078c1c80330b9416a401780b2013424a8425080e1c2441f4015892a26b410c8ba316a9004e0018a7d016a12544d680b30afe0b54169825105ea1edc2178a1d0dd61594265807f0de50046001849514fa1e9450180b311020b544cf80110b5a1c44496890d01de037c3c7401185ea125453e87a5140602cc008885910b60b4c00988fb0fae10bc106401185ea29f43d28a0317ae0a3c2658010802717ec568814280231f5c01d887c801b000c653802b1c0229fc6938cfb081600345ca86b90fa6047c315801100b6012a008ce01023e1f4c7008a7d0eea06d417483b2800f36bc6e184b10fa6001a006c5b11a4e0032007c76b02f1003650b85dd03c60032003ce170872018c00389c1002e06d47008b6a801b16c46538a75192213c45f18b5c800f26940064003924a339401c8a7f0d1612ec0078e0114fa00cc6938daf000638fc0078a7d1b5e00cc059804719ca00e453f84bb1c02349c0098e7f002221542ce8e17102a017c53a8c931b8621c4508881b033212c46108cfb03da02a41c580d910121d045ca8037142e02643e9805516d2269470f81b51382001c4404011801e1922001ce8f138e130c5128907078e385c53a8c931c7e20544388a110332370c6108cfb01520e2c258842301b220243a08b95006e285c04c87d300aa2da470f81b51382004410d800d134639fc03d8002800f0ea41d082c3070e001a009c00f14fa124c1768a74801f02cc17282d4801b2abc117800e801317440224005800a29d40048a7f071e001453a800d001229fc00082e10c0e06c40c5850b075e00044838a790d1628943a78a010f1216bc00c844d09b21ec41d2857c801f01c403b805c801b001453a8a79078229f2003c9a304e6001a002c5c9135a002453f8a790d1628940028a7d0002241c500878905c206c42dc82d90a161dac00688fb1646)) (q (ReplayFast.packedGroup 4 0x1424a87d5001629ec3b288650ce22312001c00b14f6000c3fe800d0006002c53d85ed001e0022001c9ad002600140058a7b00221d9424a8001080e000c1a183450d6e02d400a857e80070044009800f14fa000400184ab000a002c53d8765092a101c00788fb0d7e094441880730472144c2f080fb0ce228740508b7a8027002c53d8685001629ec39e800b14f6004400280b5135a1d9424a800f14fa004c00088fb0955004e00a86b30ab1000e001800b14f61ab406b845508cd004600080a715a9003e00082e5135a049400788fb05b1003e0058a7b000a123c05a849504a21edc28040038d0a00040018a7a801b1cdc005c003000100260048a7e800b00140004007800229e2002c003006629ea000c001000a0c52000c00103ee0012000c9f70001000e40a80a3001629fc3a180070006028c05981cb049a26b424a85c90c9e03bc203800d01660b9416a400d94fa191c50987a5121a28d43f2400b8006064c05180b30396093400389ad092a1b8424380190b92193c2038161144a1e1c04283a7002e1c24020853703060902003c0070146002c05180070006064c0088a7d0b9202cc0e5824d135a12543278487004600340518007074e2202006ca2501460e9c4d680b310320d2401f8bf50156199c391813d08e60d4400d400b94fe) (ReplayFast.packedGroup 0 0x14f2000400388148003003c0088003000212ac47d86490fae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00400a00000808000a000000004000800088404000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00400a00000808000a000000004000800088404000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00400a00000808000a000000004000800088404000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 74, 82, 87, 91, 107, 122, 157, 159, 175, 183, 205, 207, 218, 229, 231, 234] 0x4a00400a00000808000a000000004000800088404000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
