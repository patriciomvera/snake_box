import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x144e82286)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c437851) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2b5)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1626bd578)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x101147) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14785e)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xe615429813) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842e851) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a625c49883) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1518f2)) (leaf 0x1762dc59893)) (.fork (leaf 0xf21642b855) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2022043e841) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 50 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x149e8c288)) (leaf 0x1762bc568ab)) (.fork (leaf 0xe214426849) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3a4728a5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x14e86c)) (leaf 0x1822c457891)) (.fork (leaf 0x1ae17c2b853) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c64859)) (.fork (leaf 0x10317b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e31c61847)) (.fork (leaf 0xf61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15b6af292)) (leaf 0x1622bc5588f)) (.fork (leaf 0xea1742c855) (leaf 0x6a054))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1cc33857) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde1a433863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x181efc2a8)) (leaf 0x17a2d452895)) (.fork (leaf 0x1b61742d84b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 48 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 59 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x144858)) (leaf 0x1ce2bc53827)) (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc21742681d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x165ec4586)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee17c2c857) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e324638c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1566a5290)) (leaf 0x17a2b45288d)) (.fork (leaf 0xe616c29813) (leaf 0x5))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d42a835) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa25449815) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17aeee2a4)) (leaf 0x3643c85d0b61682cc51032)) (.fork (leaf 0xf21642b819) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1b634c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f821) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 47 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 57 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 121, 25] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14d69328a)) (leaf 0x1d62b45588b)) (.fork (leaf 0xae15429843) (leaf 0x110a1f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe15c2781f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x16fed829e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b232463889)) (.fork (leaf 0xf61ac2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4781f) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15eeb656a)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1aa1742a845) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x202304588a1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23a4728a9)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1887092ac)) (leaf 0x17e2dc59837)) (.fork (leaf 0xf616c2984b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x19626c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3446684d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 49 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x145e84286)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2bd)) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15e2444788b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x164ec2298)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b853) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1b435863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x153ea028e)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe615c29843) (leaf 0x2023e460881))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439835) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1776e75cc)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642b819) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1be36c698cb)) (.fork (leaf 0x20220438841) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 42 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 51 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 46 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14c69128a)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe214426811) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc29833) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da394628a5)) (.fork (leaf 0x16224447889) (leaf 0x118629450))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16ced229c)) (leaf 0x1e22c457831)) (.fork (leaf 0x1ae15c29817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23646a859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61ec35863) (leaf 0x121892))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15deb4566)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1aa1642a845) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba35462895)) (.fork (leaf 0xee19c2b837) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1d239c54869)) (.fork (leaf 0x16e27c4b893) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1857032aa)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xf617c2d84b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 44 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x148e8a288)) (leaf 0x1d22a452889)) (.fork (leaf 0xe214427849) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61d439863) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x168eca29a)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1642b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x120810))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1498e2)) (leaf 0x1da2f45682d)) (.fork (leaf 0xaa14c22815) (leaf 0x4e01c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10f195) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e6f52a6)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b21642a849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14e29451883) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 43 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 58 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f69728c)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xb615429843) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x12e25449883) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x172ede2a0)) (leaf 0x1762d459833)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2022043f879) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1616bb574)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1aa1d42a815) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac658ab)) (.fork (leaf 0x114197) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x18bf102ae)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3746684d)) (.fork (leaf 0x10716f) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x10e1a5) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 45 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 50 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x145683286)) (leaf 0x1ce2bc548a7)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c436869) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2b9)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x11718d) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x14c8e8)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ca354628c3)) (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10c147) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x152e9e28e)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xe616c2b853) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439835) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10f1bd)) (.fork (leaf 0x1021842c821) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a626c49883) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x176ee65ca)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b633c668cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x123816))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 42 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 46 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14585a)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xc214426811) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc31853) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2781f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12223c46889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x16bed029c)) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae15c29847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10817b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3946686d)) (.fork (leaf 0x13e26c4781f) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15d6b3294)) (leaf 0x1622bc5388f)) (.fork (leaf 0xea1642a845) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc2b837) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1558fa)) (leaf 0x17a2d452835)) (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 53 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 49 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x148689288)) (leaf 0x1d22a453889)) (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61d439853) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x17a2ec5983b)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023846f8dd)) (.fork (leaf 0x19e27c4788b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1686c929a)) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3583b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1576a7290)) (leaf 0x17a2b45282d)) (.fork (leaf 0xba15429815) (leaf 0x7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1538f6)) (leaf 0x1141b3)) (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10e1a1) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 43 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 47 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14685c)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xae15429813) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1101d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a22c448889) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x150870)) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1101d9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x160eba296)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x1aa1d42a845) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19631461883)) (.fork (leaf 0x1ce19c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239454869)) (.fork (leaf 0x10d197) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x15787e)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1181dd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x19a3144684d)) (.fork (leaf 0x10416f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 50 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x146685286)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x63e)) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a84d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1656c3584)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c29817) (leaf 0x420740c815))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4d893) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x148860)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1a61cc2b853) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1aa2644a893) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1528f4)) (leaf 0x1762cc49833)) (.fork (leaf 0xf21642b849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1be36c6585b)) (.fork (leaf 0x12622c41803) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 42 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(finish h)⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 51 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14ce9228a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1a214426811) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c234467891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x118e2a452))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x14f8ee)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15e6b5568)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1aa1d42c855) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0x11d88a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x15687c)) (leaf 0x1722dc59837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623c45883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3446688d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 44 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14968b288)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe214427811) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61dc39863) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1696cb29a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1b235c6a899)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x15a6ad292)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1d42a853) (leaf 0x5d03a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x103163) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x117195) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1548f8)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1b617c2e85b) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19224444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16629451883) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 43 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(inc h 48 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15069928c)) (leaf 0x1d62bc5588b)) (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3a473867)) (.fork (leaf 0x16625449883) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x173ee02a0)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b855) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1be3746d85b)) (.fork (leaf 0x2022043f841) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x161ebc576)) (leaf 0x15e29c4782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15222414809))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21c434867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2344580d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1131a5) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 45 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 50 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x144e82502)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c437831) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2b7)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742d855) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x11518d) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14c868)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x105147) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1478de)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xb615c29843) (leaf 0x2023f460881))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10e1bd)) (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3a473867)) (.fork (leaf 0x16626c49883) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x176ee62a2)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xb215c2a819) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043c871) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 42 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x149e8c516)) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39853) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10d18f) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x14e8ec)) (leaf 0x1822c457831)) (.fork (leaf 0xae14c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1b235c4c859)) (.fork (leaf 0x104a07) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14a864)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xba1642a815) (leaf 0x79072))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1a433863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x15587a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 43 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1448d8)) (leaf 0x1622a453889)) (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61d439863) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x116a2b)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x14d86a)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe1642b817) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc3585b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61b435863) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x156ea6290)) (leaf 0x1da2f4568a5)) (.fork (leaf 0xb215429845) (leaf 0x85))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31823) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x153876)) (leaf 0x10d1b3)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14d693524)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe615c2a853) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3a03c0700d119c33064050)) (.fork (leaf 0x1e61cc29833) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a228448889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1706d929e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021fc2f83f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14b866)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xea15422815) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1d239464869)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x188f0a2ac)) (leaf 0x16e2cc53837)) (.fork (leaf 0xb614c2581b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1962ac45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba3346284d)) (.fork (leaf 0x10116f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 44 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 104 [103, 102, 100, 112, 120, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x145e84506)) (leaf 0x1ce2bc538a3)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2bf)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1656c3298)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb215c29847) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1546a128e)) (leaf 0x17a2c45688d)) (.fork (leaf 0xe615c29813) (leaf 0x2023c470881))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xb5563234))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x152874)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c857) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x20220430841) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 42 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 51 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x14c691520)) (leaf 0x1762b45588b)) (.fork (leaf 0x1a21c42884d) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61ec39853) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224447889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14f86e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae17c2b817) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3d86f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1131c7)) (.fork (leaf 0xd618c2582b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15e6b5294)) (leaf 0x1622bc4782f)) (.fork (leaf 0xea1642a815) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x185703604)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b617c2d84b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 44 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 60 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x148e8a512)) (leaf 0x1d22c454889)) (.fork (leaf 0xc214427811) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61d439853) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x168eca592)) (leaf 0x1822c4578a9)) (.fork (leaf 0xee1642b817) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x159eac292)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa15429845) (leaf 0x4f01e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x101163) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x115195) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x154878)) (leaf 0x16a2cc52835)) (.fork (leaf 0xf21642a819) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15224444809) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 43 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 48 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14fe9828c)) (leaf 0x1762bc5582b)) (.fork (leaf 0xe616c2a853) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1be17c2781f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13625449883) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1736df2a0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be3746d89b)) (.fork (leaf 0x2022043f861) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x161ebc296)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x18c7112ae)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1da3344684d)) (.fork (leaf 0x108a0f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f1a5) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 45 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x145683504)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c436851) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2bb)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2444788b) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1646c1298)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ca31461845)) (.fork (leaf 0x102169) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15369f28e)) (leaf 0x1da2b45582d)) (.fork (leaf 0xb615c29813) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1141bd)) (.fork (leaf 0x10218428821) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1776e72a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642b849) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2022043c841) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x114a27)) (.fork (leaf 0x14227c4c821) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 42 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 51 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 46 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14be9028a)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a21842884d) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x102131) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14224447889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x16c6d129c)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a86d) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc3582b) (leaf 0x121812))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15deb4294)) (leaf 0x1de2fc588af)) (.fork (leaf 0xb215422815) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x118a2f)) (.fork (leaf 0xde19c31827) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x184f022aa)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1b617c2d853) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13623445883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3346584d)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 44 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x148689510)) (leaf 0x1622a452889)) (.fork (leaf 0xc214427849) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e23c4580f) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1686c9590)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x157ea8290)) (leaf 0x1da2f45688d)) (.fork (leaf 0xea15429845) (leaf 0x87))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17def42a6)) (leaf 0x17a2d459835)) (.fork (leaf 0xc21642a819) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1101a1) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 43 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 52 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 47 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 58 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1468dc)) (leaf 0x1762bc5588b)) (.fork (leaf 0x1a615c2a853) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x340580a012223846010) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1508f0)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1181d9)) (.fork (leaf 0x2022043f87d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x122894))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1616bb296)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e42c839) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a631461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de3b4758cb)) (.fork (leaf 0x110197) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1578fe)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b616c2981b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2444688b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3746688d)) (.fork (leaf 0x10616f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x146685508)) (leaf 0x1ce2dc578a7)) (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1d439863) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742a81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x165ec4298)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1642b853) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ca35462845)) (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4d893) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1488e0)) (leaf 0x1da2c45682d)) (.fork (leaf 0xe616c29843) (leaf 0x20238460881))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a6ed2a4)) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1b21642b849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1b634c6589b)) (.fork (leaf 0x14622c41803) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844f821) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 42 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 51 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 57 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14ce92522)) (leaf 0x1762b45582b)) (.fork (leaf 0xb615c2a853) (leaf 0x10ea1b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e234467851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16f6d729e)) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15eeb6294)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1aa1642a815) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3746a855)) (.fork (leaf 0x106a0b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1568fc)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b617c2d81b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15626c45883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3446684d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca29451825) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 44 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14968b514)) (leaf 0x15e2b4558a3)) (.fork (leaf 0xc214426849) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d857) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1696cb594)) (leaf 0x1622bc54831)) (.fork (leaf 0xbe15c29817) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b235c6a859)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15aeae292)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x1aa15429815) (leaf 0x6704e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39837) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x105163) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1816fb2a8)) (leaf 0x17a2e45a835)) (.fork (leaf 0x1b61742d853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15226444809) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e634c59873)) (.fork (leaf 0x16629c51883) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 43 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 59 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x150e9a28c)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe615429843) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842f859) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16625c49883) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x151872)) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c2a849) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x2022043e871) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de39c678af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1626bd296)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2b3)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1161a5) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 45 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11241a94529942e317a21ec35b079110e621e843906a5149662c8515010603f228fcc590a2a024407e443f888210fc1a94451946e1142287c40d08260d9a285d0fd22190f161e28f568a070f147aa44fd878a3d4a27bc3c51ea1046608c8e6c89df046473544eb823239a2273c1191ccd138608c8e6487530ea472f44df8752397226dc3a91cb513661d48e5889af0ea472b43ad875a3902256c3ad1c7d12ae1d68e3c89530eb471d44a7875a38e2252c3eb1bbd128e1f58ddc893f0fac6ed449d87d6376224dc3c11b790f5e1eb8dac89330f5c6d543e187c2367a1f9c3e11b390eee6c783f30776360224bc3f31af9125662b89a88923314c3fb447998ae1dca238cc530ead11be62986fe86ff31541bf436198a20d820c1cc550305119e60c89a5169d117e62d80a508b314c40944453949a114657e8ad6889f1e54498442b888e0d4a213c5e30817201444543fb98be175c1bc83fe87ef1f243e58c6e87df04b462d43e39ed63db41bdc9a706f6317a1e2cf4b00023d321e1cc5b0252011c09743bd810601ea1dcc3c900c20f421d6ce35070e38da1d4ce53102239521cace43195a39120d6ce6f035a39c208cce610716398a085ce090216382a005c00b1c363824705839500160fa41f58e1b0232373c6ef8df1001638746fc8e02872b378c6528de48233382c7048dc51932371a005c3f702320fac6f083e91ba60f8c6e183d71b660eb41d483b9077a0f0c1ca800b221644246a1400b801635421cac3951abd0f0e1e18d68877b0ef46bb43b98772361a1d4c3a91b2d0eb61e28da482330fac1f483c107ae0f846fa8df71bc637946ef8dcf1ba237146e38dbf1b5a367c08c83bb075a35fc6c08d7b1ade089c6b641199b1e36246c5811907dd0fde6fc8e0687e70fcc6b583811ad90fce1d68d6e87df1e8c62d43eb9baa0e246eb43e987820f8c6e043c187d20fac1e083bb075a36446c98d8b1afe36046bd8d6f044a35b21f5c3e11b410fa61eb8dae87c70f8c1f083c51b450f8e1eb8db087c336640018d9a87af369c1c18da8878b0ea41e08d9487530ee41d48d8487730ef41dc8d74877b0f0c1de8d6687870f0c1e29109220e35021e2c00b1a9d0f0e1ca8d5c87830ea41dd8d8287530ee41d48d7287730ef41dc8d64877b0ef41e09107220a34fa1e0c00b1a990ef61ca8d5a87770ea41d68d7087530ee41d48d6287730ee41dd9105220634f21ddc00b1a950ee61ca8d58875b0ea46b083ad0772440487f8d388773002c6a343ad872a35521d4c3a9075a440c8808d3a875b002c6a443a99aae0e5662a8d52801731446a24009801233cc0054393801233c40054391801233bc005438f801233b4005438d801233a400540078012333c0054005800a31fc003438b800a31f40034389800a31ec0034003800a31e40034001800231dc0014387800231d40014383800231cc0014381800231c4001437d98ae314c635436798aa3144634436598a6315c633435398a2315463243518016310c004434f986a002a1a6cc2900150d2e58c800a86932c540054347937e001a1a2c9bd000d0d0e4dc8006867f26d4003433d9366001a19dc9b1000d0ce64d78006866f26b4003433592f6000a199c97700050cc64b8800a864f25bc00543159036001a187c815000d0c36409800686171f7c00142fd8fba000a17dc7db00050bc63ec800285db1e2400342d78f0e001a168c785000d0b2e3c18006858f1e0400342c58efe001a161c77d000d0ae63bd800685631d1c00142ad8e8a000a154c74300050a0e3a0800285031cfc00142798e7a000a135c73b0005098e39a800684c31ccc003425f8e62001a12ac72f000d094e3968006849f1ca4003424d8e4e001a113c6e7000508963728002842b001c371800483ff001c370800483fb001c36f800483f3001c36e800483ef001c36d800483d3001c36c800483cf000c36b800083c7000c36a800083a3000c3698000839f000c3688000839b000c3678000838b000c366800083870024364800a83830024363800a83731acc00441a38d6200220ccc6af0011065e3538008832b19dc00441938ce200220c8c6090011063e3038008831b1804004418b8a8e00220c4c5450011061e1c9800482e30e440024161871e00120afc38d000905761c5800482b70e1c002415986a600020a0c351000104ee1a78000824f0d34000412586920002091c347000104861a28000823f0d0c000411d867e002208dc33d0011044619d8008821b0cdc00440f5866a0022073c333001103960c9800481c7063c00240bb831a001205cc18b000902de0c48004816b061c00240b382c20002058c15f000102be0ae8000815b056c00040ab82b20002054c0bb0009025605c8004812702dc0024079816a001203bc0b3000901d6058800480e302bc002406f815a0012036c0ab000901ae054800480d301e4000406780e20012032c06f0009018e036800480c301ac002405f80d2001202ec0670009016e03280048097018c002404780c20012016c05f000900ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x31646fc8dfd07c2378c0638de48f6708a43d8c31d05d51eb61d883b706a5036e6318c1b11861bda06bc0db01ae0d4a3d5cea111323a8a097c12f18b5102e448840a8f53151c186889506f91e9e5d98b828e831d046c6449f893e384a39bc73721a11e9639b90ce8f47127c70a47338e6636e2396c72d1b911e8601e806707951d7e1d2839b0ebe2e0a3cfc0a506520a3a3cec98d14f51e268558bb521591e1e7df84151f811e1677889071de51e0e8088a9f20251e065808c5a82bf0f240af83ca8eff229c110837d000a0d9a3becf3106423cba3bdcefd1dfe3bc47798ee5199a3b723bbcfbf144e3f023bacc5901fa327407d477395da2ba41ce83c88e43000421887208bc7178c5e08c5e8ee30f4464183cc8ed72e645c247678ac62b723b0cbb917051d7e5dc8c5e8acf159c63147558eaa1d6662c8105190604023abc0a50cd20a3a3a8c1ab05e60b9a3a6c5e1034216e23a5c82910620d923a3c2f705c11d1617b82e10e87092c12483528deb1dbc3da460d8c1a318a251c80f1105126e0d582e0880b05bc18181d487d71c6c38e83e9880a317a1e0c84110860d921d6c3810de90ea641e883506c90e565218a3f06c904ce62d83ef192e04ca08cc4c1097a31b2085cadb1a662b5a084cae915da1684366400b872a1d0c08c83a907ae39441d684a30936002c1e083e907d638c470f8e331bc637e40848de31c3e36d40748c58821336f46e8810b1bca378c7108e1f1b8a371c084879f18b5042e6ef8dcd1bba37cc701810b1c2d126e24d8ded1bf23802251cdf90946380c70c800b1c651d0e0d68e7a872b3a347458743072a39f23a1c3d71c9a137c27784ad835a39e21ebc4ad0e86127c70c83d7094638123a1ce2f093e384c7048e0b1c5a38846548e1e893f0f5c6fc8e0087c30eec6f443d78776126c6f743bb893e1d0c3a283d707c21d041dd47458e6636ea3a1c72d1b951d063a08c5b1b161c746c447419b1201646c5473f9e7a001c79f473d9ef200147bd473b8e76316c821853720811cee820853320851ce685085cb21451cde866864d21951cd6876839321dd129687a800921ed128e24d8df3094a1cb41f48dce8937128c39a873309351cd63968dcc8e6736d462c808f1b6d1cc62e98ad68e5f318c2fb85d317c11cb66e280a71b8d1cae7dc8fcd1f9e3efc7e08fb319be3ea2394cc6108620d6c242472798c62fa45f58a570bed1c961be838906cd1c8e6318bf711622fa2390c37307620d5238fcc6314821ba238bcb9917110cfe1a2833f165d1c4640880a711f20a3a385cb9717111c262c3836484c7221c186826306f91c1e5988d2116650b1e62d82c705da1eda381ca7118c11c061118c6c861b220c1868886855710b42118366854f0a5c147809d06ce0aac1538c6c8dff19a436486fd8d8e1be604e83668d9305e436446f798c62f8469a8be88857110c21546f3970a344c5c6463b8c76318a378cc5b0f2a1bbe4aa87b482bb12bc0ae84b48ddb06ac2e181d68c9b2fe43268c628dd708ac11683528dd32fd45f546e78b7616fc636431998da0c6414e82948dcb324c13a46e3853e05b413b46e18a8a0d9c01d81068dbf193c15182728dbb05fc14746db845a01ea36cc0c9019a0d4a36bc5570aaa0d4a2dec5bd0b8231b236acc5f080a1024644853318b51b4e630898d15d229045fa86ca8da3318453b8d2114f11b3e62d87b905861ed2366c50f07951b2e5398c608d930a7c14b46c7851e0a5405c86c585420d9a361c08d01f91b068418b6321091afe5558ab106f91af64508c6e8d7709c464782748d730c8c35bc19d0b051ace42781d9196a074a02cc0590e3e317a1b8c371099e12c22fdc6650bf5174e52c85d28d63295c56c46afa1a619b486a46ad911633d444444038806317a34ecb070d391aae7538ebc8d4f3bc41528ef2826304c462d46a594f63182351cb511a4a2d52350c7eb0fc51a764b18c3c884f1784213469b85720b2c3dd438fa16a0e3c85b468d900a0df2340ccc705c119e618d85f2898b404426290128cef420c8428b6716d20df233ac13318b519ce219863a825b316c64a812c8ce320945c4466f9fc63fe232dd04d071a413a316cbb9171d187e86b861e8c53152c31a462599c618f21c8c39121c1187e1c890de8c3b2d745ad8c6e8a672c442998c5e8c2b304c6058c6e8c1b18fc66286348c171eec67a87bc8c13304c4ad8c3c8c0f20b45c546058fe20df2301c64b0c0308bc31d45ff91661f8a2fec64b0c7517ee11786408723436c1c890dc8bf3232c46483648bef231c46283648beb20b45c545f384820b7a2f8c825171d17be5828ada8bdb220c68588848bcf267450845db931a2fd459645d5949a2bf457045d394ae0d92203c40718bd17361c886788b6318e463145a1873e0e641a9409181221d54630455f8756157a2cfcc63117616565fd8be28b1f0bd411b82e48b0f202c441458584520ba22c1c2e919920b8a2bfc4c3097e0d9a2beca151a4a28622bccbe918c515d662c808d05ea04022b8cc631a2e2faa2b7ca25143e0df22b4c695049206f416f45678cc618d22b2caf715fe31ba2b0ca990ac1158e5758ae518dd158654e837c8abf0e8c1a9455d90161f8a28fc51f18c1151e4468d07110d151609b813906cd150e6048bfb0c79150633286348a7f262c29ecb5f165d14ee31a852d8896) (ReplayFast.packedGroup 6 0x67c3eb494f98c6192c11d863a928f3184325808508f9180e3018c62928b316418180810fb5250e10182070afd25062a9855106a524fe0e98cb303a924ee101820706cd24be06e892d8a5613fa495c9f313f22cb2494c31b05ee067417546db8146020436d476b905a1daa493c30302d20752492cc6317ea1efa0ddc03503761f5a491c78d0e9124464ce87f68a2f2bb428b8c60921f2bb45748c590b8600fc1e5490d98c22ba4365490998b2041464887d8920f419483c44f7a0b640e427b4903a02a409a479cfed200d23be7f6900091db3f147ed48599f323eba26dcf991f69127624e84da90a73bdc78548519dee3c423fec4e11dc11fe67668ee08eff3b3477344d789ae3af20d6c1ad1d311df67408e988ebb06b474947419d023a4a39fc73d10a23c3239ec7250efa3be2392c4e10e823b8a270c4e10e7e3b3a270c4d70e7a3afa18cccc50c92191418c44d7885a1384754442d835a135c74a43bd8706004c21f83bc835b129c0d68e82805f003c006838100a61684017407b87060324041823f00f5108e2168a2b1462108c392475b913e08643bf45ff90660e1c40587ed0bfd1ce64b3875c8e0b259c382473596261d6a34fcbc71355125e5e387fc865f30bc3fc4185865e06121b1c69f06c50eee1dd8e0f092e1ce471344a78776129c39a8e108e6f214c39b438f871e2162475c85310b123a683f909091cf420484748e3a0fe423a470d06120e12376830906e91b740c428148cda01a408a45cd00f204122d6806902091673f8c7fd48a19fca3fea44ecfbb1fa1225e7de8fd091273ef47e9488d87c63e921e2cf17078921fe78c83c490fb3bbc780487b9dda3c0243aceef1e0521ae7628ed890cf3b1c76d400b80163ad2432c00b1d650eee43283bb1bd521966f38dfe894b439425244efa1c6129226fd0e521d112b687190e887af0f5c74e449987ae3a6a005c3d700163a7a1f0c4991d090f5e43284ad09de137c1f083d71c9d219624c8e8890b7126474344a5a1ce12921c8d0d907211cde864873690b3431c39b47a5a18a1e9242bd0c30f490e3e84f838e90a742741c74733a1361cca39dd0990e651cb684a872c8a0740fc28144fda07a13f232dd03b0cb61cec823465b8cb6414a1f1cf6707c513ae7b284ea89cf3d8c27344db9ebe136a1e2cf2b0789136679384d889533c94254449d9e421272428cef50efb3b7c3a0cecb0e7f3aec39ecea509c33a4426bc1ad1cfd129e7128496835b1ce40d684e109ae391c71184a6835b06b473947399c1a1cd66f38dfa87e735ec1f9450b9af20fca252c50b094a1cd487944a5894a43ea285c50b0e721cd48784739894a43e21c7c38f21661ce4854438f871e42f2399c73321621ce48534733871e42ea396c72d215e1ce4852472d871e42e2281c5030e76412a281c65b20ad13f627e873b209113f632d905489ef13dc39d904489ef196c82843e389ee13f41f18f7689fb1cf47c244f79f123e4a275c4eb09ee0f8c7ba44f78e7a3e0a275cf891f21139e27384eb07c63dca275c73d1f01139e7c48f8e89b7136c27383e31ee1139e39e8f7e89b73e247c643c5878a136c3be8f3a89b71cfc7a444d98a0613643be8f3889b31cfc7a344a989fa12a43be8f3689531cfc7a2449d89ee12743be8f34893b1cfc7a14499893213ac1f08e4b09b512660d68e76892f125c27384d90952392224bc1ad1ce90fce24e872d0e6612641f984970e811ee60208c588a6f1fb445d87d48a6740dc81a8533206a145c81b453395da318207fc5330a6e316a07ecc59007e03fc07e83c7191a0aaa0e3c1c703920394366433198b6253c3dc8331110914ee63186610a7506ce63186650a75058e1c381b302f6058a427c001133e25f2425c1ab0e8d0e4e1c98c3690930e0c040807a908f0e0c05f809f00f51b9614f816d0dca1b8a422c0dd047a0c7434c81bd05d51a861c386a090770e0c051807a8db70e0c36d46e98dd2318a34ec0090d3918260048608905f0e941ce845318bd1136631844d0a81207617a85848abb0e1c2ae481b913e08647108e1f0f8e1dfc0a68c58903301e403584b2902f01b404a84b2902b12e464b84b290272b646808ae08c7b0b8465c82e483b3075c65581d88c73318c31e8ce70c7118fe631863f199218e2096c12d02611a6e34d8c5a817b0e2405e48018c7a318a31ac63518c51fee003897288fb11f463047f7800225f23f7c00513811fa65088c5e8d530e4c3544101820231623c5c3890f151f9e53a8c60830720440c1435580020d5223cc0a708f11f9653b8c608afb15f462f47e39436317a3f0ca1518bd15261c3816288f711ec630447f88fe3182240c48118c112162428c60871b0e342a44483890631823efc38b10391f761c1807a81f703ec62c4105820a31623edc0fd18b11f6607f8c588207040c62c47d7870200ba1cbc005072d01ce00180728fab0e1c3f14341800e0d02200c40118bd10262048c5e87ff0ffc62f47d397d2318a3e7c00918791f2e5f08c628f932fac63147c597ce318a3dfcbe318c504ae0958c5a825304a462d46378c6e318a3ddc7bb18b51d261c187488f7b1efc62d47b58f6a316a3dbc7bd18b51ad63db8c5a89571ee462d449f80121ad21f0c4ab093e38a47158e211c3e37e462c813f18b638247078dfd07c21e8e6f187971bc9127e24f8e090f46))) (q (ReplayFast.packedGroup 6 0x25445bd4b818a2a11f2233cbbf08cd29b6536836496ff145c574847c96f702941474b7998322fb25b7c0a502551e5e3cd85d287872dbc1e1815d06cd031e063879718b52dde7d48c5f1f923f2c3bb8f9510b12dd601f85c707912dce60d87ca96df316c09b809b025d2db63ed80750fb12da663182410a8129c621780d10a4e29c25b3cea11d460864110836692df14c405284ae8e5310c41ad896f0e512d2e0ea80bb03ad1ede62d84ab19f61eda5a2c26f01c609ca59ec35d07a12cee38d84aa966f059c0ba8548966310c41bb8958965725544dd4a238d2a1efa46dc1a903a9129e1dd84a714ea3822446c3c719b60f3a3c4c64b08f91d76582879515ad137628b80ff09ba2b8226bc38b06f90fce1f98e8f18b2288c6fc875d0d562a1c26b47378f121cda299c53311b513de82c853309ed1cb63c4872c8cb714cc32d485b87e6216a24ec9df0939139e4ef84e689d7277c275449993be22321f0c3f3093106b61f983e08087010c1f981ac87af0fcc1eb47fd87e6010c3fe472587e6010c3924b2980860fcc3ae473f87e6010c39f473d80860fcc39e8f0a964f0fcc02184d6885b0fcc021842c894f0fcc02184a687770fcc02183ba89c30fcc02184e11dcd21ae005886a90cf002c43348eb8f1223aa1c7c789071d1cce3c487328e771e2439d48e1a0b2238246ed05911b913f629984fc8a0714cc81985029637416482e4b19a0b2417a0bfc17f0a912c5e18e881c962b1e3c52c8ad6836b0ddc257405f83aa017c0ed41b1836206d41a94b1385ce329c1744b11837a06fc1a94761907e1d82587c6a71df92c265c88b9518dd2bde1be897713322d4a1f7cc5b0a6204bc1f780a100a60d4a578c2f70356075256ac955107224c2080c10319020402524c7e71a3a1f92523ca4714920d92568c4c9159f05841b34acd9f7e108c7e044d198be1c6c5df87e8899313242688c6c9593104c01d83ce87430e841d383528c7b0bd431e460198c619943004a2998c23fa42628a28958b25dc351486590ca0d92561c1b715830c6c1734abf863a030c1724abb85ee06ac1744ab9881e1044636436f8a1e0dbc2044ab595d22b62556cc590fb2323c0814aa7810e0a8413b4aa598b200fc28a86c2848722dc1218aa386360ba2550cc5f0f0e3f3254fc39110ae187c5484a9b81a20bd434b863c952f03fc58283fe95272e5c5c6486597ea142e4c28b2c80170fcc432800b14363a3a005c49900150fce721816f1c89010e285804307e52a4687584a48e931e3c3b48748951f06ac546c5d70b712a2e62f8b0514b926863c9871313412a2662c80cd05ee00cc3ed4a878f5639f2540c1a914c10ab615682830f69012602480310fad275628b85051025205e06189d4820b206440b810494ff306c5f64a7d86ca0ea453c4a7b81fe2c0425c4a798f261c4c1d64a77932a1fda53ace21027e387a517ca2f16a929ce5828c5e94e3141427f4a6d93062cb2069c0d301a22b62534c78f0f260d92531c05314c300cc3eb4227844e08943da4a5f8f7609343da4a5d98be2ee438d83a904c5296e5cd85f0946b317c5dc871b0fd128ce1ba8354912300dc3eb409791222014442407d812e01f2517c33d169d27b615c89ec945b0c8c62d49dd8636277235ac2c505ae1ad2165c3a70742281215cc2cb05721ad2514cff1200a40621ddcdf90775289e044893a9447142c02083f294433f2450fcf9d1f650176080805d0fb5286e750820b1d45286680884d52025285e4028b55062a222a50ad06720ed2416251880f1209284e75088a71d4528467648ed0941f404435f901285a31a9416886ca940b08f411f8352846b08cc11a83529407026405e4a0198be1f84691852893ff3a8444f8ea293fb203c5d984a3120b093c44548ff91fe24124fbc71b18b527b616387e4812302443ed49e79c42387c4f2c14d02a60d9a4f1c7d506c924164828c6e93c3402480e407d80fa1f724efcf5906be3d6a4eec1b705bd255e02a89568be70c742f949db8e962e124eccbb30945275e5db87ce93ab0bdc35c49d3903e208c1b249d19da23b9237dc6fb06c9273e62d8b0b18b61dbc38d87b4939b0b7c65a82e493971ef467e84aa92fb2e5c4be49c998c608dc3258636938f20fc3a3498f8e1a221c12f84aa92fb25dc4be40cb8196033c1a9435f931e0d7c63049c597522e445c64987930e213a4e1c5c3138300fc1e449bf852632bc14a49bd86ca26ac1d649bb926e26e64108930936f057c49d81d6821f029c08787b48bc7178c2eb87e8936b06f40df842a9367318c332860c82af055c0aa8c6c9363318c3328602935f2efc25149ad853e05dc4b649ab906e20cc1b249a9834e0d4a4d3c0a7014a1ed24c8c97f13221fda062c52b018a13fa415c31b05d5098e3f487e10672098a413c82b104e0d924d0c6fb075905f60b4817d0a91111e22380cb0db5265e0b4819b0a91264e41c8bb917052626150892d813a0a4a06bc0d712591a8641386a0921b31844c6890c92fb2cd459989890fe60df24bdc9830fed25e649b882d12610846332866d0f95083610682110afd1bae1a986eb02c525de5af8b6106f925d65fb87be92e7081c4b8c03d03b125be649848292db0a5c64d829892d7192c32687be92d320b45cc8b8e92cf0e9406781ba92cb261442746c398b20c0c361495986b60d524abc033019e) (q (ReplayFast.packedGroup 6 0x35763c18ffc94233bf43bd87851421356e3268bf704dd356628b85090a2a2b645208c609137201444d888a93bb2b0c64f89dc9aaf1c6c4aa830c9aab3efc5188fc09aa71a9c77d49cf939e257462d4d518c921aa2533c7190fd129965338a65165923f64ae880f11f930ee5348c3a9a9f2fd45bc493d82de176a49ac935127a31ba6a6c51715d2270a595c8b7165503e6043810681730c7414a80b9051d03de07b80f90791280e0438a029a971c4c6494d49863a0a3a40fc1cd03a2207c3f5880913c5351e09b808701f519d6151829d18d9026604c86749a8b005c008852c9a872ba44094d41907e0bcc6664b9397262eac5c74d3f917622f41b24d3d98b20bd43accc59026e1d6260ec51d1839203640687d49a770a840438c969a73318c67c87ca9a6b25b414f86fc93bf084c63143079e3a0c1c78d43d793be0f5c65f8e9687af0f5c7574cbf9d423a8c65f8e8e9a633f5c7ea8437148a3182697c7f5131a2cb2696c2f301ba06ac3d94d2b8c9a2fd424047c78f8e1f341be46118c9a18443e94d298456153c0bf426d811a0c0c1378cc104d900b6025802d03b9349662c82f516d90dae1b583549a472ecc5cb8b8e9a4306bc5314d1f98b2145401f8774877b309c1de4d1d965e347c599478d8f1a1e441b24d1b86ce1b140458d1980ea01e464680bc9a1f2e346878b829a2b39f43be8eab1d5a286c74787408d03034417b82e38d020b8a3f2cc6115da1f92610cc210f9d344e60d88b117ee2fb2688c2f3046a0b82686c981072a1fda685c0c70ba62b5a683c3a91105341638d8c92905708a44154d0398fe33fe80c901b0f063ff4477471d85ea1b6417040598e3a016462d4cfd901e2ecc5a74cfb811a09ba67cc4371482318267ac2f501a20b82679ca4718e5324e4ae84a293b709d46498276842729044ed420f841e084c2bf4cf1949a2c0456b4cef98c2120c649848499db19443544ce9976617c2666c2e119460b9a4edcbf5154521f65cc89da90eb21f443a8ef11de63ba46668edc99cf1a5436b863499c72fdc5964cdf95d229045714cdb85ea2ffe11b82ea978b090455f4b198022005c21583730a4e12ba551cc630f7e346c3e448e1836e2a8a3d1cc5b1c121e8c1dd48dd8c3a31bc5ff8b2e8a07140c47044e78a062372254c4a909cd0f861f08eae93bf0f5c75848e19632238227ecb1920d913ae27e901520550f8e27589df07c63e9a58dc4eb1f45196e2758fa089fb196c58d40e1a05e13f206fc0df01c117a62f48bc518bd329e0fb8ca699630054658497f932a25fa66bc1cf038a314252dcbb314b52f8e34c82f501a206dc41549a190462682531c0c114c5271e41c89c682fb066c0be4a3398c62fd45f141bb875606ea2bacc590a0a15d21dec00d07790ec61d88a3296630e8c2a68b3099ab28ac1558a3109ad29265248c60950303345404965947e2592238c08f08e10d861af83608efb216c3be4cd3803e00642bf4cd198321f22095cc5b0262328c0954ccf97f61f12665c54d0a9e0d4a664c8b70f7d331e5fa8c62946715345194cc5a05a13f2661c71b110532e602a87d6996b17243544cb386ca0ea440488ad194932c64a08a32995b2fd43e440e181c20d4a654c0d1020d329e4bb87f3165d32963f687d4994328bc1be4c9d9472268c6394c9998c61a5c31d4c97846e0bd413941038206327c07d4c95807e3162648c0d501b20d4a063c0c718b114ce29988dc991f10b459386ab14363a3a644c5c3157230a233acc5b025e322433a4c8d80d601bc139475998b2021c3ac4c8795721b52641cbb112d1320680c8c7f963640a432d407980f202a4139407580ea024c1394c7d92a624c263dc02100321b1404e80bc9183230445f836498f329ac5378b2c9407008400f80190d8a280a63bc021003e279c62c4c75960a2b5a4bfc97f0fed31ce4c287f692073efc66f8fc089ef240c27b4c6b948a31aa638c10b18d710cc6304c6998c618dc672880098cf317c632cb050e361f8262ecc5b160a1ed262bc1dd190a076a62acc4715ad314e0d281a906a504060808c5898a32ecc627c3a9170531360c3836695433b9477d44a798b237e4253472b8e562a82625cbf71669280e2a28a028d8b0a7c3624c498c961902623ca4b149e0d92622cc59018604544844c43837e00341d580351861310601a83c8956b290455a4c3f85ce327c16f4c3d92ee2d5261dca4d16022b5a201c2290dbd0fa662f83e919a6100a305c60b18b530e660c86e8986f0c741518659014a0a5261aca41156930ce1ad83d298630d4c36c87d68dbb19a436e4c2f82d2077a616cf0705b930ae17b81d698530f3466883ca8437086c10f8c6c984f02fc0608352983b14446364c158a2e1e860af87a106cd303e58c906a9813069c5ed4c0599a21202600c79b0f320d92094c129193a04aa5fcc4b519a612ca0b5c16b165d2fbe6308485192211fa5f4c37b06f22d465ab8d0716a12f9e05284b497cb01340964be1814a316a047c08f18b12f6e2e18bc297ab22dc5fd8bec979f2cbc6818b34979b230c60d8bec97972ac44bb8bc980062f1e2678366978700fc0ea46cd873a1b32099c54502652f060b081870ee12eee4d187f6976b2fdc5f64bad98b2053c17f80fa97530a5c64a8292974f05a4181826e974314544e14b9f86be261423e4b9d8436087c08c4b7b8642) (ReplayFast.packedGroup 6 0x17645fc866b0c21176606880c70186316c4aa848f02a6053458280ed01d22b5c085843717721c6c5828c650fd20ce43e3838b1b0d153622986dd0cd21b641bbc37709650cd6631866118e2339a075c0c318b6255407580d1018e175c62f848f029a19a462d89550bae317c58280c70e36043c36787b50bb217a416982cd057e1534410883710660cd440888850eb61bb219ac28f0ed20d942f183350eb9153662d85e90bb2175c62f8b050e361b3c6b6448f98b62c1459d448d92a622ac4bc41978a5e127a04ac095105a2e645d98b8e812b19a404a414f81ca09da04ac0d1018e0b6415f82dd059a0b4c06480cd0186316c07580ed029e02540ba819706ce2d2c2e585c30de512262a7854d0db10dc65fa8a4106e205b40ee437181ca02dc4b688c314fd065e03181d70dda172c37941938d9e35b20bac4bf02c2061c2678c6117ea29040ba888d078e172c3794175931a365a0a7c0950312318c4a08635100214ec247848919c231ac246864d032605d40a78c61121a263457486a506e20d9c03181d703ba2e940b78a64829f19c40a7806303ae065c2e38c6d18ea127c2f28c5e8ce30d9c0b08187111a0f1c2e5883917662e1a0bac17502cb05942a4449798c629046674217842e0d9a236cfa912063eaa107ceeb0ef50836106820f02310d1e75b82311d710d0e76e8ee9161d0ac601e841318510a0601e86cc84f30d1c11883430562318c140846d04f2180c3814491981e41ea236c46d06162ecc517446d85020d0c1588c63068e08c42488bb3145e203c1a182b1046211b2248c6030e0511b610a853d1b5a05bc46c8491119e125c46a4281868e0d0c5d98a2f06160a04630870304f22e0c41e83a9072a29da197c51518810a061a18dad065e3e545d98a2f101e3b741859093056243046318da71f820d1c80982311d6e43540ff81f90cee41cc73e81ad07ae3b0c433906316be2d441bd899b133226547fe8c5f1f5634c4332843312de316c3d18a691a2a3b0476b88751dd22c3c43f8499113a2e0c628883910de21c442e82811e0e1ed46cd8f1314f63c3c26c83070cb63e743958fb31fc23f244508fdf116a3fdc804901d09ce238c47583911522187c42b873b211641ec6078cc501c24094514846d19310cbe5d986710ffe2ecc517880f06160d0c15881ff03f225f46d58231042a2344469832f092214f2338cb9b0ce11ffe41c87a68e6b2d7c59a42fd835e26a2158cdb505620d1c1a181ff042a14f46d6816f05fa12443ff87351b721f24325826d18b136e6381827908e136de429849c9b6b0ac41a18db51a7e26543fb407b814610d403d4db5868622f40e78c510a7a36b40b785c31ac231626d8c3530db214b441d42b186860ac452b8c511b62170c62c8d6102de14f26d9c5cf023136c61a18dac9b5f1b141b3808b04ed36b65af8bce9b5705bc29e4da9896e326c25c4da786720d145a8492d8afe10cc24348798cca24b2439c37307fd217642e8ea30d561d04747887910e628ba6d2c0d1033a0bdc1214863863a03744e6485d90c621745174da3863a06ac17b80c30d2a0baa1a3c33b068e2d426d0c31d01862aea6cfc303154d275e58389d6885b367462d8e0b14ea10b2623c365188e1fda14cc6c50531129e2538d9d9bc6031c6f24d9b9da63b946a94343866e0d0c5a846738cca19ca6ccc395102535260528d489a67196c7db46038cca10cc32585b119d6180a15ac50f056a2ae2381cc610e0634cc3f34d9798c22ba43524d95836e20aa6c9c08f011a1f9a5c4cbb31711364634b8cf49a4f2d4c6938b549b0305bc5964cd585e608dc24d4145828a10941c648db8066236a26bc4cf1556135a64ac0390096074a50ec3790cd225ba4f5cfbf05563f024f4c3071df63c3a276cfbf19aa3f02272c0c70a2e139456c43dd88620d4a1d3c3a7189e29645dc8b83107e264c3798d811b22316c5348d8d07ba0e9c6c88c5b160a36045dc8b83107a27a462c43dd94b2316c5828ae30a2e1c6c2e58bb905e61614171832109ea13e42768c5d134e0a0410884af06f628d450e83dd13d632541e54d919b22030c62c4d9193260c745dc8b83107e16126c7c0b1051d36365348c748ec312bc67084b08b0b0bcc2c243a793261d841d38d8d18b536266c487ca9b1b0c74179822905d2030c62c4d8b84522c4a254c89f11090c1e18384a8893b0c1c24e44d9860e136243fc30710fd0f1618383c49a23306c67e43a783ce073c4c98b050de62ee4687876118b227a417b85cb1a222d2c61583a7172e1bca4f4c0d11a150e9e62c82f70b9600044f4850916da0e9c3d049e998b20bdc38d8b050b96295c5dc8d7913d1344601f8c58874f0e9c27c84fb1a21362668b87c89b0f31841b3857f06ba120a6c2c64d0f91360e334809d0965135e26b836693d3213c4cf835f143a27a407e4d8183a2313a6bfc83912aa221a6bec36906a935ee5dc83a9171d35e628b881318b229046bbc51518c135d65d88b8c9ae712d425980ff06f61f8a6b8c0b7016a076a6b7c0d118b1289e242848106ba289a6b6cc5f160a098a6b5c039044230aa354c6470d5135a634a89dc9acf202429b4c4f9772313a21bc437148a31826b2c0ff14f63134038c4b900e212ba6b1c2f310551cae7dc872a8b2b318c52085949ac300fc5784d0783ce074438d8d069abf08ec22580a11091)))) (q (q (ReplayFast.packedGroup 6 0x9ca670c5cb0e0d333e0b48bc899931aac769437f82ba12bc1bd837e994b1aac3fc47a5885e1cb62bf86f889af40448098a1909ad187e39687a50c3d22ce42c84ed116532867cf8fb289af2ac426b470987521c222f1c5e3052532667d98c8fa00a32167e48c7b90de3fc213dc27b04fa12ba632c05f06cd25e65fa897898831c344424905920a23425e4c2f3033a315a5e1c5c918d92e9662f836d081a101a5c4cea11d462d9c1c4889e970f401464046f9897212d41b686f8860f3c3c183483b8d563b4c772407f814620ec0ae807f06cd2ca61b984ae8173029405c4b278b962e2a1aac37306a92c3e32a86450c750c161828d50961b0f4464283ce8e7f1cfc24e48d1942e32822d2cc6311a210f21f2cbb115250f7e4c68bf505a10c068418b63210906ee18081d6831b014406081ba825b1e341b28715075903b60c680ed1072348a017c035005d03de222850901a213fa076c0ed0482169462c818d01da03dc33b8c5f0eba316c6d140f7961a316401f85a51a9a19dc2c68771031a169c1ef840d07ca03dc56c4129814a04a207bc0c70f2a04b407b8c5a961b06345d9896881ef151407b8b4a95870c2428e8d508f67030c17a87b2953f30645ea491d8cae1f5e3228800831b03b411b85a30b4e316417b85a51a9a0b8406940f590b222ca078c0d10186031c63a8c5a81df14241e440ed946631640788c6301da16942d38bb3119203bc07880ed18b2169433b87d681df353456c891d18022e3c1818c630cd62fd43e48c73130a2cfc0ba40ed8452316417b858d0b4a169c2d18c3f0e8e33340d180d118b6350c063877101de270c63a803f031a14740768c5f18562d2c28780f5099231ea078c82517662e645c740ef81e203bc1e44a91935a1bf2546cc0b0f911ea622285090189102e205837d0e1a1ea22a0c4450a8129fe4a889308d47342435149959d1e265253bc16f0e0d28867d58c5f1f2a1e1c5104809906a2024652499590e22652488c98512211226399848894cb08a45614a2b94320d9c514d011099e404a4e0cb97171d26a651d8d4e932b1aac543834692fb2c343e746a383f207fc3514173a022404c50c8bc9141d05960b9816492f32634365490d93161cd2476c985133e1fda46cc66d0cca1ba246ac9850d95234e386837c91a323242fc899f19e50cf619e8528913f227c453837c86170c2c683480782d234a2351c97716ae1a8c4cc880706f915260b48548808b093412f8886806300c402242ef85de0c4417347e3a022132c809452998be14a467b87e2919f28ac1be485790ae187a1a3c3471b3a323a1f9cd9d068e0fca459cd3111d9228669888b28cdf34c433740439b3a010a3fecd9d068e1ff2392cd9d068e1c92438cd9d16511cfe6ce83470e7d1cf66ce83470e7921ae6ce8347164d0eee6ce83ba8d570d1c35544e1868e367427046af868e21aa005c34700163b1476d43918d5e0e4230fc6af0c3d21be6988fde90cf0d1c761485d868e3b02428cd311fc12066408888a8faf2ecc5cb8839171d1e8e41c8b970c591dee1e08b8e808b01143eb476b900a2d84693472b806e00ba36ecb0b146919de28489c289131abc1c78a9e86e3318c30682390a590cd601f80fa85571c344538d7e82eb05bc597414186be1dc204ac4731ab500b60a082ab05ba0b64016839d0b862a32016c66905a6033416e8141018e0b6415f80d10192030c62d80950556122429d867719e21b641bc833505a6033416e8141018e0b6415f82cd01a203240618c5b012a0aac244853b0cee33c41bc852d0c82192c630810b01fe2c1453d85a1007e3564038817501f60dc4287836704ca00b219ac6dd01e203bc239872b170a247c421884106691cae2e58b97169630ac2d083c90f42048c40c46dd807e356407d402d805a101a33bcb99105a2e122a6c5cb03ad146e2bf8c60891305a441c866b1711050606680c905a60afc16c89410912318c28d80cd019225046318159024a050452c88cb0f7e24943268c61011a145423e4141824a050400080cd019225046318489018e0f040748b850b9635644e0451b8db20e1c056854d18c60afc16c80ef08e619dc52c8a57078221f428d8b848cef1efc48f8b850b962e640ea454d9ab619ac2a68b848cd7172c5cc8bc28a37172c0ea447397ea0234630443d98c6290449242ab8186316c06880cd01920afc16c80c718be2c1415589410912318c3ae876b1482296452b8adb18c20f0428d80e9170a172c01f81d5015a1b640a0843c8557030c62d80d118be2c1404a82d305ba0afc16c80c70cee1d7421b8a4114b2295c56d8c610cd6146c36e85cb172e2e6401f8c2b1696250c51382ab0e523182155c6d9070e0d9438a80fb011211cc1e382ab0af91b7606380c301a20b741698c5f0cee316c3ae8a5914ae35ea33bcc5b18c6198431a843718e919c638d86cf04c519ae62f8c5b160a255438d86cf151517a65828ada8bcb214418345e39022220a2eccc6317ee33222a6c91f10860cd62e987be821f33641e340eb86ce143c1ab83ce812b025441c8bb3170503a65cb8b84812b0254075848905ba0b6462f839d0b8616e204ac0c318b625540688b05018e1c6c0878095019a032416982cd066a2b5c21b854d01a2031c0618c5b160a0b4c06480cd066a2b5c21b809501d203b4085848112aa1c6c08789cf1186) (q (ReplayFast.packedGroup 6 0x267436e4c23807e06944934aff98be3eac3c38dc292bf2bfc611895f0f9d317611a871c93ef27dc62e4c999f3a3262252cc5b1c12369a1c8c391094904c604d81309c57199429686409233246456c4e298e361b3a265c4cf0995038680c80e09bbf030c6ef4e278866272206fc0df0cf1362e18d8d8a8327317c62d8955160a064a712c1ab0d01388e58d8fb6908f406c0704247848e211a70ec0a70ec1386e0d588a09c3303f4076483792a220dc38984a293c726ac4f14a6394c61ff41a94e17960e308270ac1a70a91384e4bd836486770cec1be4bcd97ea2f32403c1a7100d384632584330bf52f9e3328be6994706ac66a8ca31bdd383e3268bf518d1383611b85fc8f3f1994122879e9c0f26ac1b2871912a2128a702cb4b06cd380e4c28bba8cef0e9433b4e01818e1e543ac8c5a945f0bcc70046378c9a2fd431b44ef901e28ba256c4ad09dd1a8e3518af69c0332443d845fd886617f21b8c66106e214ea022c04506f937fe71087c71c3d379662d80451bc9377e17b819d1bbd37f61dd87409bc33f344334ac1833a2b0265ac6490a3a32d23ebc64b011a09ca0abce2102ae387a329c6530fad132e26a84cb1bc1340e4798d029acf1e6460089ab1acd37ee02680729b833b24768877f1b8109a6181826917b537de805901c9b633a8410e8ea29b473b2439286a71b6d33ce580879515b90ad633a842519e50ace15a82b3157135466a88ea09b2306946964d0d98a6160a621d08316c64212513cc610a2a289a1dec013002a0ef2462c1e71a19228611b8d90903f079c462881e90ff00440078c4287c721fc1f143c5878a0f8a24cc87f0931137e1e2849887230e4426f44ad872212b2428c851114135ce4288ff690cf21447fa43e187c2219a1ebc3d710cd136678a84d890bb3ab442e410998c20e2408482d09adb28146d84d65960235926afcbf91ae5339e6738c629a5b08ac6b6497992f23182587cb0f18c50f7e1ef8c60922328e4488491d923a318a658c2411b451b7636e8c5e8c07180c6314a6794ce317a653c6991a592cae3ca8b2a97c707f465349d7802232c2109c21318c51ca63948c60915b08a45f1474994861d22182c5c9060920264568808805f0304017496392c6275a3fec0bf1abd12561bd84948e5706a4395449d8ffa12726facc7f11e640624ecc95113b12f9662d813917c9226e4a4889a9bb31c342554d639c42387c6ec89e681fb03f43ff419f833a358a0cdc19f03360d4a39ec73d093937ce04580bc926322ac49848cf919e1fba6eecefb0bc9366e6ee8d9a99e733cc36247ef8ac225dc3f7837c935317e44d44df1972e26345964d8b85e6362a6f7c2f3046e0b9a29bc80b0a6d378e18e85829b731aac3bf485395da145436847fd8ffa1a9c42940fd97662a4c07e4b1795d22b821eacb0114d22b7207ec0fd07aa2c5c60c86e8962f2c5c07e869718b237446f68def18b52c5e5d98c591b722c5c41f8b829b73316462d8db91bc50f5663180fd18b20bdc1ea86971ba237b45e28c5a87ab31641ea8c5b01860bdc6318bb3063a160c41f8b8287ab316401f8de307aa204a6f7c24110c52a0e5418a85169d1fbe4cd898b0fdd37b662f89a50db9345668a885c90df3f2c4374deb98b200fc3ec82f69ba31a5c6e84a7f907229fa6eecddd1df536e601f881307ab145c6dc83d498f7143c1e94a21944231ea6f4c50f161928d662f8b051469379e2b78c669bcb1c343de41479c42051c70f4da78d56369c7514cf79c42387c67b89e69bc72ecc62f8b0518ea1e3c6e68b828e5703643954af995ca2be45704de184360d9a6efc32305d5093612f824d1109349e6938c5a9bbb1e1476e4ddb972e2e2a6d3ce7d1b4d373e6e7849c9bb300143e34dd783ba05bc59641298252316a6eacc5305c10f3601b83cc95ef08540fc81ff15ed06ee10281ba9ba713f483d4dd18a4e0e6c07b4dcf994a214a339c2410ce503d67ca8c5f1f561e1c07a4dcd9b9a317a6aacfbf1f8235544674dcd8752372e4cf84d09b9319542d84b1781862c5a6e3c6d90e8d2dde437890316ed371606887469b873ecc6a74585863a16126e0c6a71df536f65748ad8868b404480984cb09a631b219ec3450679369e355834710363a8207ecbb301fa2a4a655cf1309b125c66558971145519f64a0853a8a0f420c5b19084860b19f4283830481fb2ecc07e883917050f9e01f80ee836b19841a9852d036903f607e8c63074e36f207ecbb301fa20fc5c140fd846e31646de8dc107ce00fc1798bb31b222d2c0788cc11b4e316c28b80fd18cd31360338c4c9b83172c5d98b8c9b7b2ecc6de883f170536fe755885c9b7b317c62c803f1b7a330462d83d515da142440943d587aa0f226decbb30b962e32359c2190d6536ee2e58b8a9b73172c3794db5881a2cf26d5c2350a91369e4098ad918b6031c6cec31d0b05365e04d84d5096135b60b4817e9aa31d6c75147498e9e1d226a7cfc910dd34c601f8c2a9a4f0ca422f4d07818e30d267bc38b0f8d1bde6318c1b0bee1bda1eac3d5078d0fde5ae8b5b18b6255438d84ab0d9e0fd61fb897687cf0f9c1fa8770890f02342434cf3883e19d218bc317068101be03780a917f122be57488128e9322bc3a44cc181862c5a655d011202628ac26984cb04350e5e206839685233304148479f82f61e7a138c2711956) (ReplayFast.packedGroup 6 0x2cca753c50f05663a9604582709d3f3184218835b09053a76326864b0fa5322e11482f30dc91b5600b80110a5a1994257440798be03fc36a8c8b080d28c620a8a3118bd3a6e5cb86f29d3336fc3d58d149bcf317c6f34e958aaa155c3188dc6973f14545cf4cfb85ea192c11b8cfa9d2708dc3258b449777260c5dd49a586f62694259413d98c622c460d8578825f316c09e8523025d3a4636283670d7602d45d44e8d977e2d3a745c8c90ab93a261ab836a89c3138418345e795fa179a743d01b18fd3a161ae83d2976b22dc5da4b35853e2cd2741c51715b13a0602e857e88430bf402f42b5853e0a8415a842108520d9a140c5c30032006c1404b3d881a0db459e8b050da92cf60858adb18c2145c59e4417882e19d273fc0671b5939ee3fe8e5a9cf30c0c67d4e7198b22d2c7384e778f361e644274e758eba39ce42088430ba539c62a28908909f0d942e9884e9ca701dc72944cb89a6132a737c943144d396e3d68e5a9a27174c689413198b604dc09843bd81420ef2736cbf716f329345bc468d8d1a30f24f1c80b13c539ae18186c50c1a05b435d492d86ba24b2734c1f103de0ffa66cc169056609d2200ccd9080118fe6318661128218fa733cc590a2a2db2732c83f1cc72ecc5c54e618db227341258d0c99732bb419a46b785ee1ada602c3530b4206c60d88cb888ff3184602847e9ca731840548c051ca5284676883431dd62842686c2f71a190cd662c82f706693966408880f051d394e054807708fd026e261809b026e02f26cdc0590e360fea3e2c6950f89179662c803f16da26da270c4a710b63a5c6df8ed309c2366c2f24e5198c629043df4e4b97322e12378c0a7014a1bc2724cb4320e51cf676e873c9b83316c7058a7510e136b662f840119ba101a4bdc99f12f5347e63185d30f7d2fbe006843f010b02143ee4b7398c6230c5b94ba3846222dc13840d7885e035a55ac57f17dd2a3e3a58b8e92cf12d407f87e892a71a143488c6c9263318c34a89c8911b0bd41148abe904f316404683031a3d1796253885b1d2e36fc3a086ab1b823b2439286a70bc91ee62e18a8e8dd72c443d945db85fa170c2dc42b78f2a0ada003c39d000d12366318bf50f7d08462fc8210854f05ec153444395d2204a037c06f05290ebe07a88ee86ab0dec50383fe856f254c49842138f2a12320b3c98b1b59001e0038a9518b1036e2fc87be800f396462c80db02ce084c6318bf514821efc3ca8d19156a001c2f08e4504620adc1aa840d0b261dc21aac6c506ce027472842b7935a0c6a0b3cc591159036e72c81670bc239846318a410f2a346472288d901b62b5c07f8e571c95059e72c8c591cc2318c00385e10a4e14244b38e63088e0d5456483af1c921bac0bd8167070e290451988d9119626241b3850f1cae22344b287b9104e0ada1d7c443075d0d565d183550bb6110c729435597460d52731cc63118610f2730c2310879396672c8c589caf103472b4e5f97321fc25e6ca411799397633788b49cb31a5471f85550aae3962561c5bb08221dc233dc67b15850ace2068413056524f629f837c86ab0d5449e86ea88371b1420d86749cb734841a947f18fe22d843834e59836e1b6418d8cda856f259409642b3856e0aca72bc36d081114e632f8539093d39564088b4e9ca705bc3754bcf980e2f3a302c9771666243430243d195721b9c1e84d2f98c622dc2ca4bcf974634ba003c35f000e318c5fa8bcf0e3e2ce44b441978cce065a728c0db1466236411889be9c9f318c45b8e4d97f61efa725c6c5137e02741b389ad06351836362860d06cd3926223896706a5391e5cc8b2c8297052c0a883669c871e545808cde991f31fc64790189873318c51d8c38995b32b463142ff98da19d417f82729c6f01bc1b34d19960a042a15dcb010f2a2b5a15bc2bb056e0d9a5adc6d70b712cd60bb829a8ca7152c329417d847205f254acc5b00ae0ca4315499b827a0e32003c00718b119763b785611336309454a460d810e3462003c0070635015632e8c6c800f001c67581250aae2cd2003c055148a001c34a86650c190fd65ad8b5d07e9015602a8ceb024a155c59a43bf8cba065a02ac39d00aa1a542f081b719b616e407883bf07d12a867688aa1060d015602a80070d2a38da71fc5c30e992b0e2df8ac29c6f08bc1af8e0f0366058c5cc816f1659321e3be87ab1b7d001e18d8007024a33ac2ab8c59166b06dc71b46338d2a030c71f409998b604dc04c400798b2001c62d832900ae18ae62d85310251001e0038633024618ac1ce835f0bc206dc2dc85cb17ea2cb40b78163063638dc62c439395a21be2003c69518b217847218a410f2a0e741af8b9917ea2cb40b7822f02c62cd43ae86650bf619143248393000e0c6c0db8cdb0db22b5c0cb811f190d3916027893588260fa21c9cb5b16ba2e645fa8e4515f62c1c30e89350ac60e4a722c7950215390e4568c5892cf01544b34e418a4e13fa71fc1b70646336a3bdcb970ef5136677d84d89c7b172c5c64dc98c8a3722684cb571a122d4a71dc03f0a121f6271cc977165d38de36c8cda9c6b318c4618c1b0fa510b662c8df9085938ce7e688509c6336dc3c28da281fb172c59640ed81da03f23bbc7771f2938be1018c569c5b1a545208c629b870c0c5ed43af875e0d526d3c1e9141d0f361cf83cc933b))) (q (q (ReplayFast.packedGroup 6 0x1c7c6308b8f1072348c5d98b1f1db608445338cd715b63cfc28b86e481673d0c5d988390e42076c16982cd07ee036406a80a516b202cc41c856b0ada25046658d491e122c7471a40b39a222d3c33680b3192200040ac812712de317c533862d0bf2342c590855c87ef0fdc0168c5887ef316c3048bb3018e2d4c7a488390c5a2e541fb4f4998be20e45d98d231e7e1c845a98c5b0c1225547a382d9018e0afc62c8b8f17322e5401f8d311bb22d2c6ac83890f412d665a98b590ad615b460d8d489e8f164c2e58f089e87034462c472198b2034441c8f4317660b640638f451e823cdc01f86d9080a348456b8a410ba631845338cd706b61c827a2cbb312d13d0e16e80c718c62da4222843318c2042a7a0cf371d893cfe1ce8b829893198462446298c52318a6eccc5b12ee0fd46ec4f3d86be2cb2713ce2718c5113e499844e8c4b318c5b48ce50c4925661b989589e7719b433287d29e730a844b64a518a82318a15dca3714a231820edc0c718b203440618c5b16022b5c15d82dd05a62934226410f807e172c08740e381c603940ed4d179a2e318a79bc5cb0b862e2a372c6e50b860a046da836694a3293452889c89e6b2ecc4b44f2f82a603ea087c10f1e65265e0bd89969793008c00f816d12762f226f4c16d1bd1394e63080790116394c05e4f138b962e644b94b81881a3c4a15dc2d9018e0afc62c80cd01a2030c0648c5b1e5e1b5c15d80ad0cd6399215dcc59019a032406380d10186316c797835302b2049415d8a3718c202343258b80857731640618c5b01a20aea799c5cb007e0f22798cc61011a192c6c74f2f9602318c5268ad697572eac5c88b8a9397272c62d497d86ba2c324adcc1f12b62ebc4be4ef79dee318a796c40d0826346a3b5cbb30ed53cae05b81de8f4b149c3d246118cda184212cc25912d93ca66308f278afe11fa6abc83912972ecc5c1419398be1c6c0c9447b815211ea203c373080d113e4a5844e808b355c0224f25814e0294791cc5b12aa1e544fb4f218b860e741584f1f86ce24ec01c8c2a9e3b1b3c255826106f939be73781d69e370d7c78cc977165d138e271851710253c5e1ce8c5f074a1d7278ac5c304060762789c35d079d2fbe5208a328b8300dc5f787a103ad146628c85c0897710cc2bf84ba99471a5465146298cc218a2448c1af07562242788cc5b0f2a2c1436742c798b61c6c1634f0f86be19da304cbbd0c11225638688950a8d06c64128d14806b033401a81b09e1b08bc35d4f0b98ea36f47d58f951a652a6e11b8a9a98fb230c63e4f0997662e2a2f3c5e718bd3c160d486809e07067469844b3897e12ca780c1a11b853bfe11a8eb906a53bee0468e929acf359c52b85d89df310cc3df4ef797ee34da246c795091a1a5406381ab18b60c8c5ff4e818f5a1d3257ace81090128be60d87d2891b248463187c118c2290424647058b8600fc0af446f88de28bc3828af49adf1f9c04787da8aeb35bc2ba436f86de0d9a77acc530e8d3bbe2e58b8e9ddb01b44df429197622e0a147c291051d345e60c8ecf1a2e1f2a775c2f5046a0ba2773c4c520313b8e50289dc844f1dbc1134ee1811a09bc04a864b0f9137ce04e8df29dbf031c49082e89d171bf46b88d34911b223465d8cc09ccb20e47314e57904a398a5ffc2f317fd161e38d8bbf0b0d337e5828cde8cab174c63140558caa0152722c6650df123161bd88c4997b008400c82290dfd146e00f801919f2290428d8bf88fcb1f941af83c897df00dc5a54b2583fe07f453a8dff18b526f61b2871313792bce0e68b248f23322c3c843e187c23a841eb81ad1cfa32f47514a2f98c2316428a8af288df3164020846e87a30e741e8407f845a01fa4f1c1cd13c521ae1148a2e836300440d844e190d613821b8c37118c503de34b80f6847708ec5f74e3f8356399271ece5718bd2b0e1ce8ac29b93372463146538ca6318a71dce3b18b1385e1ce8e3e9c1b170c71e4dbb9c8a317a65ac30919692a7e4ad8e169477383463145fd8bfa318a31ac5c31b75091651d8a9e82ff154c122817e8c4b318c31286349a6f318c3e98d370f7d2fae5f58c62848f11041234d2190663a2a04dc0890135255e225824b019201f21aac0ff06a90ed61da8956876f0edc69048c5839e231276dca570fed321e6438d1485df09041774ed9811611fa767ccd118c53b3600e801916cd3b2e011801f16cd27c64f88f949d8f209438b4ec5807e249a761cc6106ba12fc67749c19762270275cc64d17ee11cc5d344fb97621dea108c5d3042113e61d2839b18be2ee427c84fb05962e0c4e38c5880b7102402d83fe9b1f3ae463040b38166363a601cbfd180631ba760cbb317153afe5cc8e6281b7036c63146059732181275ec3571af938962e1803f0a2a1b341ce8b4b17420d6c17e447d98c2023423e8481168a05843064b259016278c5928b548913422485f848899db1a6471245c18b8233b23c8c2f30562346a377cc5b0e261e443774ebb916e2fdc3e94187830e33ba738cc59007e39c275cc35b08f90dae0b7826c86b30d641b542df863a281416f43b186b60ec275bc5c318513ad63ca8eb3960a042a758c231116e1b8a3e0c0c7154904fe3da813f0f813abe2e18d309d5b03fc2938ad6919f233c62f4e5197ea3942123c083048d3aae63085150076361a754c7f517ee) (ReplayFast.packedGroup 6 0x15fc034866d0c461432034c57f02b2049c2b686fd00d233e46da840d06ba1efc22a83cd012a356a235c0c705b20ad45d9891f1e7e11ac31a84a318b1143637c8da919360dec1b68e55053105661b981591b51128e01f8ec50db204941e48d5888d72ecc4b442b5804e2ecc2ce8a92828b228c44541278c5e391208cc16f1c71038e0168c1b057e0b6416e82cd0d1a009c5d980b301fe038c6ab85570aaa1b6462c40e3828a2dcc52c8a5701c617844a88af313561cbc251883700b204a462c40e387822e0a013c02701923162058c39d1b75009e013812701621b6462c406f813a1884317806e81630b6415f82cd05ba04640718557028a038c05680b1004e0db416c82d3057e0b3479c859317661f0c4b441458d1a28ba071c0ad0162009c1b6837b005a0b6416982bf059a2c9c6888bb312da3ce41fa80e2823302b4354802706da0b4c15f864d17ee2fd413a8c611aae0b7405980ff059a0e742a885bb0b7e065c362829d056a19d408c850d071a0514023846b18b51546169879081c7017c071836688d72c141f4432790722ecc5c74095815a0d4a013c0270cda025415f82d905ba0b3434686210f96296452b802d176626ac407857916aa2c745c74095804e19b43108ebb0e3e31840ed8c9b016603fc16982bf059a02540618c58812b316c5828327004e19b43108cf902b22fac04a8c58864f36a425f83270afe016c2d68d56864f006c14f846b0531009e0ed82d30166009c19380ff179a31840528760864f35244b780b102b23242013c027064e02cc62d8b0501fe0b6416982bf059a031c2a888391e8e2ecc6ab85ad12d238f402d8e8a8aa331f47398b72804f02cc07f8c5b160a009c36b8d56864f02cc07f8c5b160a009c48a85f501660c9c07f8c5b160a009c36b8d56864f076c05980ff134612e425780a71226245c62d8b0515f60b4c15f82cd018e0c9c1ce8d56864f2a5c02d80590afe1ef4193855118361c8c64545519aae12e40388551126e3aec49c8c591c4a2e4c30a45f598c239442fa49a3922a33e40ac862f0f7e025462c4551897e15fc69a86c508d702d413a846b04ed00b60168c588057005c0088c630aa214ea013c02b004d16662e585990de5251e41a8b8e8d5320e469143f39346311a09dce0b18b6316453a83f2824304ec0908b7e836334540d88ebe85f30be433f85c90d51225e6308441128d05f62a9817c9127224c44b846d1f6d2cee59d8c5a99c3172c5a54495892a1f7a661cc5f160a267c3f44b2986a614b45944815977e341236ac531014a0dcc36a436986d235f40b0881498df129c3a04c6986b62e82593cbb310722c9a447c023003a2ad4630420b8416223a183cd53060d2f6662f8a3517720ce46334bd382b6058425c4b719b96317a5b5ce971b7d29461ae893a8967056c259454198b200fc28a8e670f4113ce349854089e313cc27882e0944f023413987d71b0926e64a889b8865f0eac197494398c21a945768d6e90ab020c3ee477997ee3cea311c66d0c4634e21cbc023003a0e5a37ac2411581178e4df85e285af06f40df85af03650b1616282d70c151a7e188831f18d91a3611888c305cd18fe3f38a491e1d18466308a370d49089e0e78c5b12ba29f458082268c132ee45c1455d9dd23bf224acb6b16e231ba23ccc63086618fa087cb97021d0ffe62d895d0de9009e01383fe816702cc6ab416b9bb205d2059c0b318c605ac2aa85570db231621a7cea11d46228c4548c6e82d702cc16e82d314a205ac63080c702150b0e5d98b5484f325545d9883908163abc2e1889f055616e4213837c82d70b4c16e80b318d2192c63140b38166034462c412d9772330a059c16b119233840b588cb1186247c0ed8c59005a030c62d89550166031c2fc86ef0e2612ac36784790ef21a7c56b88c911962f645e98279092a2efc09682530d1905ae0ed8c590186316c4aa80b305b2031c41c8bb30586031c62c88391a46299c0618c5b15aa2ecc30489550192033416c82bf1e7e157467c8add069e3d1431a803f1a620f245a581d50f420d7c09183890db23bfc6ec816a8587317c1d3848f13ee31d44cc8c831d6a3abc1618045014e33e46308943144e18444d2455d907231645d98d231e7e031c53380c318b62b5416982bf0c6a00fc1e583c908260d7c2ae8b2b10aa391c3268bf508f9157641c8c591766348c79f80c714ce18d401f83c905b20afc0ea855d06b605a436c455d98c215726b8c521097a36a204ac2d3057e1b6405680949a131b5c7084ce1839e342a632c207007a1bb2276c4ed1a9d1cfe76486a70e7d315e06486d90abe2d661ad89c296a3286451484d7127600f462b81d702de338258fc39d09a1299e28a8c610a2e290456e47c398ca1d5e0718d7112d91c8660d87228a37027428d47118cca3522059cc590165181e4bb8d08816703340598c630e4203242fac6d71aad0fd65cc85f486a30d443e183f48adb0ac4396456b9732181a2aeca4115ad0e5e2bf835d072d14be7618a9087ef14bc6364211824a0d4a059c72105a60b3406382bf1e8602cc408880f10160fdc108855d0cda15ac5a8455d857e031c16682d30e423d0c0598811101e202c1fb87110dde342a108c80f10223ce44058b410aba2ecc41c86210421157638886ef0ba62b5a1fbcf39176620e46a487570cda18845a882119d76)) (q (ReplayFast.packedGroup 6 0x3ba476b84a7190d129670483bb190e1cf476b84991422083c1a18ec91da612940138494894b06b41eb8e090776321c39e84991dae284476483431156009c552843d18c112564558e090776316c3ca821314fe20e46fc88e51266237c49c8347094a177c3a08e8f1792067c6b186951706200c5db886d092904de09b8089020d1f463528c5f004e1f444558aa5087a31823e8c6a5196220e45d98b828d4b06c40d683d71e0e137c39e84a7190d06c673e84a710b60f5c00586a50fa21a940d88e7d18be009c0038aa518c11f4615f8ed710ea12641a18a11041e3b2476988ab1cfa24dc53f879502751e5e76e800b0d4e21ea39ec00b1dae21d20d8c6a518be39f4253885b07ae002c0d88ed710ea126450883431d92084c54a47259026145c4a247218f2a316c7058a7500851a96253885b07ae002c73e8f0709be21d476a8ed71d920afc353887b1dba06c41148d690d431c84631468d8a8a041a30dc66d0fa5161e41989550b0d17d65d88a92893f1c9424f45df9c421f4470f423b802608ea29ac08d0c9612ea266c4731d7216fc1a944bb84722e9a24fce310e79115673c830302da0d9c2a28454884704c43ca8c5a86d72e5c671436988460f1a18cc1310f2a316a098c1310f82318217fc5df093d04c65e6813085e323cc67f41b5977e381a098c13118be0bc463081b50f3629045fa8bed12ca17e2178c2ff08661994117868d0262317c5df81b50f3231641788c590f320c64325879714ae2f7c1b589e285e30da460082f11ced0da60f388c915e62fb218cc1b50bfe1e5c5da42ff8262264c62f41318f2a14c40528665036a031c0988c5917ca293417f81310f3629344d48e0285ff318417f8665045e192c362809b176a3a4217fc023097504c66ab839d018e06d43cd8c590a622f9405286650a6a08c445b8bd717be17e42fa853117ca029433284330c3631840988e9100460db418c8369096225944c284cf098e133433d8ac31c7a364c17f45f5895e057450e837b0d8a0a4c4088bb3169d14d629a8c6114822fd45f641318a621994150898902621aec02980ab0a5914d636a82470a6a155c72d45358d2a38420dac1b518b10f0e62d80571a4d0da6052802d18c22ba44c088c50d4a12c46cb8bc686330db40b084b085f7316c052831d01720f0a178c21712ca3184219808d173d085e325898518c106d63ca8c5b18321ff40da80a50cda355c2e18c010f82000463082fd12ca317c2fa8ec5176625a20dacd570f2a316c35083871832306c052866d0d2a34840b782fb05e21fb4181822f0ffa2a9c2fa8c5f177e1fac2e1855f0cf600fc6e181d3035e0bf436b83691c5619140da85230a6a0c6410d8216836b12bc0da837b16a62c8431647eb8606112417e8bda8d432f745e886a10fd62d045cc8b328beb0edc2fa49138d2a393a226ca410899026662d80c3063a026217fc5dd05fd2226631843f13910d461a8861c90df0d7c4c6867690b31e5466f484998c210cc55a47c386ba170c70247af9fd231844798ee68f23248456c475795fe2ddc6a7472f8542130c6f946eb94ae25ea371cc6b0dbf33e463146cb901e3a32346c64b0d2a152c32046358d2a1baa311cd4f10de11b442c44a3894631822fac531165116fe6bb8d8e8b77316c50b898f06f916c662d878f0ed227da1ffcc5b16020ffa23ccc630c9611e201bc353006e30122cdcb0515bd15b60138e408a93155c2a4456b86061b8a2adc69919e9156604686de8aa31a645384407880e317a29ec433189114367d58c5f0f0e227225dc01d06da12ea264c2230991071e0e381d2897f05b478644a38a2a3cc209ac139009a04d2235cc631946398a20cc419082d10de4ae843688ab00e408344378e3626ba1e6c23510910d86630897917ea0d8207cc13701f10d8e41e8a7886c33c3c3654315807e170c28483a502bd017e21b8a4100be36a2187ca591196248c3d78adc85b306ac17142d3803a24b215fce8f0f562daa15aca11195509e618a830f111105661798dd4824f18ec67585b082332c1458a40e38032008468d406f8afe3b641b3402781c60b4c16e802700de316406682d910722ecc7a081b281c72e64193406f80de2e645d985f0815b26543fc406f98b203446ab80c318b6009c16c82bf05ba031c0568bf514820e740378c3517b63abc70b85c3007e05bc05d85b90a7e03b413c835f07120b4457686cc815b3184037c6a91aae31640618c5b0192009c16c82d3057e0b74712839d0a2a2f6c70b85c3007e0e241e48c5702de09e41af8eb90a79009e0138c6318b2033406486d71aad01a68089013143228ac5e5800316a1017e25f8c60805b1994219872c804f038c01382d905a60afc166846b005a0ad40938c6100be0b4c59587790799017e14f896d016a276a016c46b01c6009c05980ff03b60b4c166806918c22fd47288a411e7618bc03781271c32056400e800303b60b3416980e308d601a46308e5100de143c5208bf5004e00b416c82bf1c320d7c092836106c6156c0568cdd0b12243c02f82d1023102b62ac8b2701590f3605c8c5a856b1d5c2c48b2682b32f4c1b3412788d639445d9856b0aaa155c36c8c58815b02b402f4069856a2ecc04a81db08d60ad40718027005a02cc16982bf059a03fc5d980690b36355a034c0690b122c9a04acf2110722c9c79f82b080d3) (ReplayFast.packedGroup 6 0x14e62d805308bd20b66ee8a1e8cb306ac17982ea810b028c21a8084855f027432c82af052920ae4aa88210815207662f840f0a42102240dcaed0a12204a253c4a71b7e217465f8c6e90070d7c1e347f98cda198c5ab47ed9b6e2d9c65247eb8902017456747e1943636fa3e8cafb15ce2b8a3e2ca1b19491e9e62d832916dd1e5e0ce8d8a89f33abc05d8bda883b13e4000850101ad015e02b88828837009c1754417882e10743624417882e106a355c6ab0685116602b84588f1b2bf45278ad68e633b9426c431986321cc208bcc5b0f2a045a1ddc3bb1b7e217465f8dfc8f0b1b8474b885d057e39f46fe477f8c3633243d58e7c83631abc0d8425d8d4a1aac43a834304b9010e37080428efb3f3c433474f9f9e35ca3a0cfcf10a11cf658d88928e472c6c7dc465b8cb6224a390c65b1f710f861f08ed48d630f8476b400b87c2002a1ebc3d71da91aae1eb8ed68d4b0f5c0054347868e1dfa350c3470ff1186e1a38ed2894f129c3be455d894e216a1ddc3bb0ef9154634c89b51c8101be0378c608a93067478f436f86de317a28fc78d1379146e0f389e28a33199430d45138766154202fca4d00bd13fe0d3854889e7334463144df89e6318a071c01f01c5125e5cb8f32892b39446314397949a146a187cebb18c50bee2848a6685f30c2428c42d984623b7a01ac39f00690b565f78c628207040c62c42c19b12318a093c12718c50ade28982f885370db41cb422b8456265a134ca391c05064e3678044822f064c62d40e994962eea048ccc11c1100de0748c5b01363e5414d809b1f2a3a6c08b82f7007e024428a80370356170c3768b4b056e170c0d5803f01363e5406880271a0e08a40468269124e371c21885be85370c3c21c8839106a20f44f7829b0ba6204a08bc09b1f2a296a048c09b1f2a03a462d8c6114822ba4409850918c22ba452080d3007e0bdc04886d2806f026c7ca8e9b01d2316c04d8f9519760b5452b8a5907520c3c16c8387039a026c7ca80e918b60bec63082d500f6296452b8cf90b5216cc70483bb10b60f5c4ac86d9058200dc7838e8f1d2e3a6439e83c5195632cc08b42d98ba629f44d089fb13ea0bdc16c443998be2ee4633430f98be18b438d8b05177227c43f042d581363e5434c80e918b6204c4fc89f319760b5464f8a5b05b10b560748695197638241dd82c11e0e0bdc16a8bf70f7d0bee34c8e2d1a8506c643a81b085b32f6c0b78ce285ab216c1eb88b104861e5c74783c51d2e32ac74c811685831a546978aa518c10ade1ce85c31bd60ad65b680630f8631ea14dc09b1f2a33b474d411385ee0b62074c0e901363e5408981ab0f66026c7ca80e90226030c14d8a4118c2145415a82c1011a00fc3ed42b581363e5407481131976330214dc69519761764660425d99560f120d8c2b50789044e4128b9b170903a608980c301363e5418e881d111a20fc07441179dae0d0a089c8b705ee00fc061809b1f2a044c08b8c5f01321cac12e81b10356170c658839d087a1ec45a58c61140a143c28a8c3284bb026c7ca8c5f05aa22dc0618bf70ef206c47368cb1144604f467c82138a620bea0d8c83901d1045e04d87a31f29044e0d8825d05ee030c71d8113022e142410988390f4d0976630825d196234ba12ec8390f4d084e4488699108a0e9421c84fe83630bdc01f80c30362145c57487db011a31820d8c79505ee00fc06185ef0d62317c29881b10f2a0c3c3a7851e836326ac61a8c611212044c3d381ab0b860e745d28e708137026c73e81ad07ae0a6c04d8e7d035a0f5c1098499056e026c10984df093206c424a825d094e345212ec1ab007e170c20282f716961bb412e8e7d035a0f5c35087b318b638246fc83471c42387c5928d6310361f34480880312ee1f7a24ac1b10426137c7838bb910722e0a15bcec91daa28442538d1485371e5c24c83431cfa06b41eb8ed7094e345212ecf070bbe3c1c16a82cf185a125417b82db056e1a5463180a51b860974455877905362fdc133803f0b862d2c13486ed1cfa06b41eb84a71ace079468a8e8f0d421d043558ea31d9a22a44518497181a305c3528a410ab91a964138c60892f1a5463184970f8a318467c8f268bbf20e4304455d8ac62b6224ace7d035a0f5c70483bb1a2a1a8479188fb092a1c8a15bc6991325084e04d8e7d035a0f5c39e84a71a29026e04d83d7094e216a09dcedd0d4e21ea04dc1b100161c840d8855d1d920bd42ef84df1e0e22ac11486a50362126409d831b0426318c15b8c5b0186026c0d8821311561efc5fb8c628abb1e5c26f855d1e0d1c8676a887509be320c78346e18776216a2aecbb912d1026e52086e318c2145404680a51d861de459a86e10542026a15bc93710420ada109c1b705ea1a54319882b18b62c14059413b842615745958ed70275084e63182131962316a350ced70d411a962ef84df1e0e20b430481b0827704ec350ced3041d177e76481b10e7a177c350882517722e0a350c229111a38241dd885b057e35a435045df8f0a084c70583bb10b63a641eb800b10ea21ec76a8edd1d9225444558df90e4226ea2aec8ab126e157424689b88abb0afc253885a894b3b74353855c8363317c35281b1035a0f5c25281b1035a0f5c2ef81b1035a0f5c00587d11d923b5443a84991422129c64345df9dba1e5c35384991dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x192c479869518c223940ce843305ee20342e586f291e7389c630487b8922424c43d48eb92ba27da473c95706cd1d1636c874491cb04cc1208d6911bd19765808a370cb9237e5cc8e56919b14c4052813490db2584583886c8c8f19fc323863a91570d7c1e9473ba1261cea44bca6915ad1e363c7878c902f316c09988169127286c5b547dda00a1f7464240439436010a43dc603211612b439d856e909f419c42748759f52317c44e87770cb513ae80c84ea89fb13f4473486b89fa41f242bcc0f11cd213e607907c905f402c80f4779a01223323a1d009203d1abe357887a8d4b1a9443a400b801621d2318d0bf11d5186e85f88568c074304475438fa1820e3a2b7d0c110ad0d2656b834915b113fe57a8c60899b19345fa84cc89b72fe442743f387e60d9220cc00f1b550cae64680751ca50bfe19582fe88032c14200437f86fe318220bc419082d089e0e281cd044d08b626d8c62810b08b4042434789da0d1a11cc23909fd00d600680348a03180c3c444ed894e186a03ec07d06a5010e0218dbe89cb2ecc41c8b8a89930d6c08744598cde22e21e1c4ed1fe107b651281ec861f103474242dd8a0225f211fc5151b0d04ce11f82dd18c204cc6ab81b7148234bc48985570aaa18c418d8c590db20bd417542dd85ba320c11f82dd18be2cac1e142dd85ba08fc45b8d571a5e316418d8bf7061e1de4417851509910f0e01383c285bb116416e8d570d2a067a22cc1331aae15542ab8695036e21ac62d42dd804e092653980b2847f318c18d81331aae33ac0db823f0492317c58280b317fd0926631831b036e009c5ff423f9aae318c0db813319d615542ab886b18b507b64bb84e50add04ce6ab813305ba385c4b48bb918bd04ce09982dd1aae385c62f8b050166067a099c2dd1aae123462d81331c2e317c62c80c3125232c46ac818d047e08f450285d91a5e157c0008a5918c213ec1ad89c28267318c62d832305ba355c0db8c5901860bdc6ef82490496170c27c8eaf031a157c3a1852d0b7207b475e813285bb355c34a82dd1a5e2a9463040a18142116209dc00b027517be28b85050bdd22460538f228a47148c4cd42ff8cce0bfa440c0ff0a4e042a277cbb309dd21fe17b866a8f133ea462f8e230f11216e04e84c317f1213e62f89a512cd20be3718ef8905b3b9430d8731199115362a68dd68eaf3e7c7d98756901b318401f8e6e8f4f29043d38adc889f22dc22742a59de60a9477847e1804600844f547dd83d207dc42d47cf83fe085442d47af8032006c4f547a797f612dc60585628f1337843bb85908efb318c45b8ef6861f318c60d830e8803317c07f8401152d1cc67658d628e4301ec43f8ce68dcf21dc4408b8a8c83195c32046cb9b72107233cc6231fe118be74b87e088473b7421146218ef20e5a30ccd4f0e9d180e71184668b233e742c844239992108a2fdccc91b7117ce76887308b231c8c3be452f994a20b228dc07b08bd13963f98d1c89bb157c2dc44db845e180a264c85d045214ba260cf07004d077662c8927128a0d4a095c5170a0a2b82025c03d03ba018c0258c5b014a04aa0eec1dd03a632dc41f8bb9170512de5208bec896b05b479544859dba1a9c6e744678f0e3782231c6a71541108e772841d8d4e27a2178c2f118fd0ee63c183859ffa40121bfc08d0f110c66190895105290b7e21187be842f03fc5828afd17c205720c2c0931dd9060e7508ea31b6213245b341439f3a1c8202bc05900ad04c60e8851a81bf12c467284b681af0d941e0880c813f2ebc60f87ce80a33e7c26d40258002009462f896518c201442808695074a027c21d892f18b62c14059819e813f06dc06f85571c210146012869518be073c0f181e70ba6213c1af809f036e19e4063897b12ca114c56b84e501fe2c14028409f83ce073c2e9842318be2b5c07f802503c61d742298ad90a2e213c1af897b12ca01466308c5b08662f9c25e84c10d2a0ca433282ff014a38441178897166a1b5c16f857f00a20ee43d381430dcd009662f81cf03c6079c012884f042e078c0f381cf109e027c219898518c1027e2a586950bf5009606b8025013d035e62f81cf03c6079c427409f8666317c34a88ed1c223182012cc5f177e009462d871b1985009662f85570c4218c434a8001004a119c04f8c5f1326108c3138557105e108c62f800112ca114c06b8c60813f324418e85f3013e3962012cc5f0aae00040e781e705be174c3758965130e04c4272889706a600942c983c88263079c0e786950aae000416f85d318be267c36586210c5e2594630841d0dd6261c05286310c32060c4b28c6103ce073c2e980010a2e04c405087dd08c6137425a413182622c442f94183890a164418c80ff06fe0e140c287110172060a2c8c54b0c4e188431886cb017217cc2bf85910771027e04f8b108263079c0e785d302622b622d5c8110e210b7e1d585ab0aae000431382df18be25942ab855f074a079c0e785d3130e04c456c8517112d0b7e64882de8d97306c36540d78a02035a178c2f10f5d0f7621a83dc90db2ebc61046a18d42329463b8d5090cf25d463142e585d232ec172419398b61c6c0c98b3a90bb06842e1897290b735543c38c5e857f129c15f8e7c90a30a8475247859d1e1e123becde10efa11b47d948459fce29bc7f448338f2a33c222fc03506a5) (q (ReplayFast.packedGroup 6 0x124419fc60311760cf62b78390866b418c360833c84870cd483186c104860cfa449cbb3053521ee52b8a5918a1186e83186c110ae213c30d433f917622e419f467980a219e23a0c4ed1aba1d023efc9e1198a174239dc49110ae186a39bc99f14121c220f6c73703fa07b2200cfa9080118c64858b650fbd186e31888bb0c351cde7f38c611902369c0f6cfa903da317a105c20b1105174683186c110f512b662f85d1082210221e1c3c30959187e19089551399179e4ce83a88a53179c627433d942a4224474873b06790cfe39b90890c3e0e4219ec61f0e6e0e4219bc33d067e2cbc19b85288e674224399487b91c621ea021cec9008512b6802882f198a12441218603095a15bc62188ba8cbb07e410a865c8833005c0d284188abb157444980888c5f1e14370862e8e77423439d4733a11a1cca1c7d08b071d22ee845873a9173419c48347239f3e1c8a30fd0930c3d180e84986028c63424c3184737a1261cda3bcce330ef11d063a087788cdf19bc3bc48b59c6622d2459c741116921f671988b889db1d0445c420f89da083a3a7ccc9041d188e311874e854f188c7f9404380860a9a3f0ca490fc1081e675820681af230406b47b98d2a1ee228dc51b18c521ae41c8d408c8f191c63147c591d6316a3bfc7c50159010e021877e90cf25c42e38344906332ac0d88874900b1a5c08547ed976e257a1e3c3c70b322c3213ac2b31d4e05b413a47e798c2301c46a47b98a961ee2380cea11d4636c438047e58632178a3f0c7e50fcd010e02180888f730e743dc47d398c210bc794405380a6316a3e7c8091a251ebe7fe84c513c106d64a88c5b0b6206d23cec6690bae0de402d872c864f2e5c193475798c22fd43ce42038d32080a0a3ce0b18b63b340a3474b9bc216443f087cf1712108a310cc6317ee18843df471589da3b9229bc8350a6d0efe63188b117ee202468f413d98c62fdc09e4325864a0efa320c6430c811b2e1d48d228ce313146fb466185e6009c6ca40b3816636522f8cbbd153d17b60038e7c84df360413745879cfa13b476482a68aef00640108989195e2a421b6c31b045226b2144c27f0512276a191cc77068d03661bc86610aed035680287af1909017e1b6805e8143316c19180d50141014e06c80528b0b01d41b34571907e20e42c24549914e310228dcbf11519130e1d48d4a89530164384449b9d92286451482a50fd906d62c381b488031d5c7f84097977e025a1dac8050951051e0a3849e866b41a443542d997720afe5cc85f0854f10743658a87068d0a6e5cc882517150a6662f867118b5090e360885684070bcc24d41ed99023a1c50c88b311dd04ce4078bbf0e3625742f640898aba0afa03bc20318c602240f68243013201dc12181ed0406318c5fb813306360bdc0ce8da516260ed469b87d3140a19b404e8b1880ef29044ef8229195a204c04e866d0a2e06144df80770669090e62f80890406318c520851a83db02241018c6302660bdc0ce8a4113be10f4114851b1b4a090c5608c5f1a0e034c28b803f03da0e742cb829b136d07b61018c63011210f46d282f7033a090c01f8a4101a6145c28d8c5f152a0c6c16c810b0de62e642e5810f16961524781815b03de07c4200417b807e3222044c20318c62fdc18d81ed054e04f4630808900420064261809d00f600d428a8e9f08be28140bd8298854f318403d81ed05ee080c63182a70666389401f85150b860e7440683c886672ecc6318bf7172e348c4a3883d0ba6347c45e8d3f1c26260c6318c4b17ee2cfc3e442a783da080c63085150e2a318c1998d0f054e2e647548a57167215c238ac6f30b96043c5288f028af31ac41a141ed98c2080c6318bf702660bdc0ce8c5f0e960e2428d8cf914b2295c03d809d09862ec441488310af207b401f851517b6138c0b78f1b14623adc2af85b3047a2b022bcc20318c6317c28d8a5719f215e45fb82f7033a357c79d82431a7e030c38a8c5a9063080c6318c5f0af20e9a3a5cc5f18c2080c631813305ee067428d8a5914ae1d2c01f8515176220c42e1882918ca1f0c4db832f0b660e8c77148318406318c62f8579074d20a65cc8a8e8e97080c6318c5f0a36295c52c8b971af5146e1018c6305ee067428d88668af3080c6318bf705ee06745268d370a3703c41214489a116419c83b848886ef0d4c1ee83768913215c24444e398c2022426184828667318c43e82a79c9620c46318bf71c9620a468f429b8406318c5fb8b990fea2ccc7238333117a22ec1188a9506362d8c1af82c109c619b459c8b8d171e1a0c34785b30b2e20c43a58a6d10ca00045618ac90ee2318428d829b081e0a9a199cc630f7e15e41998a5916721d2c5c7487d917a21f238acc5f160a1c542be48e58d32343a40bc599078d20361af87f517ee391a3a2cc63149a345a30dc61b0721081e2aa85570e89080e09988f30d2e205c40688e5033a0bdc18d8583018e042c580868b0cfe1a545828c5f0cca2404484820301fe081c104820515da0334379887f021e2b4437c81690a59242601f82f7033a075c2e586f29203204c51f8a4318a123ce09982f70de9203647288f31202318421982f7033a1a5430b880d0b961bca480c13305ee1bd2479c8f318c22394219819d05ee240434a8613101a172c379490182660bdc37a48fb8aaa155c6e348f398c2) (ReplayFast.packedGroup 6 0xa564f483230529097e1b7880f1766257438d85b1091e187439b888504be181a1b7c95d18be16c43014347954a04fa183d02520e62a4c7ca88b2852b0d1c4f441c9807e0bdc28a80c3188a1494686858306b620fc21b8c5f021e398a0aec13f104e316a0a2c0a911bd04fe03b80a918c20dbc09f814502ba0a5462f8b01146e2c5c6fc8089180e3b747838e8f05ee00fc0e480a911bd072673e8c6f060e108c3bf8ea11d463b2c4ff8a13018634f43ad850f0ac233043a9894310a60724401436f80ee318c054813f028a04d470487851e0e3a3c1b78e7d1bfa3b741838df90efd0dbe05488de82bb3b7478380771d1e316c7058a750f0a057470587851d1e1eac2118df91b81057673e8c6f060e37e43504145828a05740548c61176632745c18b01146e20d45348ad682bb0bdc63081450f0604fc7f380a91e0e318c03b8e8f18b6382c061831d0dc21e1431785830686097441f8cab0c121cf47d5850120c6182462f80990f0e3eac62d831d18c609045d986c112263cfc7ca8a1f190a057483986630e2218ac29880b90ae601341b74295946e244430488351b1909a63c68c4e844b030c1124267987e06947304145a0c640947fe8fe71e0e01dc63180a9027e04d470486e10f0a0974747862f068632ac39e82671f561404337853318be1e1c0a288df1cfa3b7463086c112263e5450f8c85200a20bc662833f19023a1c8089013143228a44778aab16ce33dc07a8df90939099e0548145007e0bdc6308609115e20fc41e88351b321bcc28b866b04ce1f6a0a2cc63027e02a462d8135863a030c17b81350b06317c41f8608826b1994120831d014a02e42988743052a04d42258144844b0c74466421398b6199412080530a5a084a09fcc6107b202a4285874918c604fc1138269196504fe63082f7007e28dc3a480c3027e089408a8583107e2ecc5c1422598c21d543ec85170fcd04fe3b78b0112ba20241ea8a6914fa32cc28b8225027d142e62d80c301520bdc6318bb312162e0a1ecc0770152318438a895d1012301c285803f05ee2ecc407886d0d620f6466b8b8d147e31cc4c2883f1b322e445ca866b12fe1534572816f0a9223fc5f1817511ba0df459f835111461d8c47e88d70ff50d1e20e88fb068d1b6e22586da8e2b316c0548c63046e1ff438a8c5f0e87030c18e86d51a191c5606182f70c1220fc18e82e88c4b182462f4183898e060a0d4c1a91b8d180e62f8815160a3732285c0a911bd057681284591bee057206fc13901bd0f665d98b8282bb14cc30140d59ffa3f9c63089e10e86035426b414582ba38da054cc63015215542ab86950b5e08dc38e40df8076104c6fd40a998c602a434a82410c4902a60548c630d2a3184658811318b6031c580810a815302a463184330d2a2da2054c917073a1c54631869518c202a463186950fea06fc0de852d16d102a617b803f0b8606ac27c8af10b7202a40d586950b862ecc01f8af102de30ac17b8077180e09044258ccd018e316c43686b1147e142c4c28b7d172a05d41a48144815309045b4844d0226112406386d90156034c4408517121e1b341ec809d10f202a406f47f598c2245c1ce871518c61a545cc8c070fea2cb41af8ac3048230fc18f831118c61a5412087151386247460e491798c61a547138916923f157c3d0491798be318c34a8c610482044c22680f08e2b245c6308c63035610cc38a4917931a301c5e7803f0b862bc40b78b97165924560b78d608427316c061821318b51f767f38591143e3f9c63089e10e861f74507413f827e1f62489cbb315251d3e51b8ae0805b3b3476587010a4200b2107c74f041e3b2c4894747960a174c685875d0e8d244e4ff8d6291f72c946a8483b98be316c5828bb9018e342c41e82988e2b1a54498823711f51a8638a8a87107502b67478dfd015a2c94350477f8efe27fc41d48b3943e22ca30ecc5b160a38a22b4c3791ae10516407861d129a05121f7c88d18b503ce62d805301860c745e286d50ad20fbc0798d6c921720fc6f149099ffa13145c3484792ca211a457c0c3018e3acc62d43b99bee0ee4417473190e21cc211ec23d140a157c634482d948222ba1bbc57f06ed1dfe70483bb105a316a398ce0918b63294398877e920f318c5208e4c908f29a468c441b85e606ac20d8750875f0bcc0d58ccc81c33f9c7d58f95143e321480280e1075e211a171cb1105c5240663181c5117a347a475cb9919d123a62998cc5190a23a21b1cc6317ee14dc1b188ea91e727fc5668a2b191d1a76609869c91d7318c69f8d1e91d34014640848883db3f9c200900503d912266e990630d82122201ec03d04420762330cc5f009a24d2124cb03021506d64b281b4833f0c6c3a8819f0cc2092245dc0ff1c391ac63a484c31965002e005855d8aba1ac2317c62f0d6117ee41c8814883b17ec20e43c3a022404c50c853315620f0a261cbb3098507b67f381ec89373eac7fe8f950d4e3b744f48c99093514be4f087432022404c50c9005156235442978c8489373ff46408e87075f126c1d747dfa0c611643ef4053863a014a459d063098a3ff445a88ba8eef3ea462f88b3116a1ddc50f48bb8a66186445d48d58a6622ee3d788ba8f9f335c3e7433f90ae213c19f45d1a0e61742301c8e3198a180a45dccc511711f7e29987de9173418c36088570c07))) (q (q (ReplayFast.packedGroup 6 0x20fc62d8e09113a204c3328b4b10fe1a743c2851702de15e40878cab20c60d7c6998be3165e358c5ae80f315ca05cc6fc834f116a138424e8533143e03d430c82a713c240146628c810486213c27b833511de41cc7f3837904b903ce005812d01da1bcc04c811105ee025c3e78665026a316c29b8cd70ba6204c28b8bb3170620fc48985cb1a6200fc5a58c6100f610cc42d87a11d8a1682076c1110356170c04b869501320e740058e950b7200fc578816f05ee2d2c376812d17ee01dc5d9824101e6044c61f80c70642356407680970d2a044404c81ab05de09042e1839d00163a542dc85dd007e2bc40b782b7086619040bd8ab9044d03b66308a411a8603b429f86cd06be0e2459680a996fa02a2096c099001614dc04b8e6d046222f40968cd70de631441f98c9d06be0ab2096c6951962212c62d80c719e104465d982be813301dc0058537012e317c17b8099074e1a540d581110016317c04c83a71962025a088c24102260b9c190883a8133002c62f82f7012e29346f68e6d01e2316c1188da10c1220fc6ce409780161d145fb8bb30a6e23ac48082f7007e0754005807711d600fc17b8bf717660ccc2e181ab1ac21bb427c816f0132290438f853f0326316c04b881b1026317c3b986cd06be0e240ba8b2d113e2d045be86ac8133002c03b88eb0b8635840b7803f05ee1bb40d5813d17660ccc5fb8c61025a0e741238ba11d6e0e2404c809d0c420d7c78d8231165a1c344538b7d0a8e1ab419088111cb230fc157896d0cce1a0c0888ab8825b318403d8515001601dc47581ab0b8600fc17b8bf70a6e2404199812d18be23ac51a8439133e0d8c6bd8a6904aa2e542f4834b08dd04b662d80c31b4204dc09685c1047907561d38cd718a22e345c18c5f0ba6172c41f82c103aa097c1af8985055b35dc087425f82ea2cfc3fb425d88ee116c23487db0972031c440424b8b661e82123c39d007e3c845d0880d0f85089e455836a832716541188da081ab1f740fb80d4825f0294097405398be2c1438d8b7109a226645348052828b075c1ce82b50fb104b662f8bbf0356170c01f82f707560e8c2af8a05070e368455d8c5b06421c6c5828b1f18ce330c4cc8a691e3a014c1da81d681070eac28a81370abe020c083813907ba361a057cae90b35025e520859f108d02563b8835f05a1014e62f857d012e3c72014c2f716961504615400b825a2ecc0058839015e145446f82f7007e01ec01480270d523cfc0ae8e67164e0254113402980ee2ecc005883900a625543ca8c5f17b200a45828192825b04b41ce800b004e318c34a80af05ee0adc0d582410ce60bac3218311063e1aa40bd412d80ee2ecc005883900a625543ca8c6318be2f642fd8b05025a064c12085aa80a7316c05785150016318c0a288391766091c04c805311be1aa479f8b27012a00fc17b815d044f36d47024053828a316c0578c63048e318c1208c5b086619940298ce6828b316c014cc5f001620e43048c63015e0514219869501860904332872119ce00a417a87b0827f28dc67940ab98b6092c0558c5e815f002c41c8bb3170601dc0058839027e2ecc0578f37007e0bdc6308c630aaa155c2d6859d0b5e32c436c84f918b61aa42ff87951d6a317c109839507021c4c36b8d7f1ad62cf447342139d6a317c3ca820f841e2b62057c00b044e2ecc41c8b828157199418e82f7176620e4120805712a22dec10980af015619ac732424b90721822113c13f007e0bdc0058c630482318403b86951962170c0d586ed089a316c6b08b4b0f2a3ad478b816f1b7a317c2dc80ed06be06ac34a85b912aa3184120844d176620e433285430a7e02a41c48c1505a1083e28b8b6d0d99015e33280a50c56396402b413f80162ecc4b440a9913e221c21388d2805b28541c787330679002e0548bb31706002c63180a9027e00b462d8b0119ae20d410780c718a9083e552813e805b0bdc12080c3063a091c174883f02ba1892005c13f00f6002c55280cd08f1002e631813f0866002c332820f10b61e1c78380771d1e02a446f81351c1218bc3c28343195639f40d6825d1bfa2ecc12086470a2a092c3458a931f2a196c1138fab1a660c1c2118ecd1d9600b45b3857f0c860d74243424b827e318c21989b0844f01ec0ae803f05ee14546ba85cb021e34c45a5835d0f420d9c1f683f1173a36a2107c07718c602a4005813f041e237c09a803f05ee2ecc28a8c5f146a2c1438d899f0872089c5a48b4d12c62a4c6ba8609138a313c2e58b95107e20d43c78b4b03aa36342f4833102de0ab41a58b0911ba217c318835f06d1089e62f8077015204fc005820f146a267c5828f0711be39f40d68c63026a38243c2825d1d1e18bc1a18cab10ea3ea46fe9063176613147fe902520e6089c5498c4f1f2a1e3c69988051fd239743a588d4844f04fc63184331361083e631813518b5072640a883d04bd057628a8c53099238fa0a2c24b0779002e03b80a9101204fc631815d03920d1c063800b1602089c62a400b80ee02a40ae8c63027e05140e4834706de1e1c06680c701923c1c6fc8e7d0a2a11e4747855d011231bc704820f1956002c1e28e9b1f2a196c66b9063098a318c2198ffd06de2024812907304be3eac69988b50a6622e466286650f5e37847f486b1130a0e5437987f70216043c1bd846914f5) (ReplayFast.packedGroup 6 0x316c16f871b05de0be462c8697046e03444e342f997720c3217bc2ef18b20bd406880dd18b607dc0fc82f71536123417c8c5f0e1e2c1425587c71c750be66e88c5885ef0bdc62c80d10d2e08dc4e342f798b206ac06e8c5b0e1a0bbc2a38895114e3aba177cc5901a2037462d869701ed0b7e4568c588597002c046850505ea30a465480650b090b1e01f82b5921a14fc2e2840481ef0c844aa858e81bb316406e82370d2e271c295875f01ed0abe6318eb909e5097e3538edd1d921b841eb84a504bd08ce063879505c9058e58286eb112d05066318c61037a002c11982b50ab629048128f0717ea005c00789df0f7e058c4468e09029e0b6462f8787058e3b8c0a085d70b3a41cc27982ca8283002c0de8c6318c208cc15a855b14822fd43df89df02c6053c00b800f05b2317c1638ee30f0e223470487c9204a3c1c0a08593055e13cc16542c78b2e168c0a042b99482350a15ac1bd029e3cd20b1cc6115d2058c3c883ee828306f40a78f35037a0e746308a4117ea0ad43e4814f02820abe8398e491a522e6453b416398c2110a0a0c00b046606f41ce8c6114822fd415a87c9183622347048c5b1e0e13cc163814f0572409433687870b52350c165857706da058c2878141055d0b2e76486e107ae12943538edd0d5e32ac1f18f950cb6318472f8ffd1fce1e1416c89d11f5627a43ee8591143e33143378c850a0612248028c8102ca05ca163d063001606f40a7839d002e08cc6308a4117ea0ad43e48c1b057240943538edd1fce1e1c00782f51d9216e45cc87b30a9e316c70490731a861b8427987f11f2a0f5c7fe809b094a3cd478382e1187e3b8c16c8cab018e0c843c28fab0a1a3c2c41289d108ce22544f4866f141e1f7450f88e8857306f4119855b173220e45d98b8e856b06f400780130d2a2d6a157c16f17322cb20a7c5c31d8902ee05d814e855b002c62c40e581ca1aea14ac7b711761ef213cc5cb172e071e5cc803f038d098e7ca87870136227207cc0c301f1097e1dd85f2846b1f1c081412b82561f6a03ec23500f9097636c810684ab1a0c17c424798c21d743ca8cf90bde13fa122c1690196041a120c3030481090e0d082268483172c01f893e847b00e47974227860600fc2e18ec51696247c0ec42219cfa0a52109c2f51d5e13e45ed803f02d2170c48f41ed81a222ba0e3c3cb0a1e05b45a581c704ed075634a884a832703242d0415d98c214141bf4147811a0c243288272825b124409641458a0211b46f0413d8f0e22d209bc6870bba14e2096c38f142a1ccc096402da0c61b0401641358f5e0352096c56f0721044e7ca8fa9143e382c62f8fe703da127c0a388f281ab287c7fe80d480532bb42848ad88017002c01484f5001600a4089869917662a4a089cbb3001600a434c8509025a00ec089839b08260f2c2e58b8c8227002c0148c5f0226002c014869718c6317c34c83a6825b002c28480290d2e318c5d986910d0a1a6409a839b0a4e1d1443d82c10cda04b46978229171a23945c185cb107e0f9c17b803f1a622c4c1e58b4b03220c441c9412d801600a434b8c630d3221ec160866d0e8a318403d812d0f4904d600580290d2e318c34c8c5f02260e9a096c02900161a645d988df171a0bdc01f815d19c1044e34b8c630d32345c52a8a5307520a42088cca10f0e3212035c4d5096201b4035810680ef2ecc1c084a914c100a601480771ba2002a03bcc6300ee044467c85d880ef002c3408f05034a10ac03b41118052002c1cd85090ad901de00580d100520e6c2848e40805301dc088800b1072317c5dc81170a5600a407b83a50bbd044600580d1005209044e3811318be2ee45c14073844201ca014c111005204b441e83be825b2e5c62f8bb9171d00a60148c6113be0442014cc5f025a318c1d3803f0016318c06881ab0b8619dc1d2880d005104b60888c6311623bda088c2290016034462f82f7026a317c03b871b0222318c5fb8bb9001603444e3861f110620440968c5f001603440888c63116e044c1d3412d825a14646a4412d81a2317c63189c7177204b41d3413598b62afc3d881ab132504b608b8cec8223317c03b8c6300161df45fb82f702221fcc0968c5b157e08c477b41118efa0bdc09a811104623bda088c077001603443be8681107e0bdc431861f022104d662d8abf04623bda096c0d10d0220fc2848bb90e360c3413c861f16662cbc165835f092d044662f8b0b0e362ee450086dd04c638ec19c86b505721d9416387c70f1503ce40886ac81db09042b340ab846a2cda04ccc5b0e36187456389ec806f0ecc2a8400b801600dc41c88b701da31845fd8a41120e09145ea82df1816304c04c80ab089e3c245d58b0915f61e9a04cc037001603b46308a4117f622dc16f8dbd120e026401380f305ee00fc2e181ab196213e462d821281e72ecc4b440ed806e1ffc28a80370132009c47582f7007e170c0d584f90289026603b803710722ecc62f811700160a4445b80991962241a04cc077006e20e462f829117663bbc08b80c318c2145404c8037176625a204cc2f7007e06ac65886ed09f204dc03d83330f4216cc1d5823d0f61025e5b687a0806f04b47fe8111007e0bdc73e80990f0e01dc005853717ee2ecc04b8f07006e409474780ed12260e9c66b87cf0de62e0c09a8f951f56174c76e85cb172a)) (q (ReplayFast.packedGroup 6 0x2d9c1c48161044205d422e82291e5905d6336885a82c3334c28a808d00160f4c619845b08ea1b64083809300da325c61c8bf880fb3164114816118c61eac63082af011a0bcc5098ecb1d9a15fc17d8515090634ac1af82f900420e245c489770e6a05d42e5887f0e52236c0d2807c85f7318417d864d1d9a3b2c2bf800b055e02341798a1306121eac17981ab05f6096c5ed430993b605bc28a848306be2cbc4bb83891b0d0bee6308ecd1d960abc0468f2882c30abc630800b05e608dc28a8160855f318428a87ab00161b8c2198229086210d462982f31d463a8445188a91d9a0abc005842f0dc610cc6318229086210d462983090d520bec75c87c91982316c4098aef15ce185217dc08d15120f72157c03f0646244c63182af05f60e9c62f43238db21b0a184c1ab029e00fc2e1808d05e610d41ee8229044e0cbc22b8123174e097603a825c860f2e041ae840d102d0bee01f8ec502d216644ed8b810d890586630864b011a0dfc240816100f22d9a17ccc610a2a3a6c5b38c611d963a8401f835d19de31341e3419598c2193c139819509010bae0b0837e80bb01741bf42d798da307420f8522856f2c14534810a84d3293463141ed949a13ca0e4cc610c9610cc24041a98a420fda0acc2f505d609a4516407d8db20f7403e40af801a005462e40ad818e1e54170400f856e316411b8993015a003c00881a8815b00cc11b81ed18b20adc16b8c5b05f22ee438d8993015e0e9c0058ec91ffa0a9448180ad1282364429d40f7846e314c6e385531b2102be063878f0f2603dc0ac80010e1102b683990631c121b841eb87851422264c7838cab0362237c73e8c5b204a072476e86a70cca27444f485fd0e7a31847f380af1bf23e5405681430b2236dc3bc87df00a20f0a17cc03305ae316c5828c59046e09a456b42d7856e2ee411b886b17050ade0d582b718b20bd411b80330f66316c457875d05c10ade63082b7037e342215bcc590f66318462c8c5b046e00cc70885550aae1d7438e41ed98b208dc152803305ea07b415b82d70cca08dc0198e111a1228ec2aa8557037e18d438e883318b50b5e63089c705f60be462d8eb505ae0b8217dc2f515fa175458b82d90c5a145c2e2803f03562d2c69286cc85f30bd411b87b10c6a06f40df855503650ade0198afd018e2b5a0f6c2b718c207b411b8bb9138e2e0a15bc2f515fa0234078803f02550a960fb8c5884272ee44b440538236223402941f7823632c402941339fce3184152852e80a7014c62d8133046e07dc08d869504260c844aa87508427317c0e781c518b61c6c58286cf14b9014e62c8c5f0236316c0298213046e1a5401981ab0e8d084e62d8c5f02661c6c08d8c5905ea08dc34a81d103ce06ac17c8307151507de62c8c5b023608dc34a80c70f2a212a099c11b0d2a317c62d8b0518b208dc059402598b208dc62f8c5b160a046c34a80b30236316411b8c5b0d2a317c38d8bbf03ee0be415b8025076a3aba012cc5f02361a5462c823705ea316c38d81f705f20c1c099837d0236014c01281f718b6316411b82b718be2efc58281ff0d4626645af8af71bce1fe4408880b131229a417d8212860f316c5828f110d9e031c17042b785b2317a0fbc1ab023504ce08d81ab18be0adc62d8c590236014c11b869505f20b6462f8bbf03d2316c01981f71bce3abc0998665046e152440889891af2084a17cc32112aa30fa099cbbf102a04cc407895d107e152475742b798b208dc62f8c5b160a046c34a80b284d3031c3ca863c81670bd405989dc80a7317c08d826918c2014c15b8695046e316401988af0c790ade62f803318b609a475a8c6080a7316c62f826918c200cc75a823702361a5402981bd037e1b5c0d9405398b20bd411b8c5b02361a5461f82e10642033436b82f9070e0adc02942f9846e06ca15bc14f18b109a6116811a82fb05f433e421f95fa1d3a08dc2f902361bcc06acc590066317c08980d5122209a46608c5a81ab317c01980d5160a042c3c78c5f160a37343044113907e182206acffd1f522e5c7ca8f0718b2002c7648b991cfa06b41eb8df9094e28446558d331062317c01f81891fce172c01988af05ea409462d8e0b085a29d435c85871d1e141c50f87890c120e9c3a080d5107e33145a5850320c6044c19f418998b200cc4578aa482370be462c800b18c21bcc2e58b99007e145429a811b019a1b6421f8f308237318415b851500160bd477d808d046e1f5c325810700ea046c21985bf08fe0dfc77a8c53032a06240b0868b03b231b410f836680bb120402e8079159d0be62ef8c5e85ef230c5f642ef9c121cc216fcb4b05921b22110c7ef082a233a0e3c5cb038d072e37d851e806700cc62c80d1046e1a5c4e38dd118be2ee45c1415d9d1e39f46fe87851d921a9c11040dd807e2514629409998b2002c06888a105ea33ec282808d03961f6a019cc59001608dc17a80d10066318421d864b0a0a1f5c0468efb0aea057404987ea806731640198dd118bd00ce34b8c59046e11140198637013206ac16380dd18b6316470d82f705be1c6c1778f1106f9026634b8237088a00cc31b82df01ba316c17b82ef1c22137c0b38a4106fa2c1404c40338d2e316417b844505f206ac16f80dd18b61c6c17784471c361b5c0198f1106fa059c15a42f98c9a2fd430042df81ba) (ReplayFast.packedGroup 6 0xcc63181e1116e31640748c6103da329c7918c5f0462316c4aa8795074a01ac57481cb18c20c0c62d80190712021c1508d9f013a18340b7864d10de1d5c26a80bd029a1ef43868e3883970d9c5fa8175194e3c8c62f852718b200e4001803318c6078446488cb01d2318457484470606316c43783df0b8607dc11088c506e6072c2104221976608840e5897f105508860e98c951cfd07de0b78f1880d7318c45b844718c20c0c11886770b86142401f835f05020f2c366860d1b3e0274326816900d60e041a988d9163101ae63188b70462367c0b484470a4e0c0c2fc80010f920bf41a980cb0cda29844a183db00d507b662c803318c6078445b83030462329c7918c5f18b625543ca8b011c861bbc3dd85f90b86142401f80010d9a021c6cf814d048903a60f08c590066318c45b8231060614146538f2318be0e940fb81e118b200cc63188b704620c0c2828ca71e46317c62d83a516021bbc2fc8ecf01d219340f641f7885e07dc35486e483ef216c150866d144d07b642886e483c3329c7918c5f0066318c62c81ed148207820f6cca700663c8c62f8c590a26249463041e18a2631820dccc590d260e943d4404592aa2ee441c8044834b08c411787be83072e8c139822f05a905d662c88ac82e307b4631415b839a1e6c56b80ff15b2145c0e78d8d02e2073c0e283c105ea18240e681c50f362b6428b81cf1b1a316c27d8c8316e61ff40ad417198b61e6c0e781c507820ca4094805919062ec41d682911e023bbc02083030342075c3ba81e104a209620b0cbf518360bda0adc243007e351a097c2290d1e0bfc07f80b2816308fc630409798be1784058409197320902030c06100ca041a03fc5a103ed01f6630843f0945002662c809100fa002411482f3025e034403f80091d3604bc28480d10de600fc2e582f31d423b2c1cd809680ff318c74d85090de600fc3d585cb17ea3b2c7668c5f1772264c5c1883f107a20d44e38ec5080a291c656866d0ae2316c19b8b8902be13c41d084e90706179c03f412f8012024463186f3172a01f47518ea1114622a45208cad025e2b9430a412f80fa02440048c631482204c0698c5b0ae22ecc5c14091812200340098015010235b204fc6490c8a06a204acc53007e016443088691e8230c2048c0090de600fc04a8fab18be08dc00582f3172e3e540488009143632fc0058ec907c2355c7838cab01122842048cd330122023428a85350c96043c183835b04ba2d9a048c009012220fc5d98b82812300245cb8f95012a3eac7f38c5f0f0e027c6428a1f1436002c3d58d571e0e37e4048815c813f00cc8129063012a317c3c38fab00122e5c1318a1313fe01f45078fe71bc221f42998b950f56172c01f8df7198a04bc004809f107e2ecc5c1409f80664094831809518be1e1c7d58009172e098c50989ff00fa283c7f38de110fa14cc3d585cb007e101449385a1013e0d7c4c58771081a2e2204fca43204a284c4ff8a0f1bee33145ca809e825f04bc004883f17662e0a097c405124e314451f8985013f418c1809025142627fc5078ea31d42228c4548ecb17662e0c42f812f17ea2ff419f8c81200a3ff42b28ae1013e158a097c10912790256019800900fa1eac1798ecb115e00fc097809503a20e0c0f182b718b61d645b3811302361cac28786f30b96249c1a985a102b50256019807d0f56002404a8a3f000204bc01f88af0226177c3798c730b9603544c88a0717122b84576815f073e07720adc3570ee104be0048b970de502565dc83a91705002603e800918be025415286950356004c05780331d6a1ff462d409582b6025409780950d3201f40048c5f115e38b46318ecb1d4220b44098aed0b8600fc69287a0825f316c09789df00f9056e2d98094825f1a6403e800918be22bc3478683045206ac660831d186e3ad40978700812b00240d58c630f6608a462d8c5f00fa02542ad885900fa002462f8229012a03441798ecb1d42170c01f83a50a12025a04ac1ab05e6316c58280ad02150026114800902c2025403e800900661a543d582f3035602b41ce815b007e0ad45c4840d121e2b620b0ccb118b5056e0048ea31d4222a4451807d012a00cc34a81ab05e6056c056816115ad056e62d83b702b5058657d8b071805056e3fe86d71c1d002603e8009195a025603e8e2d148228dc3718c630cca318c587841b024e19247518ea1044636c40d48ecb1d9a0c7c37c81830d3d00263d581ab05e600fc005807d1d963b340ba81a50a121eac2e181ab029e0e740b0866d00fa36c47518ea11146088c4548021081a1d6c04a864d17ea318c11b86950c76106c40086e30aaa371c3548771178205c40ad8221001206e42ee8c0315f21022110c51d0a2219b460e86750b990256206851d15da06ac2e1803f080a0e7404a8c63046e1a546f8877117820d7c0ad82d1146e291458781a9097105d65c4817518c608dc15a864d0c19025652083df012906963d585c30356053c1ce8161007e1014336807d1d463a840d280210e0a1d6c11087ab0356053c336839d034a170c01f840d07a60d5c38282370d2a1aa46e3422198c62fd4520892b07bd06963d581ab05e6053c01f800b00fa2d9c5c4808702ea318c34a82b5046e193431d8075020e351436c417597ea0ad20b0c03f0cda002c03e82f313fe284c7658515061e)))) (q (q (ReplayFast.packedGroup 6 0x2c62c40e3804a038a0c4c18918c505f6012817c825b009409641838306318a15acc1b18c500b6012802c855f00942e840ed804a03b2154c3a718c50a66012833e8523009445c405f80be318a116c02504590a0e012846a824f0094093402b804a00aa08cc11918c509b65fa8c6284bb0e5c6314259804a18a2128ceb918c5091e5d18c62848b39d46314243804a3722120c0250ca508fe01289b2847700941b8422b874e318a111c3a718c508866958c62842b356463141f7903e318a0f6ccf118c507860128ce683bb291c63141d590ca318a0e5c025136507260128638838f17dc63141b994ae318a0d9c45318c5064e52c8c62830b232c6314161804a06ca099ca4118c5046e5f98c6281c7318c01940dd92aa2f8418c40d3800e3c02023c087030a041a012c02518b20c0c023816f176602a662c8b8d170620fc335409b9fce39f40848e0904be3e547d58d331bc23b2476e83bb13a2316c3538c59060631848318e8f1bfa00240198ca5026640946ee84e7198a287c2488c85066a401403c8c811e0e283c59382ab03a501fe33f8cb480bb0bd404080c90fb5011e012804718c2290404d816100ba316437985cb173200fc06a8c230152064c4a2807e815300940238c6101362fd43798c59007e2e642e58c1b096e231c02e8df10152000462840a998b2308c17a86d901ba2db42e081dc813700946ab805d004a316405481b9013502a601f811b004a316401f805d015216641cc839f0de62e6406e81dc815304240238c6117ea37c40698c59007e01740e38c59007e2c345ba83c9081e02a42e480e28237251408d41c7879603f61af80fc81a7316420784110152185c32480d2837331640618c5b019a03244a082a5018e198c0198109045e01740238c6117ea37c4520803f1b221b642d0844913ae0dd4744835f165a172c1e58413081e104405486490c8a1a7c36486c70a1e3594036808719722b7204dc033021200940238c6117ea37c45208fe720e6026c62c8175004a316408482f500ba011c6308bf51be203241528893179200fc0ce86f50c2e189c69d80a904561b6403f80eb079e3c4c79e409b9d1e224c73e809b03132fd41d388ed18a2114c1548b7881373e547838ec907c2129465586a71dba00240d68b6b13a227a42c8814318b2026c32d8033204a418c62f8fab0f0e287c3a08c850a660ee46628491066a31bc03c417586361ada071c61701a7191434f858e80f3317c3c38fab1f2a1a9c4f48a1f190a3b24242849b01ea1e0c6fa405d808e318462c850915da29044098c5b004a31640238c611482034c2b8894a808f31640238bf5021233ec0b78df10a2a062462f82370606023432580e300ba316402381090312317c325808d0976064c2d080a3047501766f481c71e79011e62c8515046e04240128c590c9610cc0468303168a01740238c5f0066114c1d3404798b214540848c5905ea0234749864b046e10cc24080e700f20d9c25d80390b7e1b64083804702ea003405183cc80bb0424063805c83472e6476041758b42314c6184171984e1a3202ecc61011a0172073c2eb0901031662d8955091d02f65d28e3d00b22ecc2e787e5053a0a8c33a84c705ad02a61178413081a0312012c02518b1014e28783e8804b1a5401285550aae1b640a68b1100d6039c66d402580a6318434a8025046e02a405e865881531a5417a8025046e0b840d540538d2a3842012c0c3019208dc0298695004a009c0548c3f0355053606486da80a71a542a5822f00a614f4630410980163162029c7b900a6316c62c87fd0549014e52080531a020422029c03318b20bd411b810b0466014c5cc8ce8821300cc63a87b918bd02a60298bb3057d014e17a80e706421a5411b81d5075e06ac74a85c3007e03340648c5b029e3abc27c84dd080a014c36c8e811766112403e84cd14820b1c70c835f06b62cb408480a881cf0c7462c814d18be0e7405e8c610c960af41668237001619ec77d8515011a1f5c073843303923ca41958eab0826041c02383e9034636ca0a6cc5b18b2002c05e8c61011a0af477d80330c960b3412340bd806602f462f8a410eba0c7462d40bd80660af416482cd18b20c7462d82b90f2a290405e84f90b8600fc10740bd976625a2035c2f505c501163cc878f07dd00160028ced18b10016354804518b21424140800b0066318c05e814d0d52011462c85090502002c18a8033017a2dcc3628303007e170c00280a7074a08c4735864d02e21f24336844716320a4c17e84b50f4a01aa0a6c7bf146619342398c610fa603a6181816d1d6225ac1364045994e316c4aa879501d205346538c5b02ea317c4aa87950c3a123c10a8044829b316c62f871b160a319c3f483391e3903a65dc8c5e818b1b1418184bf0c1902f605e80e918b202f437183a51482318428280c50d3103a60dc8c62817b00141418ad3159605d462c8c5b12aa02f45208a5718c226ac2898c5f17720a6205ecc63006500160198c63194e0784464800515961bbc2e9400598b200cc63181e1116e0c0c0028eb1011e03a40b68231053e1aec326863f071631846538c5b12aa1e544378361157a1bbc52f87bb0bf20bb419d87f6800b03a46308c590066318c0f088b71196329c62d879503da02f4002831515d21b4c3ab83df0fa2133c656834d15662adc39c8470817b) (q (ReplayFast.packedGroup 6 0x1454008809b0572023418180150192041c04a80af001a3bac0cc810d10aa0654036836700c6054406281d9104a068a062c5c7178502e663082c6802331640088c610572316429a86d91549026e3e0808a812b20fc4a5408f98c20d740c382dc8053053415240278116042411780210d8a031401480e7060639ac3268955007e2ecc41c802318be3cfc79b80e90136009c3fe80a50daa023c5d988391926203c47b86ad15aa213404a408f8d8e0c72013c09b0116042411780210d8a031401480e7060639ac3268955007e2ecc41c802318be3cfc79b80e9011e324c40788f700b21ab456a8027029a2a044268c23012a14b41b981e1020a399405c8366811f022c084822f00421b14062802901ce0c0c735864d12aa00fc5d988391e6e023c0b7816d0a7e0d9c37e838910f2102c40886ad113e075c164408f90722ecc045810906060084362822f1e6e008c62f8f3f007e39ac32687d701ce00a40628aa704ee0d9c047808102b6086405b82ab1afe0a5c389814f0c0a2d2c16440b982da1aca04dc08b021208bc01086c5018a00a407383031cd619344aa86a9007e2ecc41c802318be3cfc79b80e91ffa1f5c50b809b03d20e241b3816d0ad6023c0408149014a14c405c8cfd06f612bc19186e30fc1052636782c50e2605245d9876311fa23046ab800112d20bf46e14149829e056a04dc109045e0c0c3eb8149013602945d487e510221c34468409b8292285c01f8c5f0f0e3eac1318fe720e616ec0fc81670a7e283c0b784050356397404d415b83a6077c1fa81a7035e16d4195414f843202dc35682931016029c1ca860b05da1f820a4c80f120903a63548bb31072022c08487d71602256c09f83c906be03a45418a8515322a74408880f175216ea074ca371b261c0c30882770eea1a6c575816a81cf199404540298042022c08486c5045e318418187d680470084062808b02121b1411782f513261f5c63080051d6900860758023011600a40a4802101d500a6630864b005203a43328f25109210cc259402998c20234325843b0a0a039a010c08b1072270401080e30215008604586650042085c371844b089200a464182d08293177c07541219072276207dcddd0012329205ec0a5017903ae07d80eb18c2022c0908149024203ac630814f148628fc5d9877a829f00146de41498292317c2068a45146e19944408e3d17a616343b8414998be1034002890f15b104865d98839170503ee62f839d10722ecc5c140eb81161454046864b05a503a60458afd08a22b6c6388c610a2e192c04680e681b716840758352818b031462d88391766022c362822f0cca037402b831c818b20e40458c5b18be2ec45c18cb080330ae40468019159209e41af847504dd022e00f80051aad02160b480a880a7317c1ce805281071934128812106a5007e00f88391295007e19380850042007c00c808318be0e7404581330dbe318462c806f0c9e194412e872f0cce05240bd408b810a022c15c8c59060600fc04280870b86008400f80190106317c5b982a1030619340d28beb0cda1bf410782cc8117318462c82b90106317c1ce8ba1011625ac428822881170a84181808b003e00640418c5f04622b5c1238a2701fe119422b866d14061e0437c4085864e3cd462c85c3007e020c62f808518b2170c01f816d15e102163668214810706cc1548bb10f46320c7068c59007e085400280851082210c41f8b7d048a19542028c5b010610f40c281d4810b001462c8215010a316c75a875d0dbe044c641803f176238347618c61011a0c0c5a580fb0189021662c87a3190602fc5d88e0d007e08540428bb1171e2e5464180050f4638340d98c59060600fc10a8133198e2594656851b15f2092456c80db0cda2c244138775014a056c44d808f010e0204194855f044e0bf438c89491a9a1f8409185470632136a042cc610106023436f8ec3010a0c0c01f83a30b6e2d2c0a78170810b2d6404240bf860605a46044085811a0c0c0b88c271696021417e408398c20ae4181803f01d202fc1d185b7029e309c04140bf811a0c0c01f8705138615141ad872f020e05c405f8328836706cc00285de81f7279407d411798be2ee408b427198be2ec41388b8285a30bf41134271845a3182133c39902120234325853504e216841688d5704fa099a09fcaed0a1204fa195c6d702c10c5e14e83168653069c11340e9811a03a463142d380460b4a0cfc229033d01f6064801507990046008801700f907160e781c509850c9634585eb0649017602e8c58815f004c05743238ac21afc258431995622aac1be88a515522abc35e40e18572038203cc2b900f10b061608ee118c50a564e5829485df0bbc62c4315856a1c9a187cc3b18c5044e0d5811281f30bd407c40b3845202ca11ec23d18b104f609e8776861303444574301905a318a17fc2f509f10bee012888885f30bd465441e1846e078217bc51518b104de196813685d7009471342e3845e009448e42e18016325a16bc00b08050b56219802513610b462208025129d0446088840085972a6c62c42c78016322a15ec00b19f506464508c588317053400740fd985203f41e7411d811a0bd42828ca9023a02ec3af83a1104a20fc76240bb85ea023400580bb0a0a32a4614815f03160644165864f12a5010e74788710085002e0058c588573) (ReplayFast.packedGroup 6 0x2ecc46f819d00ea00d40f381cf0142244c018403598b201d4064805511be067401f803517660ea479b8c2b080a07ac35b8cd701ad01d602a8035005e317c62c8bb300ea316417a8169015101d622f800118a101b601f819d185607bc0f88209037601fc5e48c5f012a0fa404f82b30a1e021c1704055805e317c02a88df011e00cc01a8bb300da01dc549807480db31643fe8c5a80ab00cc01a802f18be2ecc03b883f0752000402a8c5905ea0214531405598b62a4c03a403597662a4c0498c59005e317c1c1806d11be418c3c38055002204247648e7d035a0f5c0199025046e00247fe8fab1f2a098c04c8c5904c63e54831803f00fe1e1c7648e7d035a0f5c0199025046e0bd400880351bbe2f240be8325033a382403483bb142232ac69988b50a660abc66289e11bc23f9c32585150a6a0bec13a826704220f3a04cce8f00ee2dac41f886b138e284470480cd195637f4699841d143e18643a081350a66331415789411a5a08ea049cf07107201da02ad06300aa3c1c41c807680ab244c7ca802f1f5600440848ec911be39f40d683d7012638241dd8a11195634cc62d878f0ed2257462f878718b2098c345867f0d8200cc812800900da3ff41c18055038607040ab809b18be023c62c803f0d1619fc17a80350626067404c820503760d4c2e586e70f7a1ed40aa840705660d0204dce8f00ba37f46f0841d0cde04d450f8533198a321414c8d0301ea37e46d140558126316c3c7876912ba00bc62f838311be023c33f8033046e316417a80110212290c5d9809b006a0264296835300aa2b743da851710ee1b9c0878f37024a3c0c04a8243041206a204dc9131f2a00bc7d581091d92237c73e81ad07ae024c70483bb142232ac6998c5b18b200fc62f878704c61a2c33f86c10066409417a800900da3ff4747807700ba37f441f8de1083a19bc09a8a1f0a6633146428299200a320480890130fc6219c26980c51695015662f803506a62f2407f8055080e063c04a405598be14b41a98373080e103c20980551ac90266345867f046e317c66781e503e207bc20c83e90c26336204acc5f006a308c781835306e639a2049cc59018615c403b408f98b216842cc8c2280db01b441c807680db01dc5d98a930022042462c82f5046e00cc3f6876d070600bc62f803f011e192c04682bd0fae145429a816f0b422e0403687070126030c07c8454811f237c62c803f005e317c3c38fab04c63e547838011147a04248318ec91cfa06b41eb8033204a0024360876d0f06078c1c181d11fce02540478c59018615c2047cc5b1c121e3c580865d07aa0eec1ff860b0a2e37e4508805910ee0574655808f1d1e388c50f81451282321427683b90a66331414c8d0301ea368c70f8c771bfe054c1c58d9101b5025662c880f184a00cc3f6876d0586024c06185708127004451e81e303a2316c3c78b0107aa182c5758ae506a101ce01c813900e501263368c3c805f00bc4128048805f31640088303176608dc01983090c12177c2fa8965022602a46ba8cd7189e20d44e3803f00fe0adc0b681690b9603541ca83830d1630ac62d85a10a6200bc41387590f42298c29685171d060dcc10f826b1b52132c368408f873e2a0203bcbb3170501d646f81c5176620fc41a83a9006300441ca88ed18be000462c803f05ea02a46cc8b8d02da05a428b85cb0db2349461580310f41017603b8839106a004441e8fe701320e544098fe718b2145401f82bd02de08dc29a808d0c960c0c008884514d632e402e80750b4209e4596406d98b21454046810f04f20d6c04986d900d901de5d98b8280db023428a8106808b05b471740318e4a168200fcc5f00da02bc0478c5918be2ec44b280951d6a02fc62d801f0ffa157c0188c5f12ca2ec462c808f012a3ad462d801f0ffa08bc05f804501821b5c0b08694808b317c4b28bb118b2023c04a8a43003e199411786e3024e02fc75a8c5b0ffa157c02281af031a370c03b825b01b9011636b81610d2900c604d803118be25945d88c59008a1dec1818e011802031c05f8eb518b6007c3fe855f007e383404d81af0b82101428b818d00ee24640984031835e03040188022815f08ac62c8028813708bc36b869502c1007e2d2879b003d02561818c5f111a08a4184802918b62aec470843d02663634190830a811f0b6462f406d98be087c5768451018e316461c803f128a0a92031cedd08c501265d8871680233a6c63080110092317c03186df18b203c455240638092317c008809518b231840578c5905720c0c6308515011a08a40ca80950092317c05c803f00c6004404d8c6080c72c4c6e282f9021a0c7c5dc829b00da023c0a580c500c502be04d8cc118b6046462f8bb904561c6c294406d98b216640ec807b0239018e05d81d880930044630809b18c2316428a803f00da2e0415c8011045202e4181808d00920d6c1e48b0d16ea2b242e4850f081e02bc07382d70d8a1a7c513866d0df901266308c590a2a00fc0368b8100c608a405c809505720c0c04682d70092316404a830302d219ac379404986a61c7436c8049020e0ba46d786c51a3604340cc816f028e193455c80fc81cf318404682b51546289c326847a815f1b7c271406d80c6025462c83030b4205a433586f280c731646308515007e0c1c630843518b202e4114803f18c2))) (q (q (ReplayFast.packedGroup 6 0x15c35482a10a1e0a74151802300120e7462c867b006a016402985cf0bba30740d48675174a36b40a5838d0d8a122c01d86cd0b12162c11f4035853e0a7415182a10046015c354800918b2013401d80350b9e17742c68c1d0d9900d607181091d92008c00486a918b2013404b8e8f07c2129414f80570542143c7fe8787045a3f9c7ca8fab143e32148028263073a31843538edd20c640943308c5b1c122554023830d13a205cc26c8e5d19021f7429986c1198a215c09690730069013607586c480970134039402380ae038c004822d18c219941178f2500ba018441c87e50046038c004822d18c2015c030805d0cca08bc62c8065148a049c12d825701a6346462d8531009a037c0948321110e226402540658d52008c071800900ae3a0c140402380463162030ca0b02150176506810a80af038c004822d003e318202ac6d5001231640d0879f14c5011e3c285ed0775011662c86d51cf5005e1dc867118c1004e00b80130606170c01f82fd185e385444c80f2802b00542aa83a30b861d3434a4015802a0a9201acc5f06f22204204403381fe317c1bc805a805f0c0c0b680e503a5008602289ad033607cc0fa88728033164422c400f8c321d02004c109003231640148019176631640048ec7029a023a004c7870012008462d80190022003c582896518a21e3c402400f808e3a3c0108c5b0032224c02e802f0d4e38243c28edd1d92274473e8dfd01f615e426c8fab0a02316401f8787176600445498f95143e32141dc8065001e14240af806111262ecc54980471d1e00bc0108e090f0a15e43538edd1d92274426c8e7d1bfa03ec0088c5b003201747d585011f2a287c3c38c8507723164181803f0cca08bc735864d0c8a192401980471d1e00bc0108e090f0a15e409d86a71dba3b244e884d907c603ec39e80111f5614047118f95143e1d0483184e70d8200645d985cb1e6e2c9c486883f1e0e2e2402b4033879600d420784110d3d003e0178019008e008470487851dba3b244e890630d823a3c4498e7d1bfa2ecc54980110d4e03ec2bc84d91f5614047ca8a1f190a0ee409d83e30e7a388c3a084e700aa019462c8303007e19941178c5b204a331414c829120e60b3c03f868b05b60b7c65e8d3112e21e84640813f070900260078d57003200bc16a8fe70d4e011c0108e090f0a3b7476489d11d1e237c73e8dfd01f615e426c8fab0a02388c09d83e30e7a1b04831822f1766004462c8f07001200cc2429025194204443a083b90a66331402a82af1bb600ac41f8dc702d205fa007c0471d1e00bc0108e090f0a15e409d86a71dba3b244e884d907c6237c73e8dfd01f61cf400c82d51fce418c1178bb3002231644c989651e0e0024019814d090a40940078723146e290c6f08ffd07521de438585331f2a19e41dc8cc5055e00ac07b405580223c1c004803300a901960238e8f005e008470487850af204ec3538edd1d92274426c83e301f61cf40088fab0a02388c7ca8a1f0e82418c27386c100322ecc79b8b27107e3c1c0c8800900a901860238e8f005e008470487850af204ec3538edd1d92274426c83e3112639f46fe80fb0e7a004462d801900ba3eac2808e2317662a4c7ca8a1f0e82418c3c38c850772139c62c803f0d823b3420983cb1e6e2c9c41f8f0700af064402ad025198a01e414c4021803200bc18e823700c220e402a8c5f1766316433280a5044a1b1c01087951236015a030c019063a316417a80c30b0620fc5d98b8280ab316400c85df05ea0c740618583107e1822023c05518be0f94034883900aa006401782ad045e004462c84e5003e1d7c2e5803f0a120f2c0af80ef06060c140238067005e006403484e50022015400f8c590a12172c41c875f007e0f2c0af80ef008e0c14181809102da05a4117864504ca0184067805102c20d9c49d8689084a10a4032806c80c30c0c284806100a20d9a033ce6b03921094214806700ca197c32b806d862e31b2023cc59055a0c0c048816d02d2142401f822f024a032c03683671cd6183c023406d98b20c0c78980610102066a034c05500320044165801e80ab006402a8c5905ea2ecc008889302ea1bd406483090d16023c03485cb171901a60368c5880ab2ecc41c8b8280a308bc33285768033014400c8231092a0042028c30318b100666ab801917662e0a01ac6c512da1bf405a80b703a500665d98a930016418c0088c59107e30e47fe86c11d923c1c4128e7d035a0f5c0178cc11c120eec0d8825f00c61cf476e89d1106a20f40ee80091f2a050c02a800b1e0e00bc76488251cfa316441f8cc11c120eec031825f1f2a050c831801118723ff441a883d03ba1ba43368cc7035a0f5c0d8873d00123b746e28b130f2e1424342869106223a3c6fe848500a2188c3a08019002230e4111401998be3eac07a8527073604d415384e7200a00d416380190f4900d662f878720c6004461c8ffd0d823f9c07088ef0e76186c83984eb06f200d202ad025003e06243c38fab143e18643a081350a66331439d861b20e601541bc882518b200fc0088cc700160bdc163830700f6023c00c860d06ce15fc22e8d8280ab3f9c6428079200a37f46408e8f06da01a201ac4ad068900be008802f006a252c41e826d03ba2a8a01ac011005e07340f386f6806320e44a8888a805f0154019802f18be) (ReplayFast.packedGroup 6 0x1c187403b800e1f2a01ac00700bd00ce003825c8063001c160402f800e3b3a016c007087900ae00382208053001c5514027800e07da012c00713bd008e00381ec8043001c36f401f800e195200ec007038d006e00381b88033001c1344017800e064a00ac0070265004e003811a801f001c3e4400d975a16f2003c009000e08b4630400780121a540048007045e00542eb854b073a0964015844b0bb5001e0078007002a316400e800d003e316c5808795001204fc1408026801f31640048695046e00541ce800d146e19ec0078311063e004c0a682f500121a5411b801f18b6031c056806b037a06fc2aa81608027004c2a585d706f203b412084a1157210240c5401380121a540068a370316002483180e3204a006c0068783003a3e540848ec9003e382437083d7000e1e145088f0719561a9424c865b045a3f9c00c853320e61b044718591029a199435382f50d2a00543c38e8f146e316c5808fab143e32143b58add002e37e45728aeb198a04b417880f51b6e008476e82ef0b8606ac01f8013096a358a010c00d003e316c580880f0ede30943f682c306a2182a00acc590051001e00f8009002a31640048023000e08dc6b440158b86068400a8c5f18b219940128021007e3c8c0ec80a703d6079414740158012068400e85c3001a038c51b801f18b62c041ce823718b202fc00a8303007e07640f5823315ba145c2f286d8804b00240db8695046e316418d8c3e8047002462f8c59045e084c6b44021803e003400489cf018e08dc34a81b702b1007e62c80091961006e004801b18b632c462c401b8012006c06387950d2a335200dc01b18b20bd401f801f00121a5411b865919aa00fc0068021022a04fc556402180121a5466a800d160200740598839027e045c14087b9004d007e630808d0a2a1f6a00dc01f0036003451b8c61045a002200dc01b0192316200fc00d003e273c62c80c2803f003400f800902123b240318695033e022200fcf0703b5006e62f801b18b2030a00dcc5900121a54066801b1c12002406686d70d2a0034260801d073a038c58081091d92007c3dc8008803f385c56e878515da37e40318705008630942778cf68037006c630401d803a1a54004401d8d520bcc11b801d18b6333441f8b970505007600686a9046e007451b82bb002215542ab81ab1b8e316200ec00d01c62c041798237001206ac0568ad68037002406486d705d5003e332800f187d004e66a8239019a0072007c14d037a06fc00e400d801a002434a8c59035633540668207001e00340048ca30d2a06ac6f78c5919aa0334296823903f6081c62d82371766006c41280128037003400486950356316466a80cd0a5a05a417a8bda801f00945b4400d801e00243dc8c5f18b20a94006844b0ffa224403e400f801e2ecc4b4400f81c620e400f8c590d5200fc00485c302120e740178009073a316405f803f0b8620e45d98303001e203c4a8802313fa00c400d87fd0a620edc72d86d70a5a0dcc75e8021001206aa010cb4b007a0d9c1c4804900e1006e62c8009017e006c2d781af0b6a14b40e5401b98b2002400786a918b620e43ca802100462ecc41b8395036a17c40908059101e00c44a889fd007e170c18181d7169622a4451821d005a17742d1801a805b0e7407180530712181c61e8355005900be630864b08660ac45d0822f06ba00bc037401f803e09c2016cc110ecd008e0718009073a316401f85c310722ecc181800f101e25442f081a11e2a075c0f7820b0046002462c86328047316c3ca8eb50e1a014c1c4860706aa042a010c5c3101e22fc48a87d4803b14b40f0400f81c600241168c61003e31640078795018e316c2988be5001204dc36a87fd0f321e6c1168c610cca08bc33d839d0606011417e8759070e155c0b280bf06ca0d9c41089650179003e0718009045a318462c8057001e001c54a805110ba034c0b683671d6a03aa007c0570012316400787fd0daa18d2007c1091d923a3c02b800f001208b463086a71dba382402389d101f637f473e8bb312d1006e1ce867b0b9e16741718ab9183a0f2a007c8391ffa1aa402b878701c60024084822d1fce3e540118fab143e32148028c5904c63184332822f0d4e3b748318ec9204a00d406e8bb30042025c74783e1094a003c209804b10322ea2007cc5b1c12011c4e884d90286164400781350a66331400d841301ba00241ce83790bae00cc1f586f10bc5006e747801d0036279c766800320c6038c084902520e61b04471812d19020bc450780f51cbe39f46fc873e80432ecc0718109045e199401a80dd1ffa1aa402b8787001208b47f38f9500463eac50f8c85200a3164131839d18c21a9c76e90631d92409401080a50a6201545d487e50d820224747881100b227442bc888b07f6136412790730286164426b800f026a32042998cc5109e13f401640219766038c084822f0cca00d47fe86a900ae1e1c004822d1fce3e540118fab143e32148028c5904c60e7463086a71dba418c764902518b6382417a86e1008e1aac4e884d90286164400781350a66331436088570076316c06e8009073a404451584d70e1a178c05380a309263794003802080773204096907306f203ac37f803b0bae2074004854b18b2015c33d817901b215ec2c0869e80770d9c04e87e51b36220201acbb3053e)) (q (ReplayFast.packedGroup 5 0xbd41148a27011a09cc32689db02de01ec5a38b431a3a2ccc59785c506be2cc41978353057e02fa001cc59000e002c11482f5008e00944468c5b0032031c068802300062b5c1a480ff160e2c1462f8a27001a011c01d88f111ea316c142876100520dec5f4801316460d443fb87bd0e260072006cc59008e08a417a800b050e289a001cc590056317c0108007004a223462d8019018e034401180c9019a0bd400582290ab2023400186691996175c2b4803300ae003462c866900660de40038025111a316c4ae8017002a006c01080c9019a031c046802713a6007c28a83b10e2629e40298295008202c40a98102801b06ac1638255100e0d4c3d683590f3a0d9c07f821b00722b6c0ec85170019000e62c8007004a223462d895d002e006c00c80c7011a000c0fe81ff0ec600b401389d3003e14543898a790f7a010411a402d802e006c36580548007013c62c80150042001c012888d18b6006406380d10046002c046822905ea000c0168c59000e00944468c5b0e1a000c4ae802b18be006406380470c9a3a7402688f50f7a1ed43e6825301fe1cbc1d680350356208c17f8366805b2d140168d1a809f011c4078bb3187900ae62c80150042001c012888d18b6006406380d10046011c582851500be25743e2871b134e123c30e88f511f2017462c808d00560bd418d8a65036e04bc2f08683041a018462c822905ea002c1fe83f9009e1d8423e864d1e7501861008177030215fc0018ac480bb01745628bbf049900ae0158f3b17f1017e62c8007004a223462d8b050032031c023895d0f8a1c6c247861d11f2017456282610af901763348c59000e006406880c7004a223462d8b0512ba123c38d8023134e145406480cd18b2023417a82c7100e08f41bb401998b2001c012888d18b6011c005808d04520bd4172832104fe09cc326804d0f26017c62c800705ea002c012888d18b608a404682e504fe09cc326805d009a1c4c3c9801905160084144816f028e0a3418f83110642011c2ac8bf9097a11842328e9d07a2347447a8b5f16c21ef43e3810080bf317c4fb88f51d39017662c8007001608a417a808d004a0b9413f82730c9a00a202ccc5904520bd42d185a705cd015e347831f032d00de62c822901a2156c2848036803b011c00e4025804a004200ec01d0075015662c801518c2004404682f50a2a02fc01f8c570fb5014e62c8ccb0db22c44055402d98b20234139888f050a0a1c2594007800e1f040294007800e00b463040079242001c0454053800e022a028c0070105013600383148097001c0a04049800e058c6314047800e0ad2022c0070911010e0038300807b) (ReplayFast.packedGroup 4 0x1231640d5800105fe2e64674400198b200046308007111a316c0018015160a317c01b881300860e7440d88d9009600145cc8ce8800b002c14089c3121e1b6408f81231ac9000e62c800118c20054003888d18b6206c00180050086002c5cc8ce88017316411481ab007e212c2e182ff1d5e3494125400398b2031c0688ad68003000400b801b0006000400b801b0d95000e02a8bb31051000662c800700f6002c046822905ea000433688d90cce0044009888d144e003c0188c5b054209f440982e50466033456b80ff160a317c5d98059057e389412a816900a2105c36c83730811000662c800700060a8403d808d00122ecc4468013057e316c4ea81ab044e2e5c5448947009202fc62c8c5f000e223462d829f00f60d4c1ee87ad00020dcc534803d1d5a1cb413d805900b5000e62c8007098a002c3538ec900063b74357808d04520bd478389db04e605bc831864d001200bc4468ffd18b638244ea86e107ae129465583e3001a41cc009902510262ecc15f8e7d0776018c39e801918be3eac00e8c5908ea043c63c401d9c4604f47f485330a021ebc6628045121224ac510401998b2023417a8b0501e200fc095401398b2001c11480d10405003662c800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a4080004000000800010000000000000100080200008a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a4080004000000800010000000000000100080200008a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080004000000800010000000000000100080200008a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 59, 77, 87, 100, 156, 175, 202, 219, 226, 229, 231, 235, 250] 0x40008a4080004000000800010000000000000100080200008a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
