import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b23544a855)) (.fork (leaf 0x11e23445883) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x104147) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622a452889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1c629c51883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16224447889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722dc53837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1da2b45288d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b435865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x10213d) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4e899) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0x121892))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d62b45588b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17627c4e89b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x620bc1682b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2744a893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45b8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c631461883) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4781f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2444688b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0x120810))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1762bc568ab) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x2023c440871)) (.fork (leaf 0x2023045f8bd) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 96 [95, 94, 128] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c22844f891) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc758db)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822fc5d89f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61d439853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2644b893) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba354698c5)) (.fork (leaf 0x18624c41803) (leaf 0x12681c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c638a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14227c4e89b)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61bc35863) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19623c45883) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1cc32855) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d22c454889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1422644b889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc35867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c64859)) (.fork (leaf 0x1a224446889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x85)) (.fork (leaf 0x16e29c4b837) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a233464851)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d639c718a3)) (.fork (leaf 0x17a2744d895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x20238440861)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15e2444788b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ea2d452895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62744d893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1622b41882d)) (.fork (leaf 0x1fa2f45689d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3346288d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635c69893)) (.fork (leaf 0x12622c41803) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3545a895)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c456891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de39c678af)) (.fork (leaf 0x1762b4558a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15a29416825)) (.fork (leaf 0x1822f45a8ad) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2b452825) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12c828))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x73066)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43a83d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1d239462865)) (.fork (leaf 0x1422744a81d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2023045c8b1) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1c22844e891) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622b45288d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x106605262))) (.fork (.fork (leaf 0xda19422825) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61ec39853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x15229c52889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235462895)) (.fork (leaf 0x19224444809) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17e2844f897) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ea3945a8a5)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61b435863) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa3144a855)) (.fork (leaf 0x13623c45883) (leaf 0x12781e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622bc56831) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x109147) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22a452889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b817) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b859)) (.fork (leaf 0x14224446889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee2e45b837) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1da2b45282d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1422744d88d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2dc5789f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f89d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2b44680d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d62bc558a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e2744d81b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a23344684d)) (.fork (leaf 0x108a0f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043e879) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e29c4782f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c631c61883) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c456891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc39837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f63746d85b)) (.fork (leaf 0x13625449883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x102a03) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3a472865)) (.fork (leaf 0x17a2844e895) (leaf 0x133836))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x2023f44087d)) (.fork (leaf 0x2023045f8b1) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e3346584b)) (.fork (leaf 0xda1942682d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1c22844e899) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4788b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63d479873)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x20230440841)) (.fork (leaf 0x1822fc5b89f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3945a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x17a2d4568a5)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c457891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d432855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822f45d89d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d636c6588b)) (.fork (leaf 0xde1ac3382f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646b859)) (.fork (leaf 0x1a228448889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x87)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e234466891)) (.fork (leaf 0xf61ac2d83b) (leaf 0x124818))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xee1cc33863)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x1c22844f899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15e27c4888f) (leaf 0x129822))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43a839) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744a815) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a839) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c698c3)) (.fork (leaf 0x18622c41803) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1be35c4f897)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2744888d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e22c456831) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de37c6784f)) (.fork (leaf 0xee1cc33837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762b45588b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2744d893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xde19c17827)) (.fork (leaf 0x1822f45689d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0xde19c2782f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f636c6585b)) (.fork (leaf 0x16a2644a893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12589a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1da3345688d)) (.fork (leaf 0x18e31461883) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc35867) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15629451883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0x12223c46889) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10ea1b)) (.fork (leaf 0x17e2e45b837) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1ec3985b) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622b44682d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x107607262))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xba16c2684b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61cc29833) (leaf 0xc4581300))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722a453889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4b893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10615f) (leaf 0xba1540e815)) (.fork (leaf 0x17e2ec5589b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3646a895)) (.fork (leaf 0x19226444809) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1de39c578a7)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17e27c4d897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x13623445883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de344678c7)) (.fork (leaf 0xf21d439855) (leaf 0x11f88e))) (.fork (.fork (leaf 0x107147) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722a452889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x1a224447889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722dc4b837) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2944682d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422744d895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2744680d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722d452895) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762bc558a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d45683d) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2022043f879) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2544681d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1de33c5788f)) (.fork (leaf 0x19631c61883) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2444688b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622b454831) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0x120890))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e2b45588b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22644a889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1422741081d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12e25449883) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x5b036)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x2023e440879)) (.fork (leaf 0x2023045f8b9) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1822844e899) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4788b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1622b4558a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b627c4d893) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822fc5b8af) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61d439833) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2644b893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea354698c5)) (.fork (leaf 0x18628c41803) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c63867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x17e2ec4f89b)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15626c45883) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c457891) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de3446788f)) (.fork (leaf 0x1ea1d439855) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d22e454889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11b806))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x16228448889) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2744d895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd219c32863)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2444788b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43b869) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1d62bc5588b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023846e8d9)) (.fork (leaf 0x1762744d88b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2b44e83d) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635c69853)) (.fork (leaf 0x14622c41803) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134838))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x17e2dc4f897)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x15a2744888d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622b448831) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1dc39837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x130830))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822f45a89d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc5a899) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12581a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1ea39462865)) (.fork (leaf 0x17a2844e88d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d636c668cb)) (.fork (leaf 0x10a16d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14e29451883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x17e2e45b897) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10314b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17a2c45688d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x17627c4d81b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xde19c27847)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61cc31833) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3945686d)) (.fork (leaf 0x1622a453889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10415f) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462855)) (.fork (leaf 0x15226444809) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x17e2dc578a7)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15623c45883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722c454889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13225c4a889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16224446889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5)) (.fork (leaf 0x17e2dc53837) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2b44682d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d639c718c3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61cc2d853)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43584d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1c22844f89d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63897)) (.fork (leaf 0x13e2444788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x104177) (leaf 0xce595242))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762bc5588b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2d44e83d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c436831) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b899) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043c861) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba3544e895)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c698c7)) (.fork (leaf 0x19a2744688b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822c456831) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21dc33837) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e2b45582b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe619431823) (leaf 0xda19416825)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc3582f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x72064)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x104a07) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc5388f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ba2844e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x2023fc4087f)) (.fork (leaf 0x2023045e8b9) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1822844e891) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2b45582d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xda19426845)) (.fork (leaf 0x1822fc5789f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc39833) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10d1a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba3646a855)) (.fork (leaf 0x15224444809) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ce31c53867)) (.fork (leaf 0x14227c4b88f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1da394568a5)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c72869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13a2444688b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432855) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6789f)) (.fork (leaf 0x1422644a889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a22c448889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5702e)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233448851)) (.fork (leaf 0x1f61ec3585b) (leaf 0x124898))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x17a2744d88d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1d239434865)) (.fork (leaf 0x17e2bc4f83f) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 95 [87, 79, 31] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43282d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10e1e9)) (.fork (leaf 0x1822844f891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e27c4888f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e42c839) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822fc5d8af) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e636c69893)) (.fork (leaf 0x14624c41803) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ee35c5b897)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19a2b44888d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x121812))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x13e2744d88b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d45689d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ba3446688d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2744a893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a839) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3785f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1a631461883) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x15629c51883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224447889) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63dc79873)) (.fork (leaf 0x1da2c45682d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x132834))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2ec5789f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22a453889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec5583b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3646a855)) (.fork (leaf 0x1922a444809) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ee39c5b8a7)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x694101424d92e2093213dc69514c109c605186ca84df239c0844267813a02c408642658dde3004378425d916222cc5b2425b8bd22fc42f34259930e25c41a042558f3e2d42129c6cb18021b22128cafb160a2d92127c3c117720f0a126c97f130e2d54181833e8497039c08642479262308449542459146305c45042438ff62b844f041e383c62d52120cb5903de060211fc4cd09a629cc34a8a93047720c452c4239967620ec52c4237905a1fbc43b42358a4229cc3654233821a07b440288a884532d5c1de83c500520fb408541df8552077a043c085010e2b945aa42259252038449742218226192c321421f823e0f6a106cae515950806387871503c107fe33486ee83fb203c49441fb841a2ebc10341f99262305449741f5964a2b7c53e8b4083e72d4445888b30e5a1cd456f8adb16ca1dac0f8c76903d907be4e589cd021107b645a88af021907ae498892f182a07a45ac838908fd07a624f8b5283c324e40f041e786b20cfc0f2c30d061e041a0f1c1d9121a078649e810c83bf0a840834087810e1cb20eec6f917fa1bca0edc8d311ae04220eccb551212039c48641d58396073e1828301020d072e151817c83930bac178810a838f3f547f2417582ea39320e1c1751c9507060ba8e48837f05d47234121824235920dec1211ac506ee0908d60837304846af41b78242357209cc1391aad06d609c8d54836704e46a941b1827235420d7c1391a9d05560aa8d388353055469b41a782aa34d20cfc1551a65065e0aa8d30832b002c694419382ca335a0c8c16519a9063e0b28cd283170594668418980d232d20aec15d1949061e0ae8ca282bf057c64b416782be325209ecc8702ce04f463c418582ce31d20c0cb59161205fe40989f882fb0d4419f417b8b722cdc3c441798cc61bda0bbc6fd0ca21b420bace410002390a0b9cd3b0cb234f20b8c8cb119a2d920b5c9cf13a204220b1c6d117b21b3a0adccad195e05662b68b5082ab34b40898d2e8273352c6a681258ce22d4c0928b58826b34ec5cc8d3c825f359c6b48696824335640908d5a81bb346c68c8b9319e101ae06e8d048017002c68a8d05025a002c0ab81651a2a01ac6638cd719d2002c0b280691a2a01ac68b8cfd19fe33c46728cd502d63312096ccdb171e3372035cd05197a2e0c65f400b82e201ac0b28cd902ae332c0b18cbb02ba32ac09a812f027205540ac812d00163f8c7f08c3a8017002c624412d825a315a0acc15918c105560aa8c6e827304e463f412f825e323a09ac15b193901ae0b2815700d205740af8ced19de337466b8cc7199232fc65b8ca5192e05cc09e813518ee31e46398c6700d631920b9cc870c02320a0b8c16502ae01a46808d0319e205a46748cd7199205ae65a8cad16fe32ba0b4ccf119b62e2466e416782ce318c0878c6482cf04d46334165999a046c667415780d2058c65c406982ca059c0ab813d026a32246458c8318ee31e46398c6700d231920b3c15f193105960ae8ca682c7058c0af815b1935058e0ae8ca882bf32440018c9282bb327c0888ca082b704bc0ab8c8c825f04e40978c7c8273055409c8c6c82ab05640aa8c5e82b305640ad8fe11fbe30e20adc00b188d05660968c5482af04bc09e8c7a825f04e40978c6a8273055409c8c5c82ab05540ab8fdf1fba30da0abc00b188905560968c52827b04bc09a8c68825f04e40978c5a827304e409e8fdd1fb630d209ec00b188504e60968c50826b04bc62c813502723f647eb8c308273002c61f4135825a3132097c12f026a3f6c7ec8c32826b002c620412f989e04b65a58c4a80172d1c61e400980122f5c005412b80122f54005412980122f4c005412780122f44005412380122f24005400780122ed40054005800a2dd40034121800a2dcc003411b800a2dc40034003800a2dbc003400180022db4001411380022dac001411180022da4001410f80022d9c001410d969a2d245b0410b96962d1c5af410996922d345ae4107968e2d2c5ad4103954e002a07fcaa5001503ee4d5800a81f320a400340f7904e001a076c825000d03a6411800681cf208400340e5903e001a071c81d000d038640d800681ab206400340c7902e001a061c7df000502e63458006816f1a2400340b58d0e001a059c685000d02c63418006815f1a0400340ad8cfe001a055c67d000d02a633d8006814f19e400340a58c7e000a051c63b000502862cc8006813f165c003409d8b2a001a04dc593000d025e2c880068127163c00340918b1a001a047c58b000d02362c480068117161c00340838aae000a03ec54f000d01ee2a6800680f3152c00340778a92001a03ac547000d01ce2a1800680e31504003406f8a7e001a036c53d000d01ae281800280d314040014067800e13fc0024065800e13f40024063800e13ec0024061800e13e4002405f800e13dc002405d800e13d40024059800613cc0004055800613c40004053800613bc000404b800613b40004047800613ac0004045800613a4000403389560022018c295000900be1448004805b0954000402b84a60002014c12b0009009e07d8000804b02b40024023814e0012010c07d0001007e03c8000803b00b4000401b8056000200cc0290001005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9260898642800f001c12441cd839a2d4a214c9e516ad109e4f38b56883f27a45ab43f782562d020d3c72d16a1063e088855882bf0024270412d8d2a29cc36740bb834e02ec6918d190c52346a05dc3f7031e3414096818f1a0a0fdc05d815f19ee337c0c5837b02b6061c0b383b5030a31c45bb8c72825b33c467a812d02bd02ee66d80bb19b91076116820e80733b9c01c8ee8882b2d442b58ae50cb21cb21afc35f12d20d02203cd9b0e0a3672121c24316ad10161c981068803002426084e082f31bf40bc43ff83ba02a4380810c87fb2a2c1fdca5d183229521dac3b51909063e0c78d0c807b00f47d443f9807a3e9a1fbc18f1a1d056e0ad8cb086f70dec66043f396aa1fec4c0890887cf11642218b6287bf2d541af87fb12210bce75582f31d590f76002810a87b3389c0c48e2487af37ec6ef8dd687ab3aac45b8eac87a72a6c2278b5887a3047c1f143c996a607340e283e300460c421e1c0cd0992083a1ddcadf15b62d921dcc93b126e2d921dbc489077908c61a5836b068d065622a81370831064634d86a1021106261188b5282d3085410241658d5e1ac4084415796ae0e3c21183bc82ab0f7c5ac4139821e143209ac6ab0d4a0422090c83114d621fa035cb510e6a2fe4398406996a22b8c327872c804f009c0158106801704d41db8121027205746a4815503220624005806902ae05946948d191a56336c0b4806b19ba346c2e18cae80d732d4664806b19ba346c2fa8cbe80d7335c6628cd519d633f40358d1083130624672819501ba33e20c8c19501ba064467e8d13001634aa1dbc12f1ae504d66c28d83076e04d46ba43b782ba35140da81bd035304bc6b8415d83520edc0c78d1302ba064467f43b79a4e063c6868d051a4a346c5ca8d18831f057467d8cf902d2057e09e8ce082bb04f40c48ce6827b063c1db83b902ba057c1da813c8773056c65943b786f6330a1dacc810a76320a1d9ce33000e38d21d8ce6d000a39ba1d5ce7b106a39f21d0cf1313463c521c2cf7b14ea3df201ec03d1f4a0ca47d1403d807a2d5a1c1cfc502563f1a0c9cfcd00123f3a0c8c18919d6064c1bd8157198d06260c8838302b606221c1c37b19890e0672f88151cc107160e28b5286ff2d44571837d8cae1cb21bdccbd0b0a32fa1bcc51b0da50dde33186f486e7297460d8a5686d31ccc5a8436593760d8e5368a5a86c3167c28a850c86b704942c281c486af16742cf8108869b20c45358a5a86932a4c0ff8349101a0cea1a4c31311410cee0ff810886732d4405580a70e5d0cde37980a900fa043219acb5713ca303c4f3409f8122027c30a433385fe1dac12e4331920e2d52197c72b16a102a637780a90de50bfe3b7877303d90bf617f82fd02150cb652b8c0714bd0cae58489c515910ca657a8b50864b185c04683238c460432190c0cd06e20d0218ec0cd099a0d0218dc81312650c560d08151099a08b4101431390862124084431187da0fbc085430b817a03040834309874a0e8c08342fb883e10a45b1408d8c2e023430942f992122d5214ac489071e11fa138c9e116ad0416082824e84b30f945ce83de84ab1c6438a8b64846f168c4b0403d9f463e9414a8ae716a900ee37b8bdf0de9006600c823e8073253c4a4810c806f27244e38108803b20e443b401b9b4236d200cc037007a006400d801d0076096401c825504b6000c0878a73046e2d5416c82710d2a0a1a17acb0911ce0bc640782eb92662fb449642e190262a641224271905e168c43c85eb0c4207b200dc01b16a502960528270852719a44fc428b9f1e049c7c8401b8072095401e801b000629cc129828b0ca22d42145c2eb1526268c29c82e08037095401c803d0006006c116822b046208942bc8a9314e6268c29c828b05c1006e5398b51021e000c4d18037007a096c00c801d057e25fc5aa83070a7200e4008800d04a619443258a9305c215e4160810905260dc400d42eb8aca2d42174c08b0126187a171cbad04090a2e37e828b0de10b8608681ed100a20c445642dd845609f216dcf5b1eba286450d810c851f04343fa8910846f0a3c2b38561046e1fd416d810d02121bf434786ce85b70a3c2b38561046e1fd4084864502190b661a08bc506790b5e34a8a5a85ab3b1476942d38d2a2a4c41882b882473c7c0918f20859b2a4c53042cb9f5e0b2a094c1291f710b2e0948fb685931a3c3348220858b1efc3e7827d16a50b0e4ff8b58851318645ef861a84db09b43ff8b56850f1b3405786ca844b269c29c8282803700e434a8a73134600f400d801d0032000c4bd8985049a0afc475836f050e1e543df8224850f081c14387ab044a1b345a887b70f9a1c0c5b2825115b62b32112ca730d2a1b341448224858316742ac42bf930e25c419f42bd900a24c2125c09b04950aee5498a588573296c6178a58854f1bfc3818b64852f049c14b42a19eb60fc47ae429788360fa421e8468852b3e8c2488fa485272d44405882d048e24a4148885503da1fa40508aad0e610a464558be311510a3e43b8c1710e90a364a58b6482533ecc0948fb48517029c05486c885131b7436c8282850f043c00689d102d609bc2ce855884df23a413742258dfe1c0c1128251125e252c5b2828596522d12112c7030dfa0944112810c8507184c5f8861485031efc2d0861284ff2d644e2818084fb) (ReplayFast.packedGroup 6 0x111a09ecb230515037609e80dd02cd164e32b8b508b233a3c74f418d9b3606346ce458f916a144a2a7c16b0a9d1636331844f016e1bda2adc55b093a1552295cb5902aa2eec1f145078a3e141c295458b96a2086c2a986510b1302d43684587927a15e449745438a861b3a2c1cac1157e29522c0c8b50a5515f64e785768af72a3c00445778fde118a2bac2b10556041a2b9c1a10346041a113c227040d15be4528c11114d15b629788a485a729cc16945619c9e09b4728455b9612128c5ac45419c9e1ff472843eb87d615022acc933012224a2121cb57137629ac32a82428aaf08641098b628aab2b3c6178acc8aa72d4410d865106d1154605983688a9f0424323824888633b7c7784081810210c22a6c06100ba01cc19b454b8296080a13bc27704ad1526402893301da22aa13ec22d04f9151e0f6810d100a22aa2a2c355067d01d636580750da104b6096854397ea1b322a0c3e916c514fe40587f1137a118a29ec343177e0cfa293cdc91bbd144e2898c110a4d14ae28f85188a4f14c454988a68a3329cc43c8c0b10f5144e2988a93114914462b1818e85c314e4170412183da04343fb81208a1f19440d3450d83c2043440289328a17080c5d182088a13147c43c850780fa1b32282c5130271140e3288469016a2d4c368869705b9140643b807710fd0a3e5aa81e303c215a414744ff8a3a188c2f7444383c204343fa844289fb2f941b444fb8c4215e430c44f9884a065227bcb550ff62bcc17c44f58a4229e443b44f38afe063a21fc43f083113c64bf85210ad61e7c2f444ef8426088c10444e58f2a1392194caf706522d5204bc1a7012e0da2276c6210aca17b2275cb57099e13621f9cb5515e60fca274c9cf02d6059409c44e78f1e1396348878889c70f4c22588a089c3145c09c44df9142229406a833689bb146409c44db8d522a4c52a44d996ae107c21387f70caa0432074c42701d209c226bc7f108c513565aa856908ce028421d44cf94162834086440587221012260c25f04ad12f613182568233046421b449184560854099820e84b309645ac4329865212445ab44bb8b62063a1fcc2b5056e041a1d8c9c1138604220fac9c10363202c231412b92de04ac3d081f4830f061c0d843ab9be238121c2cdf11c150e0e6e28dda870337146f040bd817a364a1bdcd791b2506de05e8d8c835f35e46c6412f825e0ec46f9412f825e0eac6ee412f825e0e146e3412f825e0e0c6db412f825e06dc6d1412f817a06bc6c740bd832e04bc6bd407f822202f404281a300fd0b06474855f022215fc160428b8f4204ac4be8a7d15e22d0209ec13d07f1059e09e8d0902ce0e046904197827a065c1bd8d0a807b0a2c01e43b3876600f225bcf571ed112d679a8f4689633cd47a244af9e060702256cee31ded12ae7718ef489533a9c75b44a79d523ada252cea91d71127e0dd8e9682eb38440ba44999c2605d2249cde91bfd002e0058dae8917002c6d643f99a12065a09ec3f9027a338a1fcccdf19ed064e7de8192837b3eec0c941b59f7a3f020d4cfbb1f8102ee05d8d96830b02ec6ca400b8176002c6cc415d830a35f205dc3f9035206f40da80bb02ba351a1fcc1851b010f660c28d7e83273efc0c941299f6204a201ecf9f00790ed67cd83f885173de414543b39eee0a2a0e1cf7503850e867b981c283833c440e041bf9e1e06fa091cf0d02460e8478c412382463c920ddce5d037506e672d81b8836739640d941b19caa06c20bace2302e9067e710819e8317387c0c541879c36061a1d8cdd90757370c1c2cdb30707367c0dbcd8b035f04bc6bb41979a3e059a097c381025e06dc0d78d3f1a3a065a097c12f1ad50e06683837b99be33ca0adcc7302b5071e638815a8327071c0c983831f95064e0c98fd2838f071c1bd83831f910dee0c98fd085170a2c7c683851f050a2e1458f968387070c7c583851f01070e1458f94838307041d08f1c8383048c79441bf837e0e8478d41bf82463c9a0ddc1bb037e0e0473541bf876239e20ddc3ab1d0d06e60dc81bb070239a20ddc3b11ced06e61d58e84836706cc0dc83811ccd06e61d88e7483670eac74141b1836206cc1c08e6483670ec473941b187563a020bac17503620f6471841b1876638fa0cfc1c3033e0f64717419f876638f20c5c1c103160f64716418b876638ea0c3c1bf030e0f647154187876638e20c2c185037602ec6a181b2830b04bc6b7416782ce06e40d8819f1a81059e0978d6c82b7062c1bd815b030e059c0c283b488f7270c327824886c3064418981090a6a0d821efc35507bd11de1aa8b5515c20f7a1bbc6fd06ed11d6539823a88df268c4a8834281fb044c1c6810101f90de63808378850b043c1b0410596ae0fbc082400980120a12236cb0916b22c3c10f8b5288d708145d2820888d32d4439a8be90e65093e1278b568593273416443db87b62d62233c73116a111963978b50863f0c7c5aa446380021fa222fc9e316ad116e5018b5888af27f45ac4005800a20aa229c9f916b1113e5008b58888f04ac26d44458236166a221c90f16a911064858b5484af000412b443b921a2d5221cc0030aa10ef61de8b56886f044c07e4327864e2d52218c11100fd00d60878034878b0f145ab43c187822d5a1dfc3bf16ad0f961f28b5887c70f8c5ac43e187c22d62093c12708d1))) (q (ReplayFast.packedGroup 6 0x1b660a682dc8daf2d6422e821e8d9f23ac56446c78652122456844b59c2e1a4c70a40bb896a02ec3628d90817702ec6d446c59b3636745d58d868d870c0c2a246c18ace078a2dac4cd018a0b6210fcb59093a087a22fcb5708be303421345b18b6216d408446bb9252307449546b994be301452a46b7899a052c107468f96a22b943cf868e8d6b031410a82e385c6081a353c2990d4d1ace09a86ee83fb239c0fe46b1952609ea146c94305191abe0f0810d101224ca142c04b050919b6189866c8d4f0d441a3439b87360e74343428583220a1228ac5150be11a8e1028b8b0415124e2498de31bad15065ab8ae304e1140e5a88ae3012d12c62d885b502d511262818b5087930f245ac41c1838211220d9c1c10961062e0c581b282bb05746d444b5817636aa224c449096906ee2248f42837306e42a081bb1d311a860dc8e948d3b06e47494687819e1a1a251c4a316a51a4e3d38b5081eb014c07a449f80b2273c24f44d780aa135a315ca8b138a1712313c5a10c4d162e10a858a8b1b16345ac44d589aa2d422dfc2ab060216fa0bfc17f16b10026548800889bb1a4c26e459b80be18aa2bbc82d0aed086e10a821b0b261b2a2bec8390af914fe41c853e83eb239c0fa44bb8ac612ea1e8cb59093a0f42156c2ad0b3518c641f86308cd714cc33546258c4a2d522bdc99b0af50dee0b9837a81cb29cc072469b8ff629ac43b469996ae2b84074469195ca2b3a347c64b034d0dfe5a8856b0f3e0dfa2cdc39b0b3506fe77f81be841b2744106468d8a721bba345ca8b01511a2602d80348d0f0344083468586de130c1a346838c9e0922318c5330c611a0629984e08c6b14cc31a40e381c604322e6c5bd10161732288c7010de90fde57883f6872f06242854099834a02621cac395072e041a27ac51116ad12fe3fd84f487670ecc25841239dda12fc77e81228bdf17b45ec85ee8a931c042a440b7816e043216dc2a105b62d6233fceab17863ab233ec9970cf714e44524613932e184a194c32916a114ae5ac83ef022e14aa0bfca8902fd19e609d813f020d144632b8a6d04e103d60ed851081e30fac07880f506210bbe29082ee8cef033c1fc40098f9a002233aca8315220ee2339c0410cdd19c61058b850405032606480348cdf041c18580348cdb14dc3498515027119ae3498284833b37ac3148dec8337066c0ce8b628ccf11247a046658ace0432330cb59089a0f6a1f1cb59089a0f8a32ec65d16ad115e5ac845b17fa115a32fcae515a9197622f8bf7083d193640784628c9329cc53045d394d6174a0c0ca9903010c6e4c8831a8c8f203c40883e48bbb2d5c08483b10bb9191641b84628c8718fc5a9464187aa3ac22ffc355060e14f2280c87f0a0203b408645978f6e165a20dc41b087d0c8e31083228b57195c53686ca89cf1efc2734523839e151226bc3b109ad12be4bd898516c9127e136860508c50f6654288b30add0ece2ff84ae824717fc091417382e60f620c3c541030d06ce2a081b2837315040dc41858a82127a0aec1730309056e0b9815c817b056c0b980bc817705cc05d41b782b605cc0db412f82b605cc0978e04832f05cc0ad819681bb05cc0ad80dc838f071c1d9403d838e00f20e1c1c703850e860e383a0896b148c25a44b18a4612c20dfc5ff037d07062ff8f05038112fe2918f308893148c7994375930a0fda136c7fd04da2d5211ec4a108920dd411e84bf02bd169e2d385ab02d518fe08e84368c4f1e44313463d828a0524083463b823e073231cc0cf01a2101231ac59f0d5604e2319cb550212187c3f782f88c63167c35584e08c5f05440a981068c5b0f5c6df8dc88c57018429683248c531dd43b8810c8c4f1efc35487888aef20342bb46258882302c21d461f91ba237c08446198a722a64450461189a62ccc23542a5853e0a9408344db9666136a307cd1b0c523462306ccdb0b4a33720e5c4cd0395182e0a5822b04150bbe3cf86ca85db0bb41778b628c1326444b04605905a20cc08445fd9062296a2b0c7f304e1122e4cf899105b1002e0b9848b0ac2361c0c685fd001515860c2800a831b06346ba45239e56274c796417382e62d420e3cf871525056e0ad8523038d15062a0856116a917fe78489871e0d17f60ae80ba8887110c5aa45fb828217e6225841889bb16dc29984dc8bef112c1ed45f58436164c0d345e5818a1512028c051003200d2230c461089a29622f0c14b029a295a071c0e3089d177e5ab86550bbb1fc413845db8b6616dc08445d98e021a5409645d781ce031c499427984ae166c13c8a931141175601f80348ba72d5c08684d90fee03dc43f45d18c46147427f8be50bd5173e312862716c917365498539026a137a027c019009e00d22e4c44d0831171e3cf852104b51716539827a8b8729e432b82528b831e6c3d2825c8b7f098c2cd45bd952614e445040e590f2039443b40958d2a02522a7c109026a196c2a745bb96a21e7c32580968163069c05884668a1f2d443cf850e8b3709d412b4599808600d2071c0e308a5152e240847e87a70f4c4524099893a11fa03fc09900fd025637e865102ee2f743694081812a020204ec22b0a95023e047809d0c2915ee582857a8a931bf408640919252152449980910219165e37f86f281270a9414f85728117024c04586148b2b3d3c7b04167891e) (q (ReplayFast.packedGroup 6 0x173a27dcb59138a2c2439683ff133a13ea287c99d0dc113de46a840908061034207840b153a1d042e4845516b22c2413f881308b602b425a43cd91aa00dc2048403081e102c54e84f70d2a2d442b5879f15ca14bc5a88ae5006e1e7c2b584f711aa100c207840b153a0dfc2878b570e2a0f3414a450f8a1e01ba297c47100de10dc5ab8489077a196411a450f96a22b942b5850e87ff05e4086852d07fd13de46a840908061034207840b153a1d042e4845516b22c24409817f08b602b425ac99d0b0e204c4ce86af0a5e09121e0c3c507820ca43a1443b808a19b2037c6950876078c49b893b0a360f4c2f485f314ce29c431b806f16ca06243e0867088e31a545a881770ca228d438e832e886f1a545a88657046901ee01b869508962d442b581d90d8201ec34a8b510ca21484369407b83c6146c1e985f3147201ec28943d38e02146c36643399b0e06dc19c41b18fe606c21e3c56b0e9900de01b837f16ad0ede535883114c10ce6203801a85f313ec08642798ff60be20d3c3230b3614b403ccbed0c3901be03780790de504065248a4f159500de4bf8b510ad600dc306840f0816040410a85c682030b8c5a9403791aa2d4457280370aaa069c5ac8101149e2ca4591833882032d4401b8101041a09e40d08b528673112c29c8a9d009a1edc57d825d0add069e5a88ae5006e2c242aa410196a22b9430680c50b4a00dc207840b153a069c5ac844b0a720ce4204840f020218fc5a943398d0e013413c80010312011c029820d133a082c2a78a4f114a1a4c39942798b4a1a1c00082c102120c4c09a8680834f2d445728037161215520b4c97f0c65013622580cd089a14e42d2899d050613ec2bf85cd1492293c5654037806e06945a94037809a2d644e2860d0812100c207840b153a00dc4758471060605a45ac8b0908e21b6c0688687067212d20b4c20516a21a4c572856b12fe13dc3a240378816183401b8b510ad62b9420782050d2605a40268b59138a102420188d5161225fc13c86310e5a0b0412d81350a9e042428e81a70cca19a423d8659076d0ce60808437078e04945e7844e806f03142d2804d16b2271420588d516122d44572856b12fe17440bf8037133a0ce414a856684f32354407857c809b09e40d28b528033006402642798c1a103c205897f10620f4c204840f0e3220c4204840d081e14e413c864287a705a41028b510d2615ac39c88eb06060f4a39ccb510ad625fc5a88831081623545a9849d052a0f4a13cc99d04f11c6636d864284230844111820a8d7720ec355871889c3229c5f088aa83d314d4270403796b22a7458c8813133a1aec2bf857916b2204c41886310e4e00dc0f6866303d10f4e572899d0a72096c17c885907a5190e34381010c850ed645e810c844f084411342cb876a0b2a39ac481090a2d8a306cb511666189a16ac73505a902f630680bc836f18340db412f8c1a36c409740dd8c1a037200dcdb10035002e6d8800b1b7a374a094c73902510b2e39c82ca8eab1cd476047539b6236ea3a8cdb11b711d3e39a8ec2859b1aa45358b33137620c4166474d92fe13da3a5c1ed0add1d264ce853511410cce08981e483e30ccc0f8825c809b013401a4347867e2e341a3433d86e2033419e471d96b2198c05c871c8e8f2d643318a0d0e390b0e080843681672d64161832f0166029c38e4745877a1d0e32c81a68b7b26742de42c3815602e4161474193a627142e48b588e7f193c2a0408d8a72023426f43fd938a0ff239ec53915261bca1c2c38503151cee28f810c8cff19fc74d47398e722d647d58b191f591ce67d584a31f591cd675d87351d76236475e473596aa0c1c75e43d79bca0f5a399cb51115e22d40f682678aca099c2f6c5ed17b617c22a8c0b90aa1099e0d3826708cd046608081188c5b375c6f1862c8e6303141ac833e8e57011c29b872a8ccf199c7a942d794e60b5a32ec6a907f9055e5ab826b02ad0eae1d5818688af2d5c505865c81f308b4066850a81c3038407c84568e5f0d145e083428e5b2d64404845701f20baa305c4cd0c151cae189856e832f18340cb47278a722674456433196aa25fc2b583308c8b23843224723907220fc084472196ae29ac20f41978c1e065a26ec83d09b91c7e1a38b9106891c761618c15089d1c6e1b5834f06811c6629b871884532d5c085826904511c662d684e08e2f062c6fa8e088e2711f423c8204896b079423881010779009618f8025064d04765aa856b0e2503f608e80fc831712d40c54187896a061a0cfc4b5033d126625a849882eb12d40ba471596ae12241c483c48e272d5457282f88e17168c4b8896088c7215c23143d388960f4a37ec4050df7108c20c468f92be034c19f465b96a215ac34742498456080a02bc0cb00ae00d20f4c1e902fd02be32d8249015e1bea243c487088d1be6263860a8deb117c07480b902191bc657288d5159914063c887888137026c47c88f50a01144629885108ddf198c38386f68c17182c5c2809c8ddb14e43df80a88dd33aac4618eac816f01d405b86d08dcf1b4c5ee86d08cb319645a8444380c2019422146e18b0e143236fc5310e021bca332c66516a91b0637e8b550e021b042a441638a92195c0b146dd966e139a2b3cb5503c6159c35746658cca078a267c4cf1012116a2fbc5f716b11b6e00b801103c9) (ReplayFast.packedGroup 6 0x23ac0e582a301e60d4438f899f01a2033c202826b0846308447386c7077a0c9c1e280250cb200a4018810b03920b1c024819114e60bbc5a841c985fa07244188a930cf503ce0b5863081e3238c7b682a311aa2d541a888eb099a0d1a077c18302c21d0a06ac0f101e603bc18840c7818e035443d46778cee033c0688687080a12f23a5c64b05dd0cf6266833c849f2d5c1c383eb049d1c761c384cd055e1c7219ec2af067912ee549874a810b2d541aa8085063d04860f68831097604823afcbdb10f51d76116857304051d6e12f82ac86fb2a241be4757938a1d5a0dcc1b914b11d6632b8ae3084d060e083863d00b6060a329c65316a11d5e5988a89108a1ae23aaca6b06590a4e4e48a8b05251d4e4a2894d16c91d463f8864c8e9f03140e6474d95321c9a139cb5904e6042a358c16b14e61ac23a4c815097904565ac810b062204522a0c6570a811d1654e844b08a619a22a8c0970aa2043211cc4cb047206e66158a56835b0c2c28581ad03711d0e31e8688837308540dc473d906a20ec16c4343933e26541a144b5862612d239cc52114f21b52399ca6d14ad015e08383f900ad0bde17b8126846f25c4471823688671a1c2b9824882cf10cc0b3472b86061b3a232cb5115c6119238ec4250bf509ce188827307c91c664bf85210bcd13963df84e489371484366440186de126c200445796ae1fe422b471584ea11b219acb5714da26cc19a470d85aa12aa329c56304150cd65ab8653141a0cd2384cae5051d165649d8594897f25fc25f44698fe613d205acb510ca21b4405a8468816f02dc21343e396b2047c1f146e98296133420c4595926e078428f86e8837b11a43688075037911ce5ac8f4b054216521d7c3af07c9053e0ed8472828f053c0a347078e220ee208ac11507c51ba612a86cc8dc30dbc1a046dd96a6127408f81c48c772d4c24e863a83df07bc3264147828e041a36dcdf5033d126634e84988bd7147431185ea8da72b1c5628a548663307419846c1869e0faa359c1e10e1a0ee20c9ca5f05721aac0b5411d92fe0472094c12903251abe41d8b3914b11a9e4978c1112590b864ce82e08c33204c4ce8618881f15a420746a3813e022c31241a780be069a347c3230bd91a363508ea28d0307b42a385310add06f605a81e0835306a40de466d8e0e1c245b241b1937a06c20d7c0dd035d126675184399d6619921a4c30306a20d1a186c30d061e1a1c1a443cf8e1a10e20c3c80b030d07ee1e783c083d324f449841b98cf207ea0dac8330b3e07a20c2c499037105d60ba8184825304a40da41a9825206a2332c74f1d9d05760ae8752817702ec3a9419f9c1e067a32fcda70ea109e613c8b548363234c0d84649808a1caa221c067088516fe269868e8afb16e436e4285808a0a1207ac04501e9127e02a849e89af012c26b44b3870e04dc21285c8826312cc09843c7878e2d52294c38b0b7d061e46e857c825f04bc0c345058a5214120e6c30306aa14f2011c1c5004607321c2cdf50709190e334827e834f01840d34641860605f21e1c1a5045a0f0a1bec81306f918de1aa81cf0a790e064ca83de864b19a423d4079864601e4192401b80360e02315c22d034a142a097cdbf025d187e18186a6846f2cc441d8995046d1876264861c8b830c4c2e0461d834a03e22e0c8130b79138e3348682881305ac1ee41d983b202c42044375964629bc3d28374890b0a942cc421d96ae0f145cb83be826310cc242835d043a111a08cc13102310f76599840c83e32d440f885c108cd0d2633c820483af138c30e834883a737ac6f6819d03ae074c1ee41bb83763d4a1daceab1d5a1ba41da461d826a185e40686188c1b0c8c14445f38c821d52297ce9f0a5d03ce07980f08bd305ac2e7c13507f5166e706819e8b1b36943a8457794b2309c52a4567827603f2297ceb10ea913ee00d8dca89ef1efc34644e780360e0a19dc1350675138e42183130cd21aca26aceb10eaa3b3213ccae104f1062e704818a81c7163407144bb8a3a21e2002c1e10a8e04340f68c110fea001225ac5b1021214d409c43f385fe07c21efc9691076258204dc35914d62bcc1f983df0ac61c8c04d4473821211c62bf84ba88772d5c3fd8a6b15e609c221bc9c516662c2432f44158fde1932207c93d0c4910365728aca881720ec530437d86261d22105cb5115e60df201bc40b16a2196c01b859f0415102e5ac89c50cb600dc2cf83570c3e15dc5ac440989aa04321e6cb3309cd00de4bf803686c308b40668202846b1c8c315407b809a0422037c8310c9101360878360806f00dc3cf8b50806f00dc46a840908062d4432d837f082a2b941de84730aaa2c245ac843b041500de01b879f16a100de02688d5006e1024201840f08162a745a8856b15ca01bc5a88ae50ad623542048403081a103c2058a9d0e82172422a8b591612204c05984b480df01bc01b869516a22b9446a8409080601ec1bf8319077a196411a406f88e201bc21b8319082a0ef2143c52114e60a1a026c8d5006e1034207840b153a0f3427b804d16a215ac57284e316a2196c21d820a89c72d6423889c5161201bc5698b310bca14842f4420b858214e44ce81090626202c271404d89ee1a541e688d5081e102c54e86930f2a1ea410582050d46062427d869511aa26742bd873d0a72013430b870315b2)))) (q (q (ReplayFast.packedGroup 6 0x88e111820e82bf12840af42f191a60bc202ac05904de0152039c0731141095e1d7825682fb004c00681cf02f91c6613682630c4d1b5e31387228af72d6413a86d687df214c43088a482ab0a6c0a5857a822f2d6408b83ef02a903f62b980fd020d1346349878f041104a60d484d102510c8615783208e0f2a7422685768d232354348404d939e05ac4e8804c8dd704dc3a0842513762d5a372c14105c51b066c384070d81007653587f100390f8641c83e08dc718f41244437930e14f2173c53b05ce09121c1c8ef086d0ce619c838288171a94598840a8c4f1cfc5ab44a78c4e3b9a252c4a5094e19fc75146e190261d3236fc8310d011b1e4188546883f2d5c3fb8a0b083d1b066c8858c883f107c5ab46b78712026232ecb33138a1972358cb0911aa2b52111c223045e2d8a1aec35d0d8104ae095825c81cb148407245d78536175a33bcde31bf1126e539849a8c871edc3e68b648c3720ec3aa452f9d360f5429740ab8f1602aa07bc0f708dd01ce03988aa8853186c5ac42b58e460ad220fc41f17f210a231ac6570da9189e3a98ee88c372a2c3a3460d95b62bec2aa45ff94f2195c17745e596a201e22ebc4230bf1174e21185c889e723a427945c3865212241a4457b8846115420c443d884600dc20c43e984021c1a055c7b102f5029e05380aa86d3174c5ab40ab81560da2154cb59087a0fa4057414382860aa42cc44bf906212fa278c4f10f3e15ac5f887188ae314842e141dd8a5a1c040ee4401845e1144200456d8e760ada2aec8d50bfe2d521bac99d1026156449481ed0afe18143a64147938e0dd2060c0c10082051a2a1c2990dc1111e10c84468a8304fc35a43ed937615021e0ca930dbd0ade34a85490a8502de5ab865714da12d40c880b684d32d5c13483ed0781006615b801887630ec42a0cae3069113f615186e889d70a8c398447b94f211ea272c2b7039d0d2e1b6834b0e5d133e45a856c896b2d5c32b8a6d01d1128e31e82dc88f715045ab447196122b220d8c843036111be3af887e88cb09bc19544378aba15c40c7441589462c645ac43818d261e44102415d82ba366c05d815b1aea2ea46ce409b81362d520f7c8310d6105960b284b4828f00443a14057828e015a02ac05503dd0c365e3830c86fb23441c040f380b203ca022c04506f9103e3ac8b5687c326dc3a843c58b4213921dbc40f16a9047608e8b5486eb234c20a436391aa10da1a4cad118422b2a1a3cadf06e90cf646b8470866f261c2374327834a084217fc4c505460d22158c69506c50aae15582b10ae60aac2ba867901f90afe539869505710ad64dd875485032d5c4da8ae309d509fe2eb810c84e32c244994025804a2d4210ec27700510586549806e81a701d42a84025804a29cc47388e9026a1d2c29081090e4618d203ccb330c4d00960b0804711ce23a446a88eb1842238c5a9813502262744012807916a2153c7b6883115262d540698f6d11c62d4c012816111ce235447588e9008e044c03c8b51067a03341168141099a153c11e883115262d545998ab301f2081c11381a30d26085c1fc899d068e1a041a58565012e01a432c8b57084a093a069c3b714c22d5c53a86c70c4e2d5c1c38105067a03340a084cd047a03e411381a307f226741a3868101a6046c10e822904c600643ae40799526190c5ac402582c2044c023802510622a4c5a988e9184223ac4738f6d0a7226740048079124e245c409880505060a042668b5903121edc0a08b510a9e0c8c14485a505c6080c34981a307f20afc13888b3116207b41dd856506ea09fa138c56f0e3a2d5c535864f0a06048203ccc21133a002429c816113a220c4549807911ce23a409a8f6d0052091439388af0e3a2d5c1db8b23156607cc3db825d16a20bfc327827084ff0fcc222427189fa11920f9c2830af20cda0b0c8e711d204d40da8108815f2d641f28b9f07c101e613f80790af620c454988e711d204d40da85390b7a09bc0b5856f124e245c4028b51015e1e7c25d83230aca07cc222872506ea0fca03cc27f16a608ac4718f6d099a04dc47388e9026a23ac1578455067a18c4137816b02260ad408f871d16ae29ac5a8854f08f62b8c32786e504e203a403c826d0b42169415682e3013a10cc0d1868902c2060a15acf6d11d6238c19e863104de09fc19388d516aa23a461088e716b200a43348815124a249c40482830a5a2d4408986311eda0abc26681350a9e11ec0868b570aca19dc3cf82bf0a42096a13fc6eb0dc63db4266813711ce23a409a8b5304fe06d43df826f02262d4423d8b5709660ad415b8432864f2d4c47188d516aa23ac7b6822b0062031410a86b7056a0adc2b942fd8f8215ea0e4c40509f103ce0c88a730e9503c65f2846481a70d4c1a583ea804b07240898025137603c44718f6d054623545aa8351184223ac0e5871f01a61a1c4cf82fd0eb62d6401480f31516249c3a3860c85fb23ac46a8b5511c63db415180f111ce23a40e481cb01a60d4438f899f008e2a4c29c829305fa14e4311861b124e091217ec0490a9e2d42149c8050489072647388e90c620422079c06500c22d6454584ce80930c8c08685790c3500c626685e4804b3db40128a4f11d6238c46a8b5503962d5c610863104de044c33b8687102a16f43ad802985262d62012c8e911aa2d544718b571eda) (q (ReplayFast.packedGroup 6 0x87c5728003102a091c49c81e10c52154a05acb570b262d5c5798a6d051626ec34c80b485172d5c4de856084b329cc1f48b270515095e5aa81e716b201e4062846b0d2608545a9822b0db21c4431d8b5714da2b8c2c989bb0b5601d407486290bc60cba100c27504ad079e0d28b52822b01e406284c9022a0b745a9411589920314011829d03ce01e45d28b590dba16145a984c9018a11ac10a8023028a05240f2853d06b20ebc5aa8693106205342478437133a045455a828f0129079e0d28b52804701e406284c90046052c16e8b52804701e40118b5314e603142648a890db227142fe411596b2127408f81a50df229cc41882dd0db21784230844907b6205456089288047008c03c84c9018a2d4c0d286f90db211d4549407390621602011c4cb16b2008c4188079018a01cc0f38b5716a6069436c84910e2223542358ae50d260edc55f811483cf01cc01184be80e701e406284cb00e60b745a9407396aa132c0628b59029a04cc5d28a7316a6069438884d1156a2d5c32b89bb00ea1cca011c07900462d4c0f381a50df21d5a011c07916a608ac0d283b90942267403c8b53034a2d6411586dd0b0a079c422849d023e008c37c863b029a04cc039807916a62cc40f34073889208045ab8073099201e40d280c5045611ac268825887731324338425995ca267446883bf0c5209642a9810c8403211433f8b590892234432b8a6d0e0e15dc1dc821f151e2054100893083cf08ac26480c50cca0b740d5814903cd128603c8b53034a1be4250875716a62d645aa84a70e222d5a253c07916a6069411584a1094e2cc425044a7894e29b442289bb0bc1129e264867089432d5426480c50d861992224c9d307121b120efc44d03be1bea0d5c145035619c21dcc96b0f420fda11cca73107608e2100c3b90f32080436843bf92720af20d8c1b1016b195c5798653016909662b48775094d0456539848f08922674286402f96b20c4408a8259005e0efa05ac19114da02d203ec07700f90f4657d869080e72d6424e800306220f4412c8a9d102a01ca0c6c5250d9902f6029818d01790fa62ca865107d21b9a249c3db09420faa1d0ce9b07aa12a20e3c43103530ecc0df84b70cce071c7b281a907420b2a038c03900e21cba242cedf095905ce0b984928017002c24941c79f32071a01ecf9900790b2e7cc82ca88f7003424240ed926e03b20eccbdb03b102fe00980be80cf019c23d45478e722d52260c79f0bb108ee212823a82c31a540b0427984f22d5225cc3870bad09a625c826885670c042604051856601420ffc1ff16b1015600680548a5f20c42c7407f860a01fa27ec387089a13f2283ca890bf9123e5398506886b2a4c39340bd817a16321cfcb59073e15ea163c435058d01c601c870f00e1111e744852e885f133c2a34245933a09121b3c99d115102d603a8097016a043203ec07d0d910bde21782f684d310842478367088d042e134810a89fb108c27e473b8f262d9224cce891d360f5424c452f9d1e14ba15dc6a905751a3674d868d0e751c4626487108be73a4474f85f28e7f2d540f087388e770f5421c447f892a11fa39cc56311ae1892399c45f01d21542388c3890e2119b658486f083a32b9446a8912800f0744003401b803619b222dc971086d05fe59983ec815b2d644098a8908b602b40bf40a7814e025c0864195855e0652388c303091202622d7c5af0e211ba65aa88d50dd11c4659b82848d3f1a7c5398b3314b1130614f84c080e301c401c45499d1e1522253cae508cd01c638884a680db01c403686c88e630abc0e4454986f61522397c6510dcd19fe5408a6714b1176632b873889f720b433f428591c6182211dca75047506de1428d871a0a33c430781b709f5147e28f85d88e13234414742c784d60b1a374c70916a91b5653983d289670fe425945c982961722304c9710c1104be203812e8cff1fc40fa427992fe09e205fc0bf0a45152621c85490cfe3a7a362c73316ad145e02a810683b32d445aa856b15ca14740ec41698a2e05a2359c51b04b51a8615784550dd10816349878f0409080e0c487bf040501460a9805089f7101c27d469d898e0e3c20c41578cb2195c5ab848902ad19b66df818b1bae139a332c2a3152620d415f465f9a0a183c0db45d3931225944b0457196b2112c05741e98af207a2076c93b0cda1aca073c0e701da21ea2aec79f0ae105a60b48b5480a7014c2c6865f0d8a06ba142c2850d810cc65aa87fb15e60cc41e340bd850a02f22a4ceb50cc9129635084a486f71a84752419f8d3a12920cbcdf7033d062e6fb818a82bb05746e7400b82ba002a05dc0bb1b9905ce05d800a81bb065c0b9405381ba0dea023c04700b2014c545833a81370d5404d447b80c61522071c0e316b103f633c80fc881727442054383870e174a0ffc9cd03fd0b9e2d98382853b238c2ae418188f62d5a060c18116b1015614e80c08097012c02a40cb953a0b9a00cc0cb0031051e41c8146808b011c02240f380a603ca304c82f0c1115262a486510da919f6549867c8e4b20c426d46e5842a1b921e6c4b1079914d6549834c81d72124075428581ba05ca075c53505090226075808901b509c6409827083ff19a40c040e383fe19a437b807101c511e63a28108812301cc04843af89921d3a1a2c34508f20d02161c1250585) (ReplayFast.packedGroup 6 0xac0cc80148057049c216802a805f12fc5ab838705a500ae5ab84f50fe602da013c01300f22cc406284d316b22d541aa853d06020c1431e8b5303ce04b2009c00516b2004c5ab838705a5004e009822b16a5004e0298ae30cae01e459880c509a62d6400289d3002623ac46a8b550a8a00ac0138b5506aa03141c683a70752015c01e4027896a13d406180270d2e013a013ca6d0355004e5718079018a134c0098697040e1a4c2fa8a41149a014c5368ae30cae00144e9802700a629344ec81f5005d009e25a855100da01f42b7401380a629b4571865700f22cc406284d316b200144e98b53004e12fc1ac806f00462cc401384bf06b201e406284d315c600144e98acd14da195c1c6838b0026047c20a8a6d0cae05242b984d1036206f40e2899d0b0a0af2009c671040e01040d180930b1601840328013068220c429d899f046501be25a8041016a05243088573012600b419f402794da2b8c32b807916620314269800513a62d540138079018a134c571800514da0e341d3838b0752015c10385f50bc6086a013c4b5008202d40a281490c22148c0d1802680af2d540a4863d039e0212029c05304562d4a029c00514da274c20783a916b20e2c1d38ae300f20314269805311d623540428b550c7a0d5401e4053800a29b44e98ae30cae27ac03c80c509a6014c0118ae3000a274c566841514da103c1d48b5907160e9c32b89eb018a134c0a681490c7a2d4c08f85730c2213442fa858b012e01d4043824b038a043423b801f0ff20c7a029c2070d2617d404b80530fe200ba029c6930b1601d43fb810c807b081c18f81590be900be2af8190800b00145ab802315c600bc4dd8348805f04540028b57004626ec5368ae30cae109c074802f16a601e411580c509a6081c0208693149a29042a8806d00fa00f4584829d0aa900f6453880d13de013c2aa402f800a2d5c0118ae3005e26ec1a4402f96b2014c0028b5711aa12fc03c80c509a62b8c08a803d16a600bc124405396622d541aa807909a604540628b59000a2d5c536803d16a614f412481a306020632027ca6d040e01042fa80830321010605a8206807b01e42698115018a00145ab8ae314da26ec32b80e9084e2d4c1718693016a15445268a4100da01f42b740359e7a3d94239803d03860b2c09440158f3e126a004cb050011004e0698106800b01340b0807909a6001400a8013022a00342198b52800b008c0028b0900a629cc03c8115018a008c2698b5303ce00143368b5506aa07945848a89102620c4020804f14e62d4c002802300f20454269866d16aa00d4294818c806b2d4c0118005161201e4062811509a607943368b5506aa079c020883110262a2453982e30d2600d4169404f815a013c2ba863709161a2413885590a4a038415b4053959223a44738191151201ba027c99d01210106539830711d2239c19f819107f2141a01ac4d314a2005e06283f9091605dc04840058046014c572834900f2031408a805316a623545728b5909a6092417181e7002e001403c80c5022a2d4c5ac84d303ce087c1694005876e00d4418807314e62d4c5728b5911aa156c1698a4314a20f8c2c583f1000900d608a802308ba06b4008812c805f008c02a845d0359005e029802f06aa01e408a805316a603142698b5903ce092459880170126087c28b8107068201044cf8a73006a14ec03c811500462d4c26982e30d261bc40c38831009e2a7406585fd0ade0fbc48f819110b6158c0e8404f90622354236881503d209141b38a41050e07b2017ca73097e0d545a98ae516b2235403c80c5022a134c2ad81e705c62cc408f807305a6290c52883e307f219842c5833f0b9216d4291848b06320eb416f804f0d8e046c017405380a62cc40b0405382c201e4062811509a6014c0f38b5280a7077c1ea8079018a045401184d316462ca477c8b551d922d646ba8e0116a6047c1718dbf0432084c16983f9089a00c45218a510b6a148c2458301009e375c03880531a0a035c02b40719b92377c038871b037101c67448d7502b636fc05d817302ea1a4c5398b5905423d2c76b8e9b0a5e12a403881d305aa12ac33b859b093210c40df81c1096e1c5c2238ecd1db6048c0dd8f65007a04a416581c308e63cf479c865715c6140c2c586c6825b117408f822b14e603140c18575020e1a2429286950e0a04b20c6c45d018a08ac08f824905c6079c0c185730d2615d434a8705031a1a220f3c1a10491077e5a981e700f2077c08981a10c162a4c35c82c10625077e0f38a7303be13341b9869483bf2d6408a81df05a5087e26681de83cf01e4062811516a62d64269824901260e0c16940178022005c14f852283730b7c0dc41e591c62cc44e2847083732d6424980ae835b15cc38a8554809b0b0402641ab8cae0bba08ac14b05a5036654582d681a70a9433940b58d260854069402380f22d4c11581a5099219c40998079016a06ac5a9822b034a1be40a68023047229cc41d8115165a234406284d11612096418d402380f205240a28b53034a008c26480c503ca14f406c846a83572d4c03c81a50df2008c5aa83af0eae02d208ac14b029a06e205ac4c9004601e40f3825716a608ac1cf81ab035a0c2c26880b503ce01e40118b53073e08ac0d5830b08d62d6436e85850c76127408f8257022a265422e83890792))) (q (q (ReplayFast.packedGroup 6 0x1765ab8ae316aa0f1c2b5897f0876237c327872302d21a6a00ec01d166602da014c05d00ca099a00ecb51016e2ad45618b53003a00a455f80a10e222d643188a8b0cc6021c22940a1803a2d4405b8ac516aa04743f786310582153a043c2c1101e153a014c06300be2d5c32a8a6b0dea061a00ec087003a2d440148b53016e2afc56280a5003a2d4405b84f116aa0c0c5628029055e29cc290879f157e29445278083018e261c19185bf014217b2052c5210f3e0b04278899d16aa1c445ac88130ab207b409388330c0a28e454480a5048102862b282b6810f02dc0148b51003a2d5c52885fe803b00a45a980b716a200742658ac501421c445ac808705c1007600e8b53016e132c07c8029149e05ca043c3030996021c1578b31046102860a08b55023a1fd44bf856b02520c8c2f7401d96ae00a45a98b5101c20072041ca730f3e1424072402996a202dc5618029010603cc5a982c109e21c8c5aa871116b20362041c2c1025900a605b8b53099603e40ac819116a22d4c05b84cb05822ca455f8ac5156a00a45d1813f02760c34318806d0e22020c0678687072a15d40008263043a0422041cb51016e2b145a984cb058200a4099863103222ad4594806d0e222d6454586ad1586142c0c48083021219a437b8199005204cc5a980b7099606445a88ab5158a2ca403687110c620b045618abf09122d64285813b17460c34041810903122a2c334844f0d5a1bdc08180e30af215941a3873d133e07ac14680a10f36119a0ccc6bf05710566418817281072d6454586ad1072193415c88570dc101b609986ad068e2d540ac80910ad625fc28e852d0b4a189412d850b0f36062433a8082805306445a88b53016e0b0455f8ac3158a2ad4318806d0b4a0344067839501221c441818b5915160654084811300521a1c2ba874880db2d4c05b84cb01f22d445618abf032218c41608b29068e2b1455a83810492080c0cc871116b22a2c34a806d16b22a2c41c864d0572215c370406d821219a4071844f0dee040c036419982b204a40d3419596b2000440786870586114a048c3b7012106465a880b7032106061f08135030106465ab8ac3158a064429a406d8aca15e4233876b0ee602840368b6483230b045ab853f02690606192810881cf04d429a40c781ce031c175412d96ae06043f8812c8307116c19b8a930dbd02465aa811d0ad625fc3fa809082532d544bf856b0b4a2fc41c081d90bcd00f62b2803c81ef2d5c26c810d0fee03da072c5210f3e0394094416786a6085c0b3401b880e006a05bc3c5016e060c1708b5880d301a42f6418396a62d440c880b716a206340c141918aba2d5c38884f116a9063616088310c6216f4405854e830f2d5c0788732830702dc5a9861d106213240b9404980ba01220b9c99d0a7212ec2c7804980ca01220afc66b021105665aa897f0dd1049e4098a8909c101ee079807a81c32d542b580e0816f02dc2788b5081af04ec18640c3898a2d8c17d8172816f2d4c09382af16aa0c0c2628b5100f202dc5a98127003a2d5205bcb570e222d6416082370462021c0798234810f13140a08211010d00765a880790aba13140a0821101f229ac4dd84010c620abc18182c1046e08c406b808702be2d642148a8b083e060c1d283a3018602dc343899f04060e040ac8187003a0a020c3cb090aca15e40fe806980d20d5a0c1c14108020abc18184c502920bec21f8b6302e70d4c10b848682bf0e642fd814905f5021e0a08401055e0c0c2628295071e106c24a8b63042e021a06bc4c5028208442008303013a033c06883090292035a00ec51d0a5a007419d41598ba20be20a4c48308fd05162d285a1013904b60c885fe824f2d540938b5716a61c445ac869507f904a6086856504b5049e4dd8a6b06e62d4435282c10569045676b848481c32d5446a827881af0abc11882fb0329034e3078d0519e2372405e81b681870e8c1d284110d0e093205bc3a3074a1a1c04940878842021a02acf3916ae0b6c1da8054816b09bc1ba40ad8a421462049c2af099a0b6202dc1330532016c0688598812313fc086408786a6121a042c0bb02e5020e07686f280fb0abc039c0cd06e20b62038c579051101be34a879d0dfe126a036c98d125d014e678805280c333c432f40578d52299454186ae80ab10e40e340539a0a183c19c404f8be63b32024c10d009215e42d28397050500d65ab8f39054200d2020ca93137621145988a6d04f500f631085ec805f0db418e402d85461902015cb5903fe1192013cb330655008e06e86c080430574316400596a601e400281330d6a08fa00bc2c10c6205aa009c99d085d001601180050026005c4e9866c802f20c400b8b55002600144e9802315121ae420881e516121b3c018401796aa001403c84d3166203141aa80170a7a00b4182863d16a61b8c17181e70ae615d406b8688802f004c4098b0900f22d4c5448b31018a134c5aa800514e60b4c0a5841114a200c430582e303ce0c1c0108693002d007e1b784c302bd004e00f8b570046004c1f6401f800a2d64009838713a629cc1b9869480272d640028027005e01e45a9822b166203142698b59023e009c572801308ba00144e9835900aa0a642a1853d0e360d0446a802d133e15cc30886e309a213bc34a82190222007c0e284150796125c2c382ed16c6) (ReplayFast.packedGroup 6 0xae01e801516a200aa01ec01500aa0054170803c80ab0b845ac403d99e2037400e8b531b7e02ec0d181a11d92380400a803d16ae015424c859b0c5a008c25982d280ab3d2c01e8b5705423ce4764801507aa3a6c7008e8919e203746df808502ea12a416a8b51022a018c5aa803d16ae059c00a88310b1e2a4c00e8b530346068402a80cd16a205041fc8425070e0b8c113848b08320414349805f0d8e019c471806080cf2d5c212823d16aa03340b7809080c73db40338ef90352018c0094067952620c44c886bb16620a142d4819302d617a4405806d0c89018e00a88310b1e018c01c8ed7086101865ab86bb16620a142d4816b0a9e170c000880b093e0ef42b980cb02da032202fcb57070e06840d183f90aca017c00c8573039e098c0fd84bc807b2d440308b51002a00f2030c2c101cd004e5498831031a004a02fc11b0aca042a02ac01516a220c41a3899d0a722a4c1ec88a5031a002434088af07e60c8c2b28579088a18543db828c807b20c41a382c1133a0fb427d8ae313762ca45288a43036a133c084864f0d0600f445783f301e2029a01ec56f0a7100565a884f1002900a6290879f14e61a54033401b9016118c21a401585a6005400e81a516a5005600e8b55046e2d4c0d08b51099a0b041a380170c62005400e8b5500522d5c11b8b5316a218c400b81a103460b040a0871d084a2d64584805f0126267c00d805516aa00a45ab8b51099a0abc160801d16a606840d180170c620504212871d16b22c2402f807905c611543508391018e0494060401b899a08dc1578b5500e600a45ab8b51058200745a981a10346005c3188141084a1c745ac8b0900be024c4cf800900f20b8c3498ec919e203746df80851d1238040ba80bb01a60f5c2cd819f05aa021c1a38ef900361c745ac8a8b16122d4400b8425028201e400e81a3099a0abc22a86a103920e4406882e3018e049440984528037361c030801b1d1e15241bd8115007a009428e81a70ba214b431187b712f6060c183855515b602941dd401581e61e7c03786950e4609bc0848095002a020c0008703130e25ec343853d04a21cac2aa8b29077501565ac8a8b16120b2434a826f02121cb440781fd0ab2180c1ff402596b22c247a48ed70072043402a80250e59017e26682af01a21a1c0e784050002098c13b8479083100a60148b5116620fb2014cb5102fe00a45ac8b5100c900a65a884cd055e2d5403982c100be157438e814114d62b8c00e89bb068e18c41f680b901c62ca45218a5116a62eb40d08127040e1a4c0148bf1014225ec21b85cb060e01a40358acd0fe22bec390846f01fe2d943db876b0a9a03da050cb5107da29444dd8ae301c62d44260870101c900a65a882c101720d1c050802917b625ec21b80f7060e14b431181a7159a1edc57d8251014b05c41e7405f96a205fc02f8b5916a2019202fcb51099a0abc5aa82c1014a1bac22a805f14d600743188b53023e068409382e3018e0004090807a818f068c0d08bad01de15ca052cb510bfe2b8c4dd8a51069102764dd80a4803b2d4400e80788123093c1b6834b09ca133406682d8803b00745a8407b86020ab200ec01d00f6168c00e407b96620a12036c85705210076026801c80bb2a4c41882c10b7a202c2e7401d847e0074015801d10622d4c07c818d02e500ae41882c10b7a202c03d401d805614843cf801d068e01bc079869514e6025400a8703058218c4391826f010625ec12880c7159215b41918b290aca15e414684af0ee61112015c05d05a60b04318809d00ba0b4c38e8b59003a2d4c04880f902822a2c03686310126080c4cf88310a7200ac3708a51115e07ca04ec71d16b22c240a08a8b01a2033c2028195021204d4334822081230abc04e863909f1021e5ac8a8b1612198c043845280db18c41608b550ad625fc57288d5069218cc2218acd0c4a2ca402c891d1246153c3748091064601b429685a50406185201acb591e960a8425b803481b31a9419240b78a5203f2052cb310c35017602e801d16ae2cc447186090b5a16a41d8405d96ae007402e84d307d901765ab805d16b2019616086310302239c089826e80bb2d5c5a980a500ba2d5c2ae82c1137602e406c405d96ae15745a982c1066201745718103028229ac4dd863100ca03840934065803a2d5c571805d0aba040c0a089bb16a6029407182c101720abc2fd821108960cc428580930702080c117836b016e0bec22d80650b96125c4758bf100d2135c3f8864707ea1c82093c0d1039e1a1c00082ad02431c640844113826a0c92081cb570582039e4dd84fb01cd0386089863f0cb2177202fc14d026617fa02ec01d00ba134c4e98b5715c60d2202ec05d13a6017a05ccb5715c629ac31885df0a9d017e5ab8ae30caa117c05c805f14d6061a02ec9d316ae2d4c05280e102062d5c16082d313a618c402e839b16b20604473826f026a138a02ec9d316ae0b4c5a980a5082601740498381040602dc0328bf10b9613ec0344103906205ca071ca4f069102de5ab80a5016e15e411240e196ae2b8c096879f096a157c2ce868e81b320c40b9406585820194096805d16ae29ac571850b08b606241808305034e19e407b8381007902de5ab8a6b0241029607c83610d2e17fa050cb5714d613b42f58369021a1c8c32780e880cb2d5c535884f0dad)) (q (ReplayFast.packedGroup 6 0x100c08b822880573ce47a584071aea06bc27383850d1a10c40d981bf0cce00ac0918edb009e012c1d5405b800a2a4c29c86950b2e0024475860d02550156062817f15c6195c1718693012d014e2c78039133a2d4c01e8a930b7a19ec402819d021a014c79c8ec9000a35d40ad86c11b0e00846eb8ed71e963a6c0058dbf0a4e1b6c0c283a10e1a015477c84eb07663a2424c83d5086206fc333802b02463b6c26a85910e2e01e47004055800a2a4c29c86950b2e0024471860d0255014e062817f15c6195c1718693012d0136418871106ca2d5a01ec03d05a5012e03c8e00807b00f420b8b59018a0114361804116ae1c445a9403d882e011420b815102a6031429188e300790116418858f152603145aa86e915ca2354021c35f076e267c363403d800a21145498695001219f429c85970c1a04aa01bcb5511aa2b941db81ed0d0215bc29885370dd21cfc0848333066d00d64758544805b155c1114013802610dc37440258116023c197402394e6147c009c01316a900562958272802725a4384400f953201cc1ba400181061334016801303ca00040378045008600b45a880830582005414d805f00262c244e2800f02aa016c1c88393080a1a1c087879f0a42024c026899f1592293c5288a3716462ca40bb86cb0d9a192c0848acd0c1a203c02582f50e52025412d80fb04a9003e0378001002a3b5c67880dd1b7e02ec041807d1a0a183c011862d010a375c2938053032e06140168b5100f238040c584a5006e3b24179800f1aea361c097803d087200d40098695151601cc164879f00ba27141608ef90daa1c8c048802480870054041829b00be0154021400f800201bc5a88013138a00540228b53001e18c4043807080bb2d440328012808b2d44009806516ad00b65a9800116a20054041802d02ae1e7c2908a7304a500b60418141005a0e3c00a84230002011414d869d08a208dc2f280150c3e0dac0314045802620c430c402d805a01045ab402d96a600540008083008a0c0c151823106a21a1401685e505fe034406783090e3e16945a8806316ae2b8c4cf8013136612d4036805c80c70c0c00a8083054610ac0a0843f015901165ab8001002a020c009830316a20a8c02283510e3e267c1608062806f020c266803700d22d4201bc001002a020c151805f16a215ac009879f16122354160865b006e148412d88f705ea0bac0848815021e101403380b4806f2d4432d803680cf0acc317403780262b945ab89b508ae15ac19a8067064601ea000cb51000201ac5aa400196aa23540098813002a020c15184c70002052c5a88b550ad62a2405b838f09fa10f41368b53034a029c5aa80830296131c01b80a105b9029e0a2879f014e02e40f08ae516a219443cf808301660cbc5258a350b1102e65aa8ae5088102de5a88b550ad62d5c3cf820a80032d5400088d516a22b940098b090aa900065aa88d516aa2d440098083098e2a2c34a807315ca1e7c5a98b550ad602e405b85a1000102de5aa80a7016d02e635981e2816f0784312405b8106005402d84cd0e6100de04184cd026e005415180d1019e1bf4202803704c215cc08c8106816b020c00a826b080a10f2053c51b014d002e0ae800a815b13140d283270292030a053c6230be1029606b87128143004c1b18b54812b156413f4091802600542b286210b8e01ec43388e70c99018e06c80628107004c5458831057d01ee3cf82c106ae14540844071961207fc05a406f85c2004a036c62100e101ae00989c50cd9013e74d804e80cf11a45ab400180262c24287898312f215ac3cf80670b4616942ce869500260f4c1bc8a670c960d5c2e0800105e210dc49d830f0c86128c0ee40678b4616942cf859d0d2a06940098a8b00c2142c033822b02f207740f0806b00de01b2035c01300c21a54285822b03ba2a2c0bc81e100d60cec35e82f104b62c4457f897913060a9a036c60700d901ce1bb8bdf02f101be46c81db086e19a412d86bd0ded01b630081f880d70184285822b0de5019e4ce806680d32b9400989c516621ac2031c0630211019e29c8a8b00c2142c11581d680c70c4c30b406183121efc285405d94da1a540b1401f88b208bc00f400d801a02fa01ece9106f500d616a8484805700d45ab401d8342159a004c9a10011004e0098b59002a00745ab84fd05a5004e34a8a930a72165c0158b51007a267400982d315b62a4c5948b23149e097433d401396a201742dd801280bb0b04189805c803b29b45a88657002a00ac075803d185e1e7c160899d16b2140c03084fd0d2a2a4c29c801d0562210c2a78293021901865368b5115c6195c01e8c2f0f3e12d420785510d2a00763cf801c805700ac2788b50805700ac00a803d16b22d5c598829909a62d5402f852900860b4a015c37f0055010e31784b8805700ac2ae8b5080572d6401e8b55002a30bc598802a801f0a6402f8351016e003c09f80d1008611ec16c82cf058d00ae34a802b0a69017e067817c80bb16f440582c102bd015612f807a809b23ac026403d807a2d42026c8e3039500ae0a0842b054613342fc839d0736024c01581d4807b01340b04023817a008a015c2e502850076380851b0c6900565a88079003a00540d28b52802b00ac26984cd002a2d4400b805c805700ac46a8b5115ca15ac1a38555160a2bec0f888310159) (ReplayFast.packedGroup 6 0x5a880010006134c26680050d561a941378c070582005c39185e900360cb2002c00309a6133400b8a9307f5000e03c8003000a00245a94005801a002c0038b5500222d4a001cb53018a002c14e800d000e08540078005034a1504372820909de0624117801116aa2b9400980030a5a007400c853d002a2c240238374803b002c0628b5714d626ec3fd809d0c4e026c29e400995ca03140068007042a003c0058005034a150437280110d2a08242778189045e0024121801d15ca2cc44b4837d0b6e16cc2a780590ad618ca00ec53d003a2a2c33181470d160ff401d86ef0a662c8c07685470a9d00761a7813116b2005435b835d09021cd41f3819b05ed00561a78131034a03145ac849d07120d742a583e7002a0f94040827501f9006606281a50d2a0a74598899507be0ff42db85b316b205ac24e86b707120fec54e801501020aac10080fc8023031434a86e5053a0734598883b013a0ff40088b56801b20c4062801916a6002c14e800d16aa047416086310fde153a00cc83116a600345aa800b018a0a7400e8b33081a083400c401d818a001c3728a93057d00665aa8ae5003207842b586248033273c35484b10a0a053a006c00b000e08540628355003a00345ab80c500160a740038b3103ca2d6438e801100ae183400c401d8a7a0c04182867900f20b8a00cc6a9166200243df80ab0b7205ec2e9873a80232d6400e8355018a15040e783430e1500360058007018a05fc00686b50a8204ec31b400d800e03140bf86e50139002e002800d0d522a4c3768005001a00440628007042a002c4188b5500322d4c3548a93034a0f0c10781890a7213dc4ce85bd067a1734046808b1016023c3bd85b101462b9439b401980220314418800d0016001c0a0813f1526136c4e78036802320c4002800d0016001c10a899d002200641e18b5280331aa454985a100410046005800d000e05045a986a9152600444dd834c80232d5c388865d16b100360068b52801f11f4052400d818a002c00381a51062001431580610d2a1b9454986d30b0614e44ce84df0af2027c353400b803e002c39286a90f7e0042005c005018a001c5a9801f0d52003400781a103460fe40fb8b3300162a4c011883107f21aa45498b33047603142d0848b005e009c5ac8387004216bc0828355042a0314018852305b200fc2ea801901be0224114831701b5008e5aa804515ca235434883dd146a008c59983d111aa2b9417e88310d522a4c3bc87af0f0602c42b184090c9214dc09c825d10be0fda011c0a90a6e10242a38563124602c43bd818e80431efc046401f800e2d4c06286e510622a4c15f40119666169c280400f818a001434a8b531526001c10a8539133a018405486df106209142b7880b00222ccc007841d02821c9415d89d10962218c17484f302c900460028a930a72031434a800700c202a44ce86df01f20122007c99d000a2a4c41885a1011900364dd8a93059a1b941a6400b96ae26ec5a98007018a05fc37286b50d5a14d2003c029000e002c0628005053a2c241648695001d001e41882d316a6002c0628a93000e00345a98007034a002c0158b5515ca008a006c1cd16aa23545728a73076e00d2003ca930016031414e800d175a068c0d08007018a002c14e860d0022002c5ac8b31000a01045ab85290ae6043c0f78a7315261a5429c859700120b9c095856d100a10d2008cb5515ca008a003c025018a0abc38d8b59003e1a5431b85b5002201440a982e505be0084337852514e616ac3668b570e0a0e1c134857107d603541888213000d00965aa8ae500710036062800b053a2a4c01e80051526002c1578b59003e1a540628355091600ac38d83210a7a16d4006830105be0b44317853904061bcc1328705024a00941c38269052e15c42fb80330059009653980c5040a080c29c8b570cae26ec57180e9004a15b201ecb5515ca00e653983b7006b15b40f688050e4d00ae5498b59018a01045988b570a521714015807f0c5e15f41b0402b939e2a4c539840b0a7213740b585db022215fc309862f0405002e17080c5007a002c5a98a93006a012c13e802b106a1a7a015c83100162d645a981a5018a00d40218b5515ca00f41028a930d2a235401c8b59007a002c5a9803500960d6400280c500862d540d288d5045a09f424e84db15820134015899f13220d12026ca930d2a0f0428885310a2601dc3c1835b01ea13a2025c00b006a00f44188005018a2d645a9804316aa1a54162899d0a722b9454984df11aa1a8a021ca930d2a013201cc48f00860a3a01acb53001600f40628b59034a081401a803880572d540f0802b0a1900e65aa88d5018a001434a82c50782143c5608abf02c100d61cc869506061c4404c8b57065226ec5368657096a103c03a8550805f238c01a402b91aa2b942b486248017002c16940218d261e3c103400b80162b9446a81010b1e002c46a850f15f600144ce8a930a721a542cb8009106219ec09e825c801720c4169858f0072014c01e85bd100a06740868b53000a2a4c02a811b0b7a20544ce867b16aa0c041828ec91aea056c3608d870042375c76b800b1b7e149c36d818507421c3402d8ef9005634140178b33079a1712017cb59047a2d5c1c382a906aa031417183150eba0fe400c802f0622155c057848d092e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000080a0000044a000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000080a0000044a000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000080a0000044a000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 173, 175, 178, 182, 205, 207, 215, 235, 243] 0x808000080a0000044a000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
