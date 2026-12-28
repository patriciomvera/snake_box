import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x161ebc576)) (leaf 0x1822844e821)) (.fork (leaf 0xe615429813) (leaf 0x6704e))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x18ff1862e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x1b21642a849) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12689c))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1736df2a0)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xb215c23817) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x122814))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac6686d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 50 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(inc h 55 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x168eca592)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xba15422815) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b859)) (.fork (leaf 0x108a0f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1161f5)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1548f8)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21642b855) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xee1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a625449883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1656c3298)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x1aa1742a853) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023045f8a1)) (.fork (leaf 0xe619431823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x63e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1b61742d81b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ea1d432835) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de33c6388f)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1528f4)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61cc31833) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11718f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(finish h)⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14f86e)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10e18d) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e639c718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c66851)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15687c)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf21642b849) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce19c31847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842e859) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1111d3)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x1c22844f89d) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14c8e8)) (leaf 0x15629451883)) (.fork (leaf 0xe615c29843) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x19224444809) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2b9)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1181df)) (.fork (leaf 0xfa1d432835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x176ee65ca)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1ae15c29817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce33c63847)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394668ad)) (.fork (leaf 0x11018f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722d44c839)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4b88f) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(prev h 56 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14e8ec)) (leaf 0x15229c52889)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19431845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21742d855) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1558fa)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746688d)) (.fork (leaf 0xde19c31847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f42e83d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e470881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14d86a)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x1aa1742c855) (leaf 0x12222408809))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a899)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x111197) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1538f6)) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39833) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da374688cd)) (.fork (leaf 0xee1bc34867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x102a03) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be27c4b88f) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1706d929e)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xbe1642b847) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xea1cc31833) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e43b875) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b435863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15787e)) (leaf 0x1762cc49833)) (.fork (leaf 0x1b21642b819) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee19c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4e01c)) (.fork (leaf 0x1422744c821) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 54 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1626bd578)) (leaf 0x340380600a113c26048020)) (.fork (leaf 0xe616c2b853) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c69897)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2b5)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642a819) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1141df)) (.fork (leaf 0xf21d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1518f2)) (leaf 0x1622b45582d)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466851)) (.fork (leaf 0xf61bc3584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x112a23)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 50 7 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1696cb594)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0x1aa1742a815) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c43786d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219431845) (leaf 0x120810))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21c434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722644a889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x181efc2a8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da374668c5)) (.fork (leaf 0x1ce1a433847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43a85d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4781f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 52 7 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x165ec4298)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xba1642a845) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31843) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf617c2d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc39857) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17aeee2a4)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc29833) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14224447889) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c718a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f81f) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16f6d729e)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1151c5)) (.fork (leaf 0xea1b434865) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e2444788b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ce38c51863)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc3686b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1887092ac)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642b819) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa25449815) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1021842e821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c871) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1b42682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 54 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x164ec2298)) (leaf 0x1c629c51883)) (.fork (leaf 0xe616c29843) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1161bf)) (.fork (leaf 0xd619431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2bd)) (leaf 0x16e2cc53837)) (.fork (leaf 0xf61742d81b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1942a835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21a433865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1776e75cc)) (leaf 0x1da2b45582d)) (.fork (leaf 0xee15c23817) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc39833) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11318f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2ec598ab)) (.fork (leaf 0x10c15d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2844f88f) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 56 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16c6d129c)) (leaf 0x1d22a453889)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c436851) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1857032aa)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21642b819) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12589a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 53 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1686c9590)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x1aa1642a845) (leaf 0x15222414809))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23646b859)) (.fork (leaf 0x10116f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e6f52a6)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1a433827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x114a27)) (.fork (leaf 0x1a228448889) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x10817b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1508f0)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1ae17c2c857) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439853) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219422825) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742a84d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61b43582b) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x18bf102ae)) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce19c23827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea35462855)) (.fork (leaf 0xe21bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1626bd296)) (leaf 0x1c22844e821)) (.fork (leaf 0xb615c29843) (leaf 0x73066))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2b3)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xf21642a819) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e2644b893) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x173ee02a0)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc39833) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x122894))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23b4728cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba1542681d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e434839) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 50 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1696cb29a)) (leaf 0x1ce2dc53827)) (.fork (leaf 0x1aa1742a845) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x10a16f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ca324628c3)) (.fork (leaf 0xda1a432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2344580d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1816fb2a8)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a23344684d)) (.fork (leaf 0xd219c23827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a625c49883) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021f43d83d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 52 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1656c3584)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1aa15429845) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023045e8b9)) (.fork (leaf 0xe61ac33863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239454869)) (.fork (leaf 0x15623445883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19e31c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a6ed2a4)) (leaf 0x1da2f45682d)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61ec39863) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x12223c46889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2b84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c718c7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f81f) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 57 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14f8ee)) (leaf 0x1762b4558a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ca19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c2344678c9)) (.fork (leaf 0x102169) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1568fc)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642b849) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce19c31827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a25449815) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842e851) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1646c1298)) (leaf 0x15629c51883)) (.fork (leaf 0xe615c29813) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd619431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bb)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d42a835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1776e72a2)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1ae17c2b847) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc29833) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11218f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x10815d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1a233448851)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f897) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 51 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 56 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16bed029c)) (leaf 0x1722a453889)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c436869) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d84d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21e434865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x184f022aa)) (leaf 0x1762dc59893)) (.fork (leaf 0xc21642b849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 53 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1686c929a)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xb215422815) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19a2444688b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x114197) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17def42a6)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c23746689d)) (.fork (leaf 0xe618c29833) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1a433847) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224446889) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c71867)) (.fork (leaf 0x104a07) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635469853)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc778df)) (.fork (leaf 0x13e25c4781f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x150870)) (leaf 0x1762b45582b)) (.fork (leaf 0xee17c2c857) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61d439863) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021e43b869) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c48851)) (.fork (leaf 0xf61b43584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1578fe)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d439835) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5702e)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14c868)) (leaf 0x10e1a1)) (.fork (leaf 0xb615c29813) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1de1bc35867) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1c619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b7)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xf617c2e85b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x116a2b)) (.fork (leaf 0xfa1d432855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x176ee62a2)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1ae1642b817) (leaf 0xda19416825))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc31833) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1b432825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10d18f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e234466891)) (.fork (leaf 0xf61bc3582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 51 0 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 56 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14e86c)) (leaf 0x1161a7)) (.fork (leaf 0x1aa15422815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235464859)) (.fork (leaf 0x1021c437869) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1b432863) (leaf 0x120890))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15587a)) (leaf 0x1e62d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1a433827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021f43685d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023f470881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 53 0 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x165ec4586)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0xea1742c855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31823) (leaf 0x11f88e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x153876)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a23346288d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e27c4b88f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16fed829e)) (leaf 0x1762b45588b)) (.fork (leaf 0xb215c29817) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1a432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x188f0a2ac)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21e42c857) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439865) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2744c895) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842c851) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 54 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x164ec2582)) (leaf 0x1c62ac51883)) (.fork (leaf 0xe616c29813) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x118a2f)) (.fork (leaf 0xe619431843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2bf)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ea1d432855) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x152874)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc31853) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x123816))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11518f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2d857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2844f88f) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(start h 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x16ced229c)) (leaf 0x1d22e454889)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021c434851) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744a88d) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x185703604)) (leaf 0x1762dc59833)) (.fork (leaf 0x1b21842c857) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xce18c23827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f851) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 53 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x168eca29a)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0x1aa1642a815) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x10616f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19a2744688b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x10f1f5)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x154878)) (leaf 0x1762d459893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x124818))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778ed)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43582d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x172ede2a0)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xee1642b847) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439833) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac668ad)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18c7112ae)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf21642a849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c688cf)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x115195) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5d03a)) (.fork (leaf 0x14227448821) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 55 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x228a1c3cbad120e2f821c2cc0315d2330c57643838cfa199a1c0c681046e19a21bfcbab181d0df62178c6708610dee5fd860b06750dde803859520110dd6827868f20a10dc682f81d920c10db65288a79146d0dae528835a86cf2cfc41c8b2686cb208460143619762303a1aecaa91659085610a8bfa86b729d451b4359935626b4607435784c6300a1aac55118ce154a1a9c99d18010d462c28c6d0b0d0d3e4f18a6d14790d365fe886d176a22621a5c9eb03510d261b2835f034d0d1e2a68555016e16440d5434597f60664302825a86030dbc1804343833215fa1a0c46708c606aa19ecb5b0677083c5fd432b970e2d2c5ea431f80122d645d68be0862322fc184430d933e32d44d1430b95622acc0d44309935e26a40d643078e4e26bc4b943058a0219ba181ca6514de303a180c369034d0bfe0a28147035502c65fe86a901620a7a17dc66305f3102c20481a685ef268460042f58986024c08542f388020ffc0d34269939a09a2176c3cd07a606aa16dd0812121097e12f8edc85af097c76d42cf84be3b62165c25f1dad07c60f88df4858b07c46f942b383e237c2156c1f11bdd0aae0f88dec833b06746f342a9833a3792151c19d1bc50a760ce8de0853706746ef41f983f2372214bc1f91b8d0a560fc8dc4852307e46e1428d83f23702145c00b1b71095e12b8d688513095c6b3428784ae3592142c2571ac507fe0ff8d48848f091c69c4283848e34da125c24b1a5507de1258d2883e7346c0f981f71a190a060f98d0884ff2fdc3a2427d97ee1d0a13dcbf70e8109e65f9872e84ef278c134ca6d1465099e600860306720efa040c081034d09967778ef104c7252419d8c0084bf3b440008ed284bb229445388a9115606b44e189c7181d096e1058bfa805b04dc016813c84b32d4c5fd80651801093e049808a84872adc55c81a88407350404f8d4283f336f40d98dbe833b376c6ee819b97f6066c0ce8bfd1046300a0facdcb189237320f8cde9036e37aa0efcda91b4e31046c0400b9ada002c12a82571b46077c6ac8d691af2002c12b81ff1b46077c6d28d8d1b1e36046ba8d6704b2355a0efcd951a9e30ec6a8400b84b6097412b8d6b04aa35741278d4d048e34fc12181f103ea07e410181df0016423c8468cce8017002c66e41df83be33aa101c20319e907e60fc8d0283eb07d468941f183e2348a121c2431a6109766b68d7c84b7095c12a81ff1b22364c6c08d6d1af235a46ad82599a9235046198d4283e707cc67b81af19f107ce0f98cfa84af357c0da8d6084ab07fc1278d4a83ff095412b81ff03ee07cc68e8d1f1a2e342c6868d0719f6059467c4257849634b212ac2471a75093e127824b048634ba127c2471a79092e69280031a4d091e69981b11a69090e0f881ff1a4107c60fa81f11a2107d60fc81f51a0107e610181f919e5080e1018243211a422c66642438016336a101c1df19d107fe0f881f71a1d07c60fa81f119fd07d60fc81f519e107e60fc81ff2116422466541ff801633620fcc1df19cd07de0f881f319f907c60fa81f119dd07d60fa81f72112421c66441f78016335a0fac1df19c907ce0f88ced03e607d48429083198907d60058cd283e7077c67041f183e207cc8439085198d07ce0058cd483e3338c0efcbf519bd002e5f88cd080130024648800a83b70024647800a83b30024646800a83ab0024645800a8397002463f800a800f0024630800a800b001460f8006836f001460e8006836b001460d80068007001460c80068003000460b80028367000460a8002836300046098002835f00046088002835b2fdc5f98c0a83572fd45f88c0883532fcc5fb8c06834f2fc45fa8c04834b2f6c00541a396be002a0d0ca8b0015067e48d8002832f245c00141779016000a0b8c7a1000d05be3b1800282db1d6c003416b8eae001a0b4c753000d059e38a800282cb1c440014163800e1c3c002415f800e1c34002415d800e1c24002415b800e1c1c0024159800e1c14002415580061c0c000415180061bfc000414f80061bf4000413580061bec000413180061be4000412180121bd4005411d8dde002208dc6e10011046636f8008822f1b0c00441078d820022081c62d0011040627b800881ef0d6c00240f386b20012070c3570009037e1aa800481bb0d4c00240db86a2001206cc34f0009035e1a6800481ab0d2c00240d386920012068c30b000103261838000818f0c0c00040c586020002061c2ff0001030617c8008817f0bdc00440bd836e001205dc1b5000902e60d98004816f06c400240a5835e0012051c1ad000902260d58004810f06a40024085834e0012041c1a5000902060b8800080ff05bc000407b82da000203cc16b000101de0b2800080eb03240024073818e0012038c0c5000901be061800480db0304002406b817e0012034c0bd0009016e05d800480ab02e40024051816e0012027c089000101360438000809701ec002404980f20012023c075000901060398004807301c4002402f80da0012016c06b000900ae0348004805300bc0004027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3c2c789429d853a0a8c1328ef685471294782429d9e163c42148c291053a099477a429d894a3c0a148cf0b1e1d097e12f829109de3b02148c4a71d9d0a1616b828509de3afa142c4a71d990a0e167828309de3af2141c4a71d950a06165828109de3aea140c4a71d91083e10782b30496374c151420f893e37fa101c203055a0a741488dd08407127c6fe41f7850a083c101828303ee0a0425442fb8d460bea0b9c1b3038e064c0b945cd8002250c48e408b8362024404544db98061a8c26d4495800212522e5c1b30a0a05f40b945c383620334056808a8b7723445ff43d983660f62213c593084d0c3e00083190a060c3a1c3c1b10ec9002600483868b6f1164636845a8b67117461c8456837306dc2c9818f0432060c0dc45b183ce31140f440cb836a032a2bfc57f180516ae4508bfc8b4b22745fe45a3913e2ff22cec89b17f9166e000891c8b332ba4601459795d6300a0ecc1d9179d16465738c028b132bbc6014587933a30022c2c1db0dd5160e46b8bfe8b03234c5ff431f94e60c7a2bdc001061d0c361868c008af326946004577934630022bac99f180115ce0d9817289fb072c27e4571836e20c22b7c1b1011515ae0d78030842308445fd45698b02300a2b3c589180515962c38c028ac716146014561836e06e2106c20d17f501f6001807c8abf06cc40842a5854a2ff2150c2a117f90bf600382fc854f0a9c5fe43c1878230022aec1db17a90f261e48c00877f0efc600455b80122f822acc8d917fd15260d887648a7f236c5ff453b91aa2ffa29ac8d117fd0a5600486f2850f165c2cd8c0c84970a541258db11b52369c0a6424b8a6a0a1c6b6824b1b0e35bc142820f04060a0c0fb84a9050234146128d068a6b0a1c6c08d851ada092a299ca4b146914b61b98379034d149e60186b118060664256452597f6071c0c9825a8a472fec0c6821904291486174805f026d143628681a6878730041df83c3065a01240d544a9895234621bac37520a9141e1ba9052850f0a1c6cf420384063512107c20f1aa513ee5fe80b305d20a7a1b0cb31166e0d8213ac271189609d227cd03116aa40ca27bcf4107aa3d0a27ace7b115a39f2279cf8f14363e42278c2f109d21f9c09c44ef9d6e0bc475a44ed9d123a2c73d8e7d1cde317c73344e19e8226c47a144df91322ff2085c10b187e042226ec60d18022d6c3038c0289b70ce42c444d98332161a268cb3b1649133e5338a32899b131c1a58a3489270c2424981ac8427084c5fd44cb832a2fea264cb871702303a260c3230d1a153225ec1131846043a25dc60b037e176a25cc72112dd12de41a883d035112d65e8873085e30bc45fd43c5878a3002259c83f108206a2258c5090bc61532257c583180512b63098488895706bc38b428b967225da12acbfd103e229c44e41ff93b227540d441f9827630e40a041f588ca118460641f19e820f947a1419d946e32e4519400b83ea12ac0f8819d048e37640fc800b1ada07fc6ba828b03be3622005c28b03be09546c68da1001636ea255c49f1c0507d670a8e13095607d470244ab848e375415482c5052f127c7004247852e12ac1438da1048e09546c744ab9b6e0a1c6ce8d951b6a36a46218da6850f091c6c58d6d049707cc6b8424783e607fc6bb41f3850e12ac2568247049612a40f944ad8406351a255c20f1aa912a668a80671a2d129e76180071d89129677e80051dfd128e7e184e91f8112868138b4120510a2683881db20e5095e83c800920f509560ff8d7b04ae083c12a8d5883ff0a24250820303fd12861078d56893f37dc5ff88431bf10996778826518060cfc777429f853e2ff224ecbfb0c0a12641a0849b831e0864109449997f6087402c833a841f353c05a8d5084172fec1058085041d125e0da81aa892b0ccc1b9830e892724ac4bb4491a00e1694804448f857623041ac42bb9186231c18442b785760adc606448d815606aa245c45301ae1162244c3390afd121e5518aa50351121641d8bfe8903060410c81ea88eb0bfc0d5803d0229019e0338bfa88db1794285854c88d316442c981aa88a3148428f81a6889f177c2f38c0c889727044e581ac889319f4284866e85630ac40d54443813a042a220d00715fa402221ec43d0a0e2c8a21ecb23155e300a21dcb39164910de1378c2f04e5109e0c18354884b164c0c185508847164c0c185528843300c1988591083f1624627858287070fcc1c1441d94ce29cc607441793da28ca1a5c9ed0695104e4f58a348823415c35a9058832f065c51a440f93da28d21f7c60307dd10365ff890310da235a203c8ed11a510166268210870b300c49e838515fe2c146074403955a2aac0d443fd878630021fdce311c8d0fe673d82b51cf90fbe19c83ca87d3300c41083e8872b14041ca4197832e25ba1b0cba706c10fb65288a3687d72fec10a8c4f06750fa66018bb506160f9e5758cb515dd0f6640b881087af40ec0ea903c879b29441ad43c79f1e11a47c843bda00e40245858b0d03590eee1f9866687730fcc33443b79eca3dda1dacfcd03963f3a1d0d05b07410ece4518bfc8763142433243af91ae2ffa1d6cc010c160f0a1b8c37120c90e861b89062873f2bdc57a8c0e872f2eb45d18c0e872b19f433643918cda316c331438f95da300a1c6cbfb0ae615ac108438b976a207c5734389914e)) (q (ReplayFast.packedGroup 6 0x3c607d80f108551ebe03087aa8f5b2a845bd47ab806a15aa3d4c6050bb51de659c8778870f1e341c347a786361e9619a857a86a311a41a8474f86121d3c0d647a3817606aa249c30909251e8618481ad125a25da3aec75d12ed0f6e1ed81aa8f3f1a94337479d8bba30323cdc19b0ac91e66800864b0e921e5e808901306ee3fd47fd476d813a1db23cacffb201908b6715822d1c591e3e601818f0b260d423c4ce7b116e39f2343c6870b090a262c7841e84073dbc7c18f9883e71e3426f41df83e6077c10141f7851201140fb47879e3e3cd23c2c09908ce0df23c1ce2b044238b223ccf8f08f23e423c0c1ab0d8a1dfe01d87128e9b1d34600477d980612bc63585648ef73fa47fd477996821d9a13ac097058609d23bbce511cb11dd619c86a308b90e9e6018f4103e20e9c23485668ee700d4389476d830e09b2393c9af0e4d1dae09f848b05fd1da673d88bb1cf91d9e0c385528ecb2cfc59247638c2a2fea2bacc010aea32cc17b47378e6e15d23b0cedf064a3b823afc31b034d1d167da84c71f6d163e2c787448ea722943a947578eae300a249c1ad092624ac3aecc9712e91c765fe88a70e391d6e497828a8eb30bfc0a14757866e107a3aac61105291d4e4558c0e8ea33e1c7cd408d811a15ba0d8c1b1034d1d3e49689728e9b251c5a985788e9740c430a90328e93173c25183710ba20a5c1d082c48e8b163460647439282249c551859a8e8322a40d645fd8bfa300a398ce591cdd1c9e39387308e7f2cfc4b84731967e1cbe4b88caf12e517f62c685fd0ac91c6e38d84aa82db24bc4b7816d12ed1cae2f284ba8bef17dc2ed472397fa1ac40cc84fa8df70c3437d46f38de62ff238fcb4f16622cb238ec81f0b551c665ab855a8e2f2d3c38acb3316591c4e0f38c4703d91c46190846308651c3e35483808e1b14d465185828e170b742c147098386069a1f3c3e718051c1e41b883303511c1639084aa8e07141428181a6888700d4221451d8a3a2abc601470195422a641c886a318051bfe0bd86fd832a15ca37dcc0303321ac429385770aea0cfc30a857e87b320cc1ec438997fa207c1c446f99486293c1cf46f7924e166a37ac8e510722372379c78711520ece1d98ca10b451bc649285cc8dd72a743754229844608a41a046ef95f22bec0d6440597f6101419d46ed90722cec59746eb92521732286c50b0a19110e16c84428dd3300c5da8bfc8dcf1b5c362809906f91b9619b857a8dc7060c0f546e192062ff236fc241047e069a36ec31b0af51b6e17885348db3240446f85828daf086410e83408dab070429a42e385c6160a369c1930ae51b4628d8519034d1b362f981870d97078c62881e48d8f07b4362c219043a06aa361c09d08551b0641c8b3f1649107e20f8c028d7f00fc10e81e889a320e426846bd85b205ec0f246bb806e07242b546b9878e3e6a195c853109a15620edca4f03b623ec19546b7822630c408646ad8132043a353cfe71ff91a6e7f38ff8855b3f747dc82ac8d2f3e547d2468f9ed63e12345cf6b1efd1a267a38f5c8d0b3c6c79842919e363cda140c28105211a0e7408e948cf73a0474d4663894a39aa32ece551cd5196e72a8e70893f127c723428d851a388a327ce091c4517d61468e1c89df382470e44a9894e13bc74144a7894a12a473644a5894a129c72b44a5893e129472444a1800230044a189a512aa247224fc2ab093e38ca155c28d0556387a127c1b100260bcc127428d85360a347054031801e00340d78061069200c21f4c4e9150504d60a8813507d10f5e487875085b72f4c3a441f383e617d2101c1f31b32080c2508dae853707cc14d82db1b350dd61eb83748bd70f5c2f545cf8b9e17aa325d005202d192680190168c83401480a4639a006405231acfe31fe518c67f18ff08c5f3ec4165462d9f1a3e82315cf8b1f4118a67c68f9e8c4f3e2c7cf46259eca3de2311cf3d1ea5188679f8f528c3f3cfc7aa461d84ca3c9a12fcea104bd186e751825e8c1f39e4746460d9cee3a32303ce791d1d18067278e608017002c71f45fb801638f22facd99053507ce2fa81f31ae517d66b78d8684af41a412b42c5a0ce095a154d06920d90a5e833906c848f091c713424b848e3892005c247001638a2107c20f1c19091e2fa8297058a0aa412582471bad17d61078e108bdf083c7074257a0d6095a1b8d05d06e10dd682683748bd7412c1ba4507a092141a2e8d0470a0d0f5e81283d68b9f408c1eb42d7a0420b5a251d01f05ad0b3e80d82ce85973efc16542b39f7a0aca1dacfbb076a128c7e343b5876a3f4a132ceed04c90a8e77582a2853b3ba414e42919dca0a4212fceb304bd0a16758828485073abc14142819d560a02277ce690953394c253ce45094b38bc24fce1b05570a34703429b9b5a080a146c4a1093e0aac14d8dcf1b560a3224fc49f1bf512866cb82db9ade360a0fbcd0703ed0a2668281f684af0b6c12b828920ed095e12b907e85b70b6c250828920e9128612b907c87af0f5c81c84a1205d0f5e1eb904285af0b5c81b84a120590b5e1eb9040859f0b3c81a84a120550b3e1eb903e85970b2c2518fca85970ed47eb42b38566128c7e442b3876a3f52156c2ad09463f12156c3b51fa1099615682b304ca3bea159c4a51e110ab67858f1485470a8c15682651df10ab62528f068547) (q (ReplayFast.packedGroup 6 0x15cc44f85c71806066c0e189e316e228dc274845908ba098c06987c109ba02fa0f9c4070d7a2ffc16f8bff0b021c1c2428bfb03e61ba42b946bd838617942a985ad0b5e06ac01d86bc880f06cc5ff89d7112a101c43882df813a0b7a43dc8e9168a157205fc19b016a02cc05f84df10f606aa448c8910ca618dc32c88991716027443c48999132300c37e8bfa91332ffc0bc8bfd02e62fea448c6530cb205fc44c86590ca618dc0bf88910bca15342a980df080d226654d88991805228e32b8637000e227c20948a196f228d444fc09d02f52276631842e9137300c30285648b3f167c57e8c0291331bf45fd48958642133a448cb7716de2dd400386370ca6191432c865717fe2fec37e8c03156207cc3838581013a0b7a0f9cbfb038e15cc0cd817317fa2ffc0f98a330e1a0bc444880b50a92027c0bd8a34912313a422c8a6d18020194446c137187e04e237ec1c70df905ee5298a47085d05860bf8161038e2fea0b0c17b0ca619640b08aa91805221622c8c6908ad133e2198c310859101e0e185e502fa0d542b98089035600ec0f486c517f505ee00386370cae05ec5b5840702f62dac3f74407946a294c04e842e870b2ffc383840682f7001c32286590cae194c0bd8bff0ca619644368bfd02fe0e12104c14f026208245ff417b838605ec2b9819b099e278c5b885c71806165c13185b28b8f06545fd44cf8ae62dec3748bfa875b01941d644cb94a628d21c2c17317f50956059845884132394383858083b721845c68b7a82f321b45da8b7a82c3132c2b940bf83162fea042c1950afd01e602c81aa80ef000c0d6400780f2171c2f2809d0d921b3c31b86530cb205e403b800309ba06cc5ff8861017e066c5fd860b0bf2181410481930dd230046018bfd03ea001c042870d110a076c0b089051466133c1c284f1016a169412a8740810b021416a40bf82fa15ca03bc89100ee09b413780bf111a2fea448c17b0ae505e61a08bfb031605e42b9488f928a166a446c5f903e9222e5c58b7a910b2ffc472887080f3179404e86370ca6196403c42df91ca05fc16f4881954e1bda43ecbfb042230a4109487b85e2126243cc17b10ef0b64136487594a228d2081c17f0a9901e603c81c717f501e603c817f0ae501e65ff810300f2239443a410380ee09b416c407997fe218403c807708c60214475858305e22fec362818b03d2040c19d487580ee2ffc41c858110da2ff40b98bfa90e72cfc597408580f201dc40581eb010a0d0216fc2df04d9040e0158340820304040818c0c8ff32ffc17882e90ff21c32438cbff16f20d2c41b858090cf294c523842a8dd301dc0b981950dd1219616a81f490a70ba412d484f8b060bc410a484d91ca23ac0f34849816604e2423c3af05e20cea421c1830b26155a016c843005a122c0d54845980213847a54843828a02a409e45f78bba17da41ec0b308a520ee5288a36814b09b40528270906b05240a58c0c906303dc0d543b18cfa0ec2417c5e3098120b6038806b04d520ae2638a3a905303ec14d479f8cfe1e7a413c8370e721c12411c8230851209604e87fb0d1a208e63c842a8f9f1a04215479994ea28ca3a5ca5309d228f23a4cbfb031e08641084745864a166a27cc4f90f31083e3a58e1917f638143c1820f1c4238d2317c4f90e9117be3a2862e855b1f3c3a282ac859f13e416743b58e8a0ed2254c74b0bdd0a063b08280853b1d8414e41f78e9607dc2548e9a85471d84151461d8ec21872125c74b0495207e3a5820e851b07dc3a5828c848f1d2c12346638e9607dc33144a78e9607dc25345f583ee1d2c2fa481d83ee1d2c2548e94893f1d2c0fb849e85571d2c0fb82aa85371d2c0fb829a83bf1d2c0fb81de894b1d2c0fb84a51ce1180600586008b9f13e42e7437589f20dd22f5c4f90bd50b5e27c82d6894713e425146358f9e18d2318c7cf0c610ace3a282b285971d147d982ca902f1f3c7ef48158f9e3f82409ca610ab920460a3803b022517062e08b41164d203e19b8452901b06ac23483210a9d202e0f2804103d520261fc8e88900f232446281ac86af13a453a8a7118020ce4229433f867e0d5a402c1111842043a401c20d18aa0852400c04305b21b323ffcb210b011ff673d82cd1cf91fee04e868d08511fe64368bfc8fe736a43f98da684073d9c1e382028fef2ff4358819905411bbe3778a9b07cd1fd60fb874b1c32127a1e7c3cf07a230323f8ca6d147d1fbe5238a34821b043461781108fdb0664109476d8d1a1db23f5c4f71e6a3c5c78f47e98f9e1d147f28f2d18023c8479a8f511ec63dcc7c38f9b1f5a0acc7f08fed0fae3fa47ef83b51f523e647c18f6f1ec21f767a58f4d09ee3c5c34247d789f240043cb864b0bd6128c3e5c3710ba20e843e547d58b3a329c26f41f3920621ac0f947d389662c8a2d0cafd0b42300a3e8c60b0c3217ee59c8b2c80171d2c2fd800b0f06385a005c24b00151f3e7ec851d1fb51d2e6e581891b9913e627c8c030e962fea3e5d06f04ad1e363c685488f93180c2bf47c5806a17943e1c18703c91f065ba8b710b21015e02b80330ad512b62568c02872b1a8c1ca47bf96262c440d646158c2a181459347bd897e131460646e384321b8a3dbca5314691ed63c2871103551ece5da8aa916f51ec630a86051659053619884630b6503ee6d4814d1b4d) (ReplayFast.packedGroup 6 0x1c124eecb411649274e0c7858a93a32ce45508b2488af0cdc22b49cf81ee02f40d546f59206215437a44e389c60a52276cf2b11663cb2208c41109da300c82b8bc320b110462088bfc89db415c3599058875b39d42764229875a3002112c229044a07d215fc8ad057e2ff2166c2cd059206aa4e5c1c117f51b4e0be86d290df390411c8e4290132ff47338e73101108e65ff886f04722ff24e0cf4113823d0a2a8c555189615424e4c1611ffd271e28489c38d520e0a4dcc34108591c2626189b8838b071438449bb8d060a024dcc03d074524f649e82f6936f0d041f984349367142433f8766904b130c41249ad830607a2155cd6d1b2a03ec155459b83521af42cd482982fe05ca14dcd6d053620a24a4ce5b1cde25221dcc6a9077126ae52389a983fe28d24d3c8631e71269633e85090762317433647678bca1d9a48dc18712350e0635483f30d02199c64383809347217442f81a89343142447847f385da0b0c1e7429b8536077c3f98d94810b300c36883390109162641f855e871f0e3c65b8588904b0c8c412499f828e255a41ec6b11079267602489569337119c05485b693270a0c7428e98931f294c51a498d87e2069a4c5c3f312d9260e1da8fe892fb114c63c845492db0d040a68459015206aa48fc17d0a9901be215806f08650a0e48f82828503247c1404285923e0a1230dc91f0c35097e48f825e92cf1a340c3854b190215324b1c3f106530ca42bd462f95522d4c59644f99fea300c1518fff09f2192c7f4862f1fca110480849618ce619e4487495f98060ce426d80890afd161633c858492bb0be4333495780761ada4aac45d00d2114a4a9c8e711b925465528818811708f420580af0115253e0c285930aa51dde74484ed09ea1dda1b2c6a90d460d945fe45a180ca07e22cfc59f0b4206aa4a6cb41157a14742a6494b9e8226ec7a1494987f23a1249dcc030b2232f42cc4939948e28ea34dd00d201e11047f2869a80ef401c8048b0d00ed24de7a08f4303e20f6a477c8e111de303a3e4cc030f92180c49ac0890acd12c625885e3016e15523e4c7c9180524ce30c8b53122924c65238a3487930b742ac43c598020f2461583c492573d042258f42925330043098065077d12f60a284bc924720842af492196822c9242dc85b0f6522ae5fe8ba91156169248fcea705ba3a92123c2471c32388248ecf5907ee3d5a03bd00700ee402230cc6190ec630045a98c029237027416c826d18b209aa48cc04505b207b248bca4714a605ec06e842a922b300c3528342922707143d749118986010c085424f85be093a487c21f04363032035c06b00e20144065490d965a329459144ad980612b43098339190215a2485cf871ffe3e6c46c8160921338143278e351c6e1e0c70b84ee89bb07fc26e48fd977a156a47dcbb510b62e2c3d648f984b2096a39dc09d04d908ae39d8739077d0896112822b068123de2188c35086523d6481853491e319fc335481598061a8c28e84ac8c1f2e440ec46078c1e181c73d8e7d1ce6399c62f8e648ec3291c4eb8a3e8c6b25dc4bc8721100118c67a089c91e8517be2f7863485970b2c31a429d859618c2141c2830539092e1258e38848f091c71d4635902a18d2151c8151fdd0996151876104ca3ca2475c2a31e49218e1518f2285673ebc15946198c322fea3d2c863107223942c04701802a1e92088c14705be0442377c6ef18051ba628e870083b7275c0ed46c38d1a1b0a03dc07b0dd11ebe06787ae91c7031c061841508b91e9e28187a68db31b645ff46ff83761bfa378c9d50de11aee1b786ba9103140c19b86dc89b3300c35284d8849f003412747ab80be1eaa143c519050d1bf64f5888080ef16bc03b450b8a160fc418d84948a2f145c37e480390062fea386c70d17fd1bae4ea86ea8c9f12a4327458d968216323eac7d517f9236e228857a91b33eb415947a58da21e9246bc5ed0b1b16342aa48199032157a46ac50f0a22069a469c13d185204fa467c5ef0c611eae06781bd0f5522fe2208c02917322e445f8c0c80a3014402d8270897b025c25e48cd95322d4c37648179f320ed640b8fa90769232e47688c09193291c51a407180de01d4138406b80d601c413848c790d621a40d448c5972a1572461cbff05ba230629d8cab0b0122fe7a086971e8522f679689971e5522ee494859a91733d0c7a083df116b138460048b39e8231dc7a143e387be0f8c606469793620f8c60042ad8d2e0ab2458c4e500ca04fa457cbff0b060bc44818bfb00ca04e2335c66518f619aa451cbff11fe238c2c148a1907e2ab459148998d7a28ca448c0e1035509ce136806d04e521c65fe8e6509ea39bc74248299b0220a224dc49b17f50ac601d821d03dd0abe15782b0900f1a04337479d8afe03642b246bd93c227940d4428787fe0c5c1af87a4829305240a5828705fd171e2f0879c89db3a2c2768e651cdd11261f986a9089116f660083c518d20ff22dac9d70fdd145628a86e48b2b1e243b481ac89bb292c51a44859cf6201c73e42318b7a16d419d422f845e08c46064407815e15ba16fc0cd019e069a03bc5950b5a300c0d58b0b00ed098e7cd901103e73eb47ff82b302c320547f640bf867216ca003c17f1146195c32286530c6e001c45081610cb207cc00386370ca6191432c86571122275c26788a10386)))) (q (q (ReplayFast.packedGroup 6 0x4fa117c473045e1dfa57ec6e30f012ade4758f388b8709042e1458585c21612544cb8915d50f5e1eb8a8884ab1aa412a42c5819a2ada14bc29705890bee35189f905f52bee16a86b690e321c42b74af983be13ba579cf3912a73d3c50a494b90aa254a242ca911432252c342848513752bc67f58ffb2026128c1ba82a904ae2a0c16783772019284e78b8a1295df022c24a4aed87e607d422c4aeb953605e2563ca6d12712ade057813e8cb7394472c865b156d29867c48f9a94270a445488a1909c23cb4342481d9ca2129c4dd87bf10391c665df87188fe71fcc16083ce8c372edc3d642f5850e0bd40d3408585463ffc1bb90110c962982009c013001e0212127c013002a093a26ec13109b9099630d826484bf097c132461d8c3618721b8c25f0c390aa61b882a8852f0dc414b46259426189250bca131ee928565098f728497092c50b4247848e285a142ce9f05091ad671b8a148d671acc6018bc30d6a2ff247ac8f517fd22464488bfe953f22445ff48d191a22ffa4fac89117fd1b4e5a986d28e0300443804963958e2ffa237c9d908dd08fe288823e90332a7c40c4031819e00c21c7c38f1805022e066808a80ff0c4c4b1407b80fe01ea410c869153e20841ec488187e2220213ec06704f909ee033827a8e7b019c5fb873c85070a0c4fa49cf80ea273a574c03b0d07051c10e805900f90a063418280862320d41888c0c95cf08f4048826c95cb02442e14ae385e204ea33bc67720112b8633f8664864f0c9c2bd4adf85fe04ea56ec2dd0b01023e050808e95b706f40dd81a6903b2074140427184e2401a4a4c29f00b60a9a24bce850cf50a0e24b894883ef07dc1414ad794da1d32500cc01128e2802569c67d0cd52b3646a89fa95970fec32d46838cc60fe43414ac982c23fa47ff8ffb202240341d0c4a307412abe557877080a7014c0d541e983d630840f4420f841e2852484c909142928667a68a18955f2ce44208aae958f240c44844f98b1e13e2562cf1f1571125e24b8e848097012c22e4a55866216ca283c33914a913e627c855482af36a40ab8da687430dd416783710a0e0aa41d082569587139420544dd82a213722aac555188e153a47ac85511e92b0612080b08e3b051c10e807c8b5f100c59145ad8de61c740d6449789ea399a203c093080d0ef68039009077a16bc2d68496847f06ec11f4a6b81660ba444644419ffe1f5c3258fe91fca110453548d19206234255fc2a31ffd09fe033827e90af03cc0d5481990ae206255ec33f12f92a2e34a8666916738145fd8e190f062a2a422ca191166211255ccf3515212ade4fa83f91d092ad632c863704d917ee30c8aa10bf52ace01a81a6955f121c5964aad948e28d2553c2c90ac12a5e01d81ec952b3a74142489190aa239c2c1480f8d46069c17c880e809725540258890948b38d450a4771964e32fc591440b881629121ddc681077511be3b8846e95270be438081a695233d2c50c4a8f8f020bfc5164a8d948e28d2545c4ef07f52a1e11d823d034d297602d8075110928ee2748a3a90b308ec32a8a5c8f1b06040f64477808a010c4b7446f90b21e32117cf8f1f2211cc23b846f045d2916057845284e32914804426f84de31141384a8587f6396a4a6c94d164d19761fd865c891b0d0424649c59e823d0c31889c5181d2a0e28383a095033c8479a4a7f9e9628647b7469b8d3628621cbc39716f529f616680050b2927d672d89f494f70a0c72d8e9913eb39944388e6f13e929e67c18816891b117422c832d091915be74c8282811f023c2b7483188ba25544184a6ba022298625187ca8a4302cc2904a5d847a194452c81a694b7087402385b094b30ccc2bd4a57953217ea52ac95505d929362f989fa948b16b42d781aa8e4b1c944b84a4195322d4c2fd451588121452518cf711f060f1c7cc4a2f94ea288a40cc821103128b605488d29457017c06786ba8da72aa441c887286230b9c09d423f847e1b4a15dc2bb062128a616d8732892b12540d34a27971a216a018c03700612896059888c820719fc0814a23948e28fa50fc4f71e2d286e3428688923b2ffc41c88610b0115ce0bf857290df2ffc41c85808fbb08e42c0447985ae1f2a239c47903563e3c2398f908edf2ce4597469b9e5a30047908f350fb9156e53f855a870f1dbc1c342cd9cf60b3473e467796062c24607449585f21252338cc031fea3fec34d45d18ba20e8227cc6710cee3032208c41109f11f5e20887d68fd3104448e87e88feb21bc6b687f48d13247434441f79ada21bc0fb4625923a18921dbc91d076d0a366b6828c8cc735b44378662894f35b443784a68beb35b42fa481d9ada21bc40e449f9ada21bc24f41df9ada077a1fdc86f07f512964378d6d094918064378600801721bc0058e4f1cc50dc62088370874310441d04a19923a3d8250bc86f1c9928564378e4a942724747b14a1189662cba507c1870cfe155a506c4b30b01280e41085909403300453e87390b0d123e33886950cd90c46247831106b11d06453874093ff292c51a49fd82fa15ca4fdc1870cfe15323e5c4110bd61f2a3dfc3f91cc9167e2cf81b50f7d27e61c8823b05f127d67438e510cb927c601583ca93df1ee44b747638ec6181459149e994ea28da4f3c86f1ada17d43c183fa8d331a64355890e8cf719ec14149df8e0e) (q (ReplayFast.packedGroup 6 0x16fc5a140b797fa02dc5ae407b838e072417c807a81ab23045fe8a470a122d1c05bcb79146901ee2ec867f00ae08e428481490cc9015e1f9826d03fa01ec2848399148e139411480b714b2035405a80a900ae0b7c51a819d036627544ec899913be07fa02bca470c16142459f867f00ca041c02b86bb046601144b889b107960cb40d581850b7e153205bc22909ca07f433f80650a120e6430583bf016e033c38682f1111a02a42268aef10b2001c333408f811e069a083c50914b21fcc36486cf0cfe0194577885911620c4408185730cea1acc2ee819b106a2b8c26f40d580ca2234178870c816f182c0fe806509ca035411486cf04da19fc03d85090732041c24785510a9a040c05b80a916fe2bba247c5bf04510c4652c88b110b2199a083c88d11a60b9c0a5814705fe06142a6854f020e171a114c4e5148e182c1368509167e07f40328399107217dc2ed85e30bc208a42a38a590b6a01943578391091e08cc34f844d062201141e583df12e1151e06785b514b21aba114c88d05e214d208bc9cd158d035606a8228820f16a408b81070b4e0bfc5c681aa84db14241cc81c9038e2bba047ca8705be023a0fec70d1206142433f8a4703fa276c51a41fd97fa291c5ae89d7146905264eb893081ab03541df407b907201ec472858080f7052403d83990e1a2a6417885090c16300c59a8aad1806276c38082df0b421e3c351842105fd052603d867f0a1223445fe852715360fcc5ae407b967607f403d86cf0d92151c28483990fe609b45fe8a2b147205222a3c07b03fa151c11189db1559151e0fe826c87b323b42c0439d85e20e72111ca2b0d921b3c03285090732182c42c81490cea233411185bc84db24bc523860b0fe625e45fe8339180620845b08a8c80f7019433f85090732182c1ec8b8913ae2dec03d89d700ca19fc28483990c160b741368b8916f61acc33f85090392071c2ae82f90cdd09b62ed85e30a8e291c04e8b0504da011411d82330ab901ee2b585db0bc6291c582804504661564178825b00f62bba1ecc3d90b0115ae5c48b7b0d6607240e3855d05f219ba2aec23d09290f66032867f0a12182c16e83d90a1207240e388f10732142411e849487b3176c2f1854715ce291c5828045046623c4284839904761252119c0cf0ad507f628481fd0466160446882dd11c22ff44978a470a4e0f644eb809d0aba2ad40c48ace846708cc4eb893087b319fc4688bfd0a120fcc5ae42338a122d7a0fecb890cfe14244688b4b0a6a2ff411982f10c1607f41ec895d033607245b341499806019430584e509b6257c009849502920b12544c2371cc928e64eb8a8887a30edc31342d384721602111c3d109ca01941e7883505a60b9c1118a3911192d8e177829495c306340d5497980ca13945b542178d8a085a414c913034d0f56413872107aa25e2413c82716c5149617485248d5f2a1c570438f83360e3a271c6af09c501ae157806b035508ce1198828971b025c0654b8585d22ff244dcc030332226a113c22703552dfe02b81aa96fb02dc13543c985e20f22100c377201907f60ce89ab0fc21c12058cbfd048207f410080b0868b0ba41a24b7794e228ca3cacc031fee0ddc3ca4399873223b433f85090b6a20e42c0853b19562ff41f98b5c965302a444643998a1216d41cc8b5b0bae23c21ccc39900ca182c594831905be06cc41c8393148e2ab42de8a3703fe26643824b298732139403283250c16291c5bb80c305be2cfc0d98b6114690e6628485b507322d6c2eb88f08733022c272850900ca182c06d8b7d063228ac5948a87034e15cc0c582ff07312df6305808b064a01942728a4716ee030c5948b3f12de01142b581a703662d845564b2983922ca25bbc3bf079626c43ae4b73811202ec43e439d8336096a1ccc399073a04325accbfd05d22d6237fc23b0dfd28963c18a4492bf300c351895e8fe701941748a2484471fcc11183ce96db23fc2ac44fd829613f21f4c18f11350f5e1eb83e88b3b16742d28cab17f92dae1df83cb136225da5b4c09702252d9e031825a80d7025c0354b658d3e30325b1c70500ce16f25b0ccb9097207fa5afcb4b11e12d7611b86a90ccd2d6e11d823d0a592d665fe86a503320a7a5aac8e5134616025a5c239046e1b843864b498bd212ea111c22305f92d1e11b867f10522576354895c95bf082c56f4b43830a10dc05e8552966b071c11d81950ae5004e60186a30025036e06980db079522c604581a7000e051405488b096572cac6014b3181a6036c1e04b2b831e164c3be4ac981a6036c1e24a3981520bb2512c4e5144923be7bd8a310d720ed41598ac88abb2bd457b8a3914d229dc1cf88ef0ab92ca60e381a68abb2d1c2ae4b2190c223942c04a1196722a645084b1d91ce160252fc19f16590a1674282848b5f12cc2d749ef94be27ba545c51d1645258e0ef829b1b2a258c6c046758cea2a2a579c86315e52c664ec84b3164d2c5e59c8b2c87670ecc5fe4b1580e206aa155cd8105552c4e5ba8b229623006c00c801d0f012c367a786249617077c4594b098a021a8c3334b07903a198c27a89ba929b25345914b05925e25ba4bcc92f12f12c066008f2b09c2286a002c0050e811f0e49b81b5125513de6008f2d09ee2ae22cac2d90f850aa62ca80030599095e15482568eff239c46e413f8152) (ReplayFast.packedGroup 6 0x5ec51b4007800e12540a683cf034e1b14012884c823f05c452980c917fe21842c181db0cae18dc3228a4717f606fc30282f10932126c0a6831f023e06aa0b8cbff146a27ac4f68546823f026421741118f3220fc420834a819302dc0ed8111035e032432b86370c8a196424a8515034e116400384e9013228dc0ce8a53085d044620383230cb205dc08f8bfb037e300c0ea8c01080e0c945ff8861016e195c31b86450d921b3c643833d08361054233846508c2089428a8007093a00d408885df0bf20d0443e833b080a0f54041819b01120bc45da81e9069a154c2d5832b060e05c4377433d864a0cf44f68a35013a05ea19ecc03180208c45fd81b30bae0f3a118c30b03520d2c2e64177823e2fec0df81db03aa3004203832517fe218432b8645163a239c2c881770646101a0bbc3ed14a213a443a84130bc20d2c1c2817704621b1436b85c4846321d452883ed075e0bc46018231067a1f044bd85b10e5a25d22e2c0d30b6516464f68a511469047e5fd805f023e04c44f6859114a228d208fc0b703b62fec02f80c90cae191432c811f0b8a2ffc43088411639047e24a8515034e116400384e9023e049c04c8a3714a620122e2cbfb00be0754203859117fe218458e8c03061630042e289eb0965171619285cd0965164605b81db0192195c3228659092a14540d384590366001c274811f024e0d2c04c882b1009076e0ea8c0103b5099e10c86c505fe093e04c880483b729b44f18a3283ab2fec0ea84e50b8907560ea89e314650756305840717fe218405b865909d217544f18a6d14e2019459882671766093c2ea826714e229bc53284e90cae18dc36486cf000e08fc5fe8aa9176601944f18bff10c205e40ed80990e5e132c264842f03aa01a423e84830b222232127c2df15522dec37c80b5049e1f1629688288df32ffc43086f905e20ba42d1887f0b051be60df8ade8b230b9c60642678cb21754601806514da13a430580130b22099a2eac4e90b8b02dc32b86450cb2178424a80070a5a0f3a2c8c4950a5902861a588fa811b0284046457b8bca247a064c0a9015e032209fc145027d145632c849508ce032224ec0cf006a303441a8afa880f101c4eb8a4714690a0e6018219043a1b141988282892b02bc12744078bae2fec05b86570c6e19642678467000e0f3e16f87ab080e069a064c007034d02de18d80b71806145405b8c870d9e1b2432286370cae16d418d80c90b8a1754267856718062fec230858f05ce127218fc2f1093902de64386cf0d92191431b86570b6a02dc18d849517fe21842bd80c90b8a17545fd859109d229b44aa845308ba02d40598463044a2ff443e8bb50336137c178849d093206ac1e7846d15360c7c1f34591946e294c04e842a8af7321c5ff86370cae16d405b831b0d9e1b2424a84cf17f608940df86f916e22dd42bd8337067e21842c88bff0c6e195c2da831b00021be44f684b28b2314d417885c90426066c5a98590863f2bd418f47bf94ce28da37cc6f9013a10aa37cca531469125600b8011002a1254600431f95ee2e2c5ff8861063e1cbc37c8a3710f61072397cbff11be23fc2c1431f920a0c7a05bc0b701391c065fd81bf0c1609d2157c2d90076042a05bc6370cb202da035c2d9055e01ac0c084368d77061c23643a19fea3fac7fd867120260e82292cbfb0c16019429246af98de0f0234bc92f0d0f2ce44b7422b898a08aa33dcb2704bb33045924073862e01ca0e3c1c7137a0972039c34914b10156039805508b119de51b809902f519d644e842c8cb712a45fd8e191c4228922fbce59101239d43bb45e1803e0064054834108b117766008a6d128e161a036c07500da10b22ecc2dd047216021f8c3f1066e16ca065c4670152051406545c78bca061c36281bf03d110d619184348b7b2d0459f81ea8b530ce44aa45a7815216dc0398138850720c420f41f7853612a47108a451cb6129414181f68ae73c5c2708ac48ad70cdc41e455da022156625187ca8a8f12cc46044fb97f6084c3ce86c4894f0514516448f8cee401a226c091016d0ff619086c487f7365407d85f487cb3c5c58043df92861bda116c8550da9089e7158e2d17f608b411343db817a022415043d597fa063427d43cf8106028c43e439987ee118c267432f8682133a188c2d90f8909d610e805d080909b61a086d7135908ae2f8868684532d042f2862e8447027416c8910810b3fdc0428c0283fb292446241f7853612a47108a4509de0fec32d8e51094e07dc3df867a838f1d4c4df825c80af142402b837306f216d446489db0bae1aba0a4c6a50ccd041e234832f0acd040e0c285930a9d02de0c3887680f7276c4eb8b5c80af015c05b807b10aa1fcc5fe407b816e01ec3f98bfc80f7291c03d89db146901ee02b886d0cfe02dc11c85090732199403d85e31456088c0818aee80f7015c11c867f09ca1424305807b167e291c435886900ca0e6451b8a3513aa07fc38381af0e421c144618aef0e5e26642b9817f07fa062c13980d587ca0f6a05bc3f300ae02dc472885d135606bc41b80d4816f19fc02b8509148e02dc02b819d09d2182c2848b3f148e19fc11c886d0fde21a443586670cca19d44ea81ff0d3e1b2438388270e421c14461822b065a041c2f183d5079e2d0c13a82ec820f2c1439783e507be1a5c60682750356))) (q (ReplayFast.packedGroup 6 0x29125a5c1ff12712d267488a9494f708dc7488a7a968707d42674b3b920a1d4a59acc0303560d04198843301be107a40acb2504ba20524edc9db1469253e0108023003a19f44a745999ef63d9c7b78f89093a0a7410182b302c2190447745979806165c660859896432ffc48185828027300c3098012963b0a1c0d34b1b9ce63a2255ccc011e56138455c439587e60e5222cc05b00ea11621c3c13103fe0e1a47fc8ff11b92c660c5821491e723cc40948f1815623c2176c2ed07952c165a98b2c900f1a8c4034ae191be2b8257dc18d0432297a118c417046100fe01f821d03cd2bde49687ee93bb29b41f6432786260c9a2dcc51d0b722772350c6a10c2e0a5257ac4b315612bc62598818862f02743408316896341142584aef9646186412d4ae7946e32ec51a481996720972153c83f10310a7e14f82a700b61b122adcbbb120e2d442ad48f98c3223e2572c3c51f212ac65a98b2294c7298c51b48038be62ac233ac3410ce900be5fd8341005e0164304822510052ac637186d7068200fc38947459562250c3a249a987e62b3a41bcb3f149120ce4198837060b0d2c43a40bb8cfa0c12044c0bb0112297a413cbfb043a209a194c83f13510c5618a832895c3240446e4adf85e216ea042c8d9076a0b2c0424acf8cfa1ed2353c0990d4d2b2633e87110f0a2bf2563ca4f0ea5073610681cd04b517364f589ed17fe1c1c2e64485952212147a14ac592c622ca2aecfff0c8215720e4cbfb0392017c1a24ab5884e13fc555c021049d09ce0bf8017150e19fc13946039806180c28984da953b0fcc1a0845e94b323540d382f906330c6452c43058d460c121a1cb5318062fec19b834294df07fc546457d9fea15f47fb45538a02163c2a94a5f97f6084c6168214949320e412e4a2f95562cb225bc9eb13da12dc59249b9814a26e2516c6a307e6053227fc42710150cae60184ff0c0a1e3c210832b05fe288602c81f88b13066c2c445f98bf2182460649fd8a5a12ea286c1a70a1a27f250ec219030607ba500c171034e26f417f446d863611b2494cc0109ca0ce44944737980226bc39b49df948e2c124dfc9cb0c3209d24decbfb037a0ba402f852286a3300c27f8350936b19f42808148935b2aa45a98b22890b2a4424289b51e8125ee30c858692f30f1c7cc497585e214ea4aec4471119253e280880b835611a440544df8336066426f43e793961c4c36b8bfa81c7038c074842a86cb1acc351836507cd252e35480b305d2122c09c8055035524d6539883a8a97037407b854a8ec329d43b0424f85fe093c0d547ed97f618143f647ef8fde25da493c3f3124d1db616c876c924f20e45fd89cb0bca24444938341163619f43da84cf14a60c9423b859492631a545b2492790722fec00c801d0b8d244e02c8bfa9223060c10c81e88f5306fc3d448f1803e00641fb8341110912f616f84bc91c3253c63281028f3f0fe43b48bfc8497092c7158247103e381462b8e2c84f3011413c476b8ed62fea116c9030459127e11b879e83ef127c0fb45478a8e2ffa46dca5f1631186e4f1861a87170e2c6014345868a2fea13ac27517f50f7e54e83de87332a741cc48c996422ffa1ecc3d917fd231658e8bfe9183146c59a48bb86c62d222c2c4c50b0922c657883a08b87240c4a5453b8a762ffa200c4010b850236066808c81970264065422b85c208aa44ec8c117fd08d611a8ae486f30de4489488f813619d2445c841096620fc0ff88ba801329dc5a8800890ef2d0412e4715969a1c52432c2e110c921ae0ff8a2e868718645a98c030d620d0a434c6c503d121665a9876e8f47300c3588420872f2d4c50843598aa61e8c0f540d189920e5a040cc0106b21074186402981a200a404044c1830e17cc260483d97fe20e45aa46bb8d1a0c6c35d4835864a1552414c0070a121caa020c041021119c67fa8feb0ce23fec809847890170c842aa47a390161e8a361c3230d850c5e18b842a904f017419d482197fe12cc29a82f109311ab60a286ac8fdf32544b947cb98022d4c500454f8636153a3e0c1ad08961c923b5c40504260174570402f842600bc12d476594ea067229dc53b195214d239dc2d9030e165462881e284bb097459346f9873a1bbe628820c8d5f026c353c467085d0c3e19b830e8bbf300430980650d5e24a22eac4e9146517365ff886104122d522e2c8db034d170e04985c28b23139409c457f97fa1d4c42a83b28a2b20e43b244b19f1218b446786390b9e095c2e884a320223ffc0b088d9093b0f1c7cd441b802e004417c86a908a5101e2748a3687d324d42bf4307860e09ac05c808710050f1650e8a21181d0e66493888e827b052c26a813c820f300c08381aa80a7122c029876a870b1ae446c8ff718063f940b08fff0c960ddc47741f783ee15ba1a6c4e914da116219ec7fd044d080654183a10d4e0804167432b980606ac23483e8863f21844454039864612c2015c039005604e2183c0830146200a0edc1a703ab0c6c2a6417793ae0c841cc417185be069c02f81f881c32fec0d586c5010e21f206bcac9099e038406b83c4800f196400382d90ed9047e5fd81bf0c0a053424c80b681930b6439d40078bca001a05bcbfb0d8a06ac0c7887c800f032432c8bfb0e46047c5fd81bf0192076c05b86570c6e191432c8bff000e266c233809909d2) (q (ReplayFast.packedGroup 6 0x19e61f987890cf219b25d9ce650cb92ec62748a32975f2ffc4368534975b2ff473383f9174b39bc1424b9d973a300a5cfca87134101ee33f807a83bf077c35a8e1915f121164228a84951318045444b998fea24843038b9b1749055e1138156839b07345fd4a0194022fea146cba1051928567a88a14942f3d4450b46259ea21892475cf4f142d187e475861e972f23ac79d486390c6187a5b3c8631e7515be743856e8497092c72e4a598496397a005c24b0015091e1238e5c9243091c72f47f5848e002a327c7f51cb50a6e14d864e89530a6c25441df83be193a3acc0cf0eb10f9e41c83e68d1300543444073802a01ca48ec34914b123c62f289208913122460148cb96ce2fea224c449138d0d7e4f188f086330d7c18c40bb87e602ea43dcb9710f5216654c8858893f140424f45cb8376172a0e8c1d117fd214e4298bfe84e7232c5fd400f801e09ca32dca710d7a28fa12fce91053612a4123865b1732097c54a891d173d2ea66ca80fb09492e8e35e8b7693cf07d4442439993c20e624b1c51d0a29247670c8bfb1b2a03ec4f347779d2238641258bfd1cca24744b1825f0cb61dda459ca43146d170e1078e1904962e8c5cf85c311652b1670c824b041e2e64748825f152a2e8c5628b9e9513181c5444ba5952a097a544ca8904bd1dde3bb8a949747397c4044ba183be12a22e1c1df053636542e18d80973f397c72d83ac89a32a8426847a98a261ea25cec19909592e6e5fe8e6509ea2c6a5ccc00b1cbe181a3bbce5f1ce61dda5cacd9501f60a32572c2ff0229248e48189f4923f092c728800b1cba181a48ece6517fa002c306860709ea394472e44f7919e13da372c2dd0b011a2636886e48b9706542e546858d122c1c34244f787ca0e12242cf2b1e6a300424284f71e2d23e65288ae683a3239448e410f898e043a089c1d1039e044a43cc2590c322fec1068c5111f11be65fd82f103361be2216c3210a9610b20f2c1e5180115ee2bd87c48abf0274340823b10f107360c489230abe2ff40cd82e90399113600a800d150e1132064c0c905b206040d582ff15c91e5e5a089108847027443c43fd82fa06ec48f83fd03d1076e33e8911037a23540ed41579fca3fa480087970c96128c1ba825715060b3c10082ad0d161a243428b0702ae09c40d5900d08463fea100cfe51fd21e5c25183750402095a211cff50a02108a5c9c91105fd2e3e2318894971b1aec18881a697130b9c1778b428c1325cc4b8832510cd0a56304829486b32dfc1ac450d838a1432366c6cd17f52dfe06f854c926724cc5fd485390722322377cbfb0c26066442982e900ca1bba5bdce190496002c1078e5f0c0e2fec6c0829b1166396c1d68a9504ca188c3128f4f1e72218c4008f16865f0fcc19749799ef6080a244c6a309111a3e7b3868f12f123fe42a88df11fd1bce5fe885512061bca422c78317f513de27b884515211126003844887bf27ac1ef4b7997f6243c0df887c8cdf19fc2808237029119a63408669000e144c3374a199522286427686848d87130c3614b09862e2a1a429cbfb00ca184c429470b8cfe2c2223fcbff107212ba23dc47f08f6243a0f5c70b03d52dae5ff88c711a12d9e032837a919706fc011801f0036181405b44af91962ffa0c8cc030322164c25748b7969a2ccc59742b5916e0ad45fe480787e6201a5b0c6190c0a1dc2585c6ef04b52bee2898b24943f3cb4600861f0c46287c4314af582c21572578c67f16b90c5e261831695cb00ec08a4a9b98020ccc54d4aa785be045254dc373077d2a262fb8a948cd319a4643866694fb053c0988af48e331d4c59d871894f700d4179440f94a2103a4c5c4e914ea2232447c341111e06aa348c691171619aa387c3f30cc61c3c7324909955a27644ea8af091231aa444842a597fa02ac22c82a491230fcc24647fd95f62fea2b3c8310acd1eee20d86de8b3725142cd476995ca3e3a39bca9b063d1bfe2748a328a37146c37f462184320604553461f8c3e18842768f38870f1a8c4c543579d122a247394197832e36540ef8909116629ea122ca690afd0796032860b077d065e0cb8d81053624244598a7a832f08e45858bfb17fe240c36a8197180229d41078b0b17fe240c5fd835718060b644488b530e6e2c443fe419796c208dc732820f1ca239647378e910ade3a1473d824505b2316c5858bff12062fec11c858311a21da441f87bb0f720e1c0008a87006a00c40f28b41032d0e1e25983870d8e0c841f98a7c8d8f0b64166803b0d8d0c4e1898a7c96c32c2c5ff890311212c2e11b8bfc88371394059833308350d5e1ab823717f913be14d84ee86af0d5c3b4c239139623441078d95161629ea1abc76903be0a6c6ca8d8116d62d9c41d8bfb07e629c40328a2d13361a8c1ab86c516c12dae0ef8d95046e2ff414d8d810472300459087bb13d12d9e14d8d8103be0db46ca4b6581fe07e23c4c6a303ea16ca3b4c909116629ea392ca510f121da4392453d8a6e14f40f44431813211f425f84308f4329b441d4143828a02a40a1472586121c943d0485397f606644294b6182660faa53ec023003a0cba082c06f08561b1408281e68ffb394411b8e591d222ff47328e6f0ade29f474246c79cf61ff412286c68eb32fec02f89bd05d202cc3ac40d381a6037422e4b5f84a209343654b559c42) (ReplayFast.packedGroup 6 0x2ec601894b07e60ec2002c509000a2ff405d8c030d2205a41ef8aeb13da0e5a0b4c6810cd50016284800502d205ac1f98c0111762ce441e8971064a294c3e740058176001428483f317fa300c26e84d2800b14241f98c0117fa215405d8c0300ce1a440028691037e300445d83f317fa215405d8c0312062b4c5758bb505c62f6c2d68b11054e2b3c496834b14a60594343400589ca12542698a9b0f8a2bac5da81b30696059c5d782f106f6223405a80a9000a1be21cecbfd10aa1e2c454839c89a71a0433243b9843a224426985d512c20d2c1dc494b92960a9c09880a09453059c46e4a2390721e242434a0384460f924a1ca6d02ce20fc35e8a328beb2a1470c85f4907b05ac4a14209841220f24f8c73910d509fe0b6896f04fe28a413c494980ce186458542179292085a4c4c34b14691f660ff8a22853f1f645fe829f13e91f663ec806710760dac2748a6a8fb31f643f2883a8fb31f6442a8bfd18021fca122ca7704891f66473829f0b0509163ec824492db38845e8494b9482216437e84b28def2a6437b881891ef070429d46f782ce1bda260ce6709822ff2444c88909ea0a1221ecb53135a10f44e1407387e6005c2878072911f0b2c2204889950a2eb2443c85d107e1dfa14fc07d10aa2ff4033883b09d21f84535419397fa069c56d8193053e0852424c0f70aa91fbe454878b0b391cf65488a16890f2ce42438b248e5b2cac08342259fea089230dcb8b0c351ca627488988e23130c0498be08d7f2adc3f546999e3e098a260ca8517bd03f60e0858081f3130450940f581de03f407c80f507ce10ba2ffcf2d1e421a6c5e98f35142e3e1c31686b917b917e660186b1173917360cc86131615165e1f5821d070d148e0be87cd0d7e0d02230c9d7144d098e5cb89f0844f086458c41399b2a369c09c8b070152089a112c63904c5054e42486cf0d920fcc12a846508c2089419d82150bf206340a9894a87af0f5c39e44dd97161734575448d8d46047a18ecb53114101f603e8aad09ba275425988c480fb01f41fb88748617300c3a08889110e2cec57f8596800b0014362426193da0982168c219043a1a644b6426198062ed41a5830b1405082e5738a3709d226542468c0080fb019c178807d10761f84077c0ef16c9039e4c08a3681831a8c289866c80fb01f410c888e80fb1a043e380e70e521cb43898261063a039c394807d14a223dc203806705e21f1c1f58c030416186452b8fe50e5a0df441188f91ef60f1c7b38f171c32002c1078a590c0e1e0c70289031b2a2be454283ad0c3a3a4454a8863076e189c389901900ce0bc41f58a6b10e23c7c5cb89f11f0e3e6c14e80c1064a3fd460184e10b622d0429b82290fde401c82289890c72156479590111e6a3ffc5488be6818330042ff86170b6217c416881f480fb019c17887c7063a082c38886a717fa148c0d580e70e5a1ca4389826106fa208c03e806705e21f1c1f58c0317fa039c394872d104616c4294822916b901f61928c010bfe185c2d885f1168207d43f780c101aa01f247bc7c701ce1ca439685e50b61082e3e382f100ce0cec105888f843a2b3a3e3c1c111890c763e3821d04321b5c3468433063a223a3e6c3230cfa10ca3e3c0e70f8e1cb42f987290b611f1e4e588c4838f24140e345df98020ce427285de86f706fc1bd4381846e0e02073c0e70dae2f8c47b40e797ca231447380e714a2070433e842b064a061c4b785bd05b1039e52882f100ce027c3e380e701ea1f340fc4be597ca23120c5c18b034d2f9e0b0897905652f9641c81c1064623dc401826117c12f8e19086e697c30c8c33e842a8283029c0a28140942b2d4c50a45d38a3a272c2e98b2297672d045934a159766300a0e2c1a7038a0c423f5c9530fd62852131c2630ab12f7e73783f913252f7646788d915e915be728856e8d271a743498c0c96973dec0598f87131618b435c8fa3169625e4042493989d224e25b4c14516d11f3e04e87ce97b717944884351980618141a845dd96a61772245c4e914da02cc2454bd9980614042104bd794a627a25eac83f16492df65298a3496cf2e6c72885f6928b3c7c5b346f783521af44a286f693f70b640c385e5056306fc158445588aa31ec22d47458bca244456746fd8dfa142460089eb0e8a17944fd47f194a21fc24a1c16912e51bf660089430df926362f289fa8ac7300c2b48c850ac524de0ca83f587ea263205ec0bd16f923f65a888fc8df3168c37c85a487530ea409f80d48b531a8c2d448b5926e22d25e9cb0d09da18924f8c953142a13b62768f34808f011c4f84bb38c322fec174819900b22c2a1cec5a3073a1672510c8f109fd268611b89a08fef051c510472397fa02cc3918c590fed1ad611c82f10a690a6e14d86b51c3213ba585cb0b17f52b2e41c880117f515be56589930ade0fe45d94bd18f062912220c2a308812f3e5348bcd948628fa32ec7830cb92126174884894ab3004296892888e31b1452a846b8d8a11ac238890e979703ec5834b5997fa1b7c5ac47a785e61e9a5e4c6a306722b0a383c70717fd2f1e35184e5067225f25e2c3f30d462a1c33443bb8d460eea5e1ca53055d2efe54a8a1e9013248440447078e0e12ba5dec4e914da0e1a5ddc92f148e25da109c21317f52ee6112821384260cec0c7805906811e2653689e51465))))) (q (q (q (ReplayFast.packedGroup 6 0xb441bc860b00ce1394169800504fe09f402782d1124e2162169ca9b150d0b466c084a9000a2ff427a8783172a29140b6827f1e2e013c5208f2d134e1fd4732860d12420d5c132886301f6365459c82a703b22a6411c827d14ae20dc1d887d11ece1c5470c8b511c0a065c05083b70fd60a0434d8f6f1f1212743168267a0322ff40338fa311b20b2c1688bc10dee1af413342d1a08a25e41da839508210a063318e91137509b61f984c3008617cc3e68b1104d909fe0ec800500622a1c00b8031150e005448e42678f2228cc51a86f914ca2b1a0ecc005046e0762129c2f107d507660ec804f18022d4c52b892710b107666008bfd009e0a9c00281d9180217cc466804316bd07664f8827c82db24841ab8b48809f0014027823717f904be1f983411109013e002804f04722344002804f025e05b40338167107e300c1168c010c261d243d2823912060b8c0ec83951805076660183f30d46197c31f834b0f6e2c440e3412f800a013c11c812f11a1071e3538b34825f20fc027873917ae00141168067180604bc096812304a62012097cba307d6087410c8a2d0b2e04bc127404f84463c5c0b68f67180600146c084a90fea2e545e889210c0e0a041ce82d1044605b400280670d6a30047968f671b0212a43fa8b9517a224843038f1709ea0d5c30e8b4910c60edc13f8f171b0212a45ca8d9517a2248427a835716923d9c3c18e1918061bbc73282d30d323c7c11c861b208a1ad43098b0b031e23fc3fa86070c3a218c1db80fb1f462b9c527804f037e06f447b8e91113a406449b890511ca38145838a131ede3e2424e862d010a1a3c50d8f430c6227143e181c717222eac58781d918b60f1444f404f95ce294c0278c030d462f62027cc030d6a0fac3098b0b032a176459c82670d8a013c06780990da2042c0f089fd164a300c13380cf126e1ba213fcd8109522e545e887831c320fec5428c031802184c5858195031e1bbc1f98fa304fd0a065fe8e67101206641748b490c3a218c1db8417083a3a441748c03033203ec6ca8f170f0636040338167107220fc0e08e19068a2c2c7028197050240642fd8f1f0d32284c8228b4b128510763778c00882f019c5b08b0a85a7065c47282d2873b019c00282d1038208e46018c0105b6186c1ca8c0285b7184c3a48a2d178e139417f83870b2e00ec178812505c61ada168cc0305a2001435a822316c2019c58581990472066c4a88d8109522e545e887831c320fec5428195031e23fc0b68f670fea24843038f1709ea0d5c30e8b4910c60edc59c8fa307e609fc5368ae70f1228cc5278a431132059439a82db037e282c50486f9073a229c3a742db9672019c557847b164a2d3c5ab8973181e1c6455d8bab0c1e281437c427f9c3213d407d8d951e2e3d9c6018d811ef628b435183c705fe189c0fc82df1d2222741f8887111ca119c78f86991c0a047c7c3901913a23e6c13f42d1928605b41e382231e2e00146c084a9172a2f4449084f506ae2d247b38839032e1a647bd8f871f360fcc60186a31e3e38140e0883f02ce1fd4303861d10c60edc59c823900ce0b6c289860504e6105c52984c5097e133407384070cda25c41688b630b2e19cc02282f105ce113c17181e6882f300c002816d04463d9c6c084a90fea2e545e889210c0e3c5c27a83570c3a2d2443183b702ce20fc0e088391c0a065c78f8a2d078e1a647bd8f871f360b6c30283f304a6316c35782af016d0b6e7d183c71ef6189c70c84f501f636543c182391b024064748872f04fe26245278b8b15420d2c3d68ba70e3e09ea13fd0450e1e02144dd8a1312f109ee20e8a3284f3019c426853f05e20faa0b6c005082e2ce4523892f13be25dc0b6816504fa1e9413c873305b609ec4358aa510d6261441f876e84fb2ce44ef8165148e05b413f827d0e8e12d413c88e510720b4a13fcb3913be05944978a4712ee26144c0827f154a1f6213fcb3913be05944978a470dda09fa20bcc03082e177a018c1bd006107f64748b3703f9105e6018005082e144c24a44179806134420b85e90f51105e26887ab000a300c3518043082e27e2268c005092a28ac1b48a86892b13442f9849489a320e43b88995033912560218b5e882f134420b8b4116bd105e5508b2d164a26444ca8417111511ee4c28770853302d4033861912920a6437c4429980612541f98013050e0d241e743df95ae30021dcc6db12922c8a1d8c16716490dee5198bd50d7900161bd80bb1806001454c8b3910322f540b381ff15590dee3c18f670176300c0028a411e5a300454c8b3920323fd46c084a900ce20dc702820f10322f5470c892102ce07042778a85075a0ec400280bb180620640e0816714ae2d4454c871516722f545208c010fa2019c37b86bd10be132c5bb8ae71466293c52184e9045619f40d989bf080a0ba410c86a1111a02d405385490356027c598837a87633dec1e38fa307be2a643e883b907610f7e6ca8ba90fe603ec4448bfd1cca3a4412f8a1f01422c1c43883b7208a1a6c55b87eb0c4e25e47c383b5093a236444743b9880a08641dc82eb09c50ec65fe88550142240c33e8ad305c614ac29886e316220cba1bdc47b085106ce5fe8bc10f221d4c37c4005889202ec0028bfd180628e41f983b082d31bac5a982a7142204c45374005889200143058c0117fa) (q (ReplayFast.packedGroup 6 0x2a141d680fb1b021fd430380f913ae0f1c4f589ed09663d9c6018fa300ce40647bd816309ca30047958b75162602ec0898b250ec626140cb8b4902562c2c70c8f43156e099420381990c462c344a981fd12d6189c7c381b7142613da089c16309aa139c07c89d7000a08ac4f589ed0966300c1fb806710c240645ba867d027223c40a28099034a07e408982e70aa5059e5fe82e903322524589416381f2275c002822b13d627b42598c0307ee019c43090191336058c0668c3f019e151c3818add0a6a23a4178888d0d462dc45ba867d162606941418299164a1d8c0d18adb115a2cec5b1831b05fa072c2c684f882c7300c07c83f71336001409cc9eb13da12cc601806710c22dd433e8501144200ec3fb871d0792267207cc0f911ca218443740f981f22aa4033886102c626b460084e5053e059c09c86450c6e195c16988f115ba2e3c2f08afc82c703e4033829f02ce071c0f8886102722aa433e88fb0cae2e3c32987b3170e1cbc0e08a33146a132c0d087850dce039418d871505be03441fe8b5102c507c65fe8a6b09d228ca0e3c841107e03e45548067038e218403380f9053e04e4554867d02ce195c5c787b3108207045198a3509d2068413f827d0e2e0f5a0e3cbfd0fe629ac60084e9160a08c44b28a3c82c72d041ae4139944e07c45fe40f9838e03e4430807d11ce0eba09bcc0312222d042dc86150f1d03e607c84e9146503e64308c030b6a058c0de81bb07ea0ad46ca8ba11c0a077c49080fb1b02193c1d68e91152a097c0e08fa3078e3d9c1bb8ff700ce40647bd8a6b17fa3994438861f036e0edc13186271f0e3e6c46c85ef0c7204dc0668c3f146614d43818a350e5e0bc40d08e1902720c7c7f281611ffe4044251837504ae2a0c16780f906c104de0b181bd03760fd4601899b10c204da1b0c79506af080c4c1431f95420c7c1b08b24856b1a8c0a64137838206f403386d515ba0bc44cf8137035602bc0c78adb0e06252418d87710b8210920b1c6ff180616d40b182b509960e1215ac0670b6a300c51683c71ef63d9c6ca8ba11c0a077c49080fb1b02193c1d68a6b1cca39bc5fe84f5050a1fd430382650f06386433184970c3e0edc313813f1f46300c74889bb036e098c7c38f9b11b217bc1ab8f171426140435182b505b21e021c2c6590cae18dc2e582df063628b437380e486af1b142f980430b610ad6601901916561d2458085fb0709058e0b3886100fa239c1d7415b9cfa0ad473d415982b2056c495415f82be058c49542978032006c45a416782ce0a5c47b87e114650a5e0b382d3038e0a5a169caa910c2019c0e089ad18021fcc2728bfd176a216c5d782f10b02223443f829916450a5e0028c0306ee3fdc6c084a9172a289449080fb1b2a059c7d18f7b20323f947028783037a06ec3278e9104be0eb454a85b51ece0f1c1fa8297000a059c2da84e1078e3d9c6c084a9172a289449080fb1b2a381432783ad1d222a540e0878318060ddc7fb8fa31ef640647f28067146a28cc5d88995133229ac70c85d3164e3cac5fe8e6510e225ac55b8b7b160e076431381b701f20f942cc429798023cb42ef8929143e1fcc27283391e2e0edc5fe8e6510e2266c78f86990c4e3cd43518501074e2a4470c86850b310a465198b250e2a29a43f08b3d01a2237c46e416782ce1f945194279980614044af89a8838f2184472886e82cf21840b388e510dd059e430901907e6059c2da81a515522b7426588f1159106967028c03034a065c05d41a59c32001460183771fee3f947d183c71ef63d9c6c084a9172a289449080fb1b2a193c1d68b490fea181c132861f076e189c46786390cfa2e3c3c181a5008617cc26186e704f1069678b8f1f0d323e1c7cd88d902c23ffc80884a306ea0a5c54182cf0f2a3fa41da89791426127c0fe416787e6218480c800500ce059c41f85b50cfa2e3c0e38aa914662ec44c484cb0e2a06845358a4f0f0a2ff439780d1120a06941718b2d0f2e1e020e3c67d171e08ac1e38f671b0212a45ca8a25124203ec6ca8e050c9e0eb43fa860705561e0c70c84a5111209947d18f7b1fca300c7fb83770176065c30f83b70c4e233c31c81c71e2e3c7c34c8f871f3623640b08fff2022128c1ba829715060b3c3ca8fe9076a25e450981fd14d60ba426a84e70e96013c1f540e59046038c072871284ff019c5358bfd1552218413e872f099109f648281a505c62cb43cb8a8e84cf19f45c785f304da2f845c982e301ca2b8a0fecbfd1cca13d414041c798061404351867d0be609b4261832312222f840e388d701ca2e243fb41f194d613a451941d989c2254a0dbcf1f04463c5a0b5cf1714260a4450b416584760bcc584412f847221ba027c90f12c21b1404c8483085d0016002823704fe00145fe827d009e0a9c59c812f02ca0b445fe8903153208e43f287db146e23f41d98a430ea6249c45b416593be05944d5412f84fe3c5c002827d17fa1bd40cb8f1f1b0212a427a804f041e05b45cb87f51cca1834490835704ca218c5e98a9903b21f4459c82a70472290452b83b10e2a3cb45a880a11e6a04bc54c871516720ec45fe8903054e07f412287d8825f3d9c34c8bfd12061bcc5d18f7b078e3e1c3148f9b04ce2a447a189c103e224ac0b585ad036e0e24359812e85a3293c43d412f816a04ba13ec00503b2) (ReplayFast.packedGroup 6 0xb42818505046a2802016cc030d6205340cc85fd028204dc17487f7016606ac016816701960ae415e84e70f7904f609e80810166300c358807d039605e45d8897d066e08fc16f417981661e8c0a08179026f04dc102878e827b070404080b318061ac40e5813d176225f419b823f05bd04f617480b3027a300c35881990f4617f40bc8911093606440dc41cb8a02300a0c8c5f10c220ada0bcc2ff0dfe234a0b3c7f7049d058e00083430fa5050617487f70f4602cc60186b1180205044c581ab03221e3c19f897a81030744040415f80ca184c24d85968103020443088c5107e210418240a19fea2bd2040ce05103e360414d892117363a4454a8b991f462ff40b18461078e3d9c55487831cca40647bd8e190e2a13bc54288710c3e0edc31381f11b2a03ec0db8b0704c63e1c7cd88d9059602845fe816315521c540f88e9102ce2ff40b18461078e3dec7b38e05103e360414d892117362a545cc87831552020470c84ef150a21c430f83b70c4e3cb455b87eb1f0e3e6c7d188d905960ddc19c861310c22ed41f9867d171e39946ca80650bbe139407d899b1e2e2c1c34d8203076a0a8c3208179055a1a2c50d829702be056405b874103821be440c81cb144105e603290191fd6400410082db03822062050cff501422aa438a8861160a068c59e817917021cbc13d40a19e5a1a6c10183b505463ffc32583a1055a1a2c1118f1714360a5c0ac83bd2022128c1ba825715060b3c8068ffb1fd23f9415380a1108220620f8caa910c20024468840d0e5e046c41f884111d20d2c06841cb816a15b422941c79806140426d41639806020427280650c262ff4430816311a210340e0874905ba2c441c3416398060ddc0b18f2d1c0a207c6c0829b12422e6c7488a950bbe3c5c4d380810672184c27280fb1732287c7d18ff70f062ff473290191ef636542fa88711e3e2f4c79a85b51ece0f1c3f586271f0e3e6c46c82cb0c721404351895f07e6255445a8a9104060ed41518fff11620ab43458a1b1c322c1a0d0c0311639058e040815789ca019460183390c26004c1f985010d46257c561899b020e00ec38e83ab0f5622040d3411380622472040cc0102262aa45a9890d17fa044c0ab8c0113ea21845548905114601f40d18179170e2e0438a808082af2ff4600886102c62ff40898461078e3dec7b38e05103e360414d892117363a4454a8b990f0638642778a8510e2187c1db862718023cac55b81d91f0e3e6c5208fe5053a06847fa8d95034a03ec10182b302c23ffc3258bfd1c32360414d84ef150a11847d1882502ad06966c0829b09de2a144388e651b2a03ec0db86630909068e55489ad14fa20fc1a541a197fa044c600816788c20fcc43082290cfa14045c78a41084e0fcc55489ad14fa20fc0e084cd0f0a1b9c56787811226094c171411397fa044c4738875081e27ac2a3403f8cfa17cc280832310860fcc401803f08662ef4531411397fa3004089886102c70444468411383a216d41e38f7b1e562ff427a8e651b0212a43fa860d172a36545e889211736044c78b861d180213843118f67076e189c07d8e050c9e39bc14289a712a63e1c7cd8fa311b20b2c3c18ff718060ddc31c8157878e3d9c60084e11e2e3cac7328bfd20323dec74888711e3e3cd45488203076a0a8c7ff88b1055a1a2c1f28e19160d051633f88e08227074440040f991be2db205dca9102c20d5c3eb407d80fa20e4464407d80fa03e408989d707ee02ec4d68c0110c22aa44788b23164a1c5459e8145155223c41fb88610dca240c116867d162224440bb8341035619dc2748891048905165fe83b9031a051401d873a828b1aa45678a53041504e64308ae0823729a44594113817603e403e8aa90012218414840f9907e21041a580bb1552218403e8009146628d438a8a69149e1b6406840bb80fa019c4308c03017627ac4f684b301f2218403e80bb13d627b425988d081f32ff436d8199129203e42e68c0081f31ce41218b22817701f43f28a3280fb02ec41b80f910c2044c03e88e71452221c1a54113817603e44f589ed096626b460084e500ce1fcc089888d015202d44eb83c71ef63d9c6ca8ba11c0a077c490878305562a141d687f50c0e2ff427a8e651cde0a141328a1f076e189c5da8f2d1f4603ec6c08aa910c240644e88b23164a38647f28b51167a198c4678497156e1fac7c38f9b11b205844008f171e3e3cd408d80bb01f227ac4f684b3135a30043f98bfd09ea365470281df0f060aac5428e651cde03ec6c08aa913ae3864331849707ee3e8c33e89d110023c5c78f8fe5078e3dec7968f67174224841d68285156e1fac7c38f9b11b205843fa860704ca287c1db8627119e05dc47884e52032266c7488b071426080c1da850102ae0a5c510411b9fea3ffc325887903360a6445588a51152271403b8a911d221a14477411393d627b425989748177218407c89eb13da12cc08980bb11ca21ba089c07d0efd02ee05d80f913d627b42598c0316ea194c32c8a2d164a2d0408980f913d627b425989d08227109c2e582ff02260b7c18d89668227300c4f589ed09662dd43b1865316e21a8c4eb83f700ce218409c81f9027e032c3c282bf05e20ba417782e709aa046c2d5858f0f3502ee07c89eb13da12cc6018167000a3f946ca8ba11c0a077c49087830556))) (q (ReplayFast.packedGroup 6 0x2a144388ab701f636045cc8a1f1cca2ff482290191ef612b41bb818f009606f40fd82f91c32169c58380d50bfe04447f2404b980600ac00486a3095a063c1bb8613038e1394082806506720f047d18929007e004c7fb8f2d1c0a207c6ca81df12422e6c7488a950f060aac5428871156e03ec6c08b99143e2ff4732904520323dec09c84e5167214e42a08bbb03d20ea4025840905bd04e67f285ff1c322c1a088cb3917750416702881f1b2a077c4908b9b1d222a545cc878317fa215409c8e1915f22a14438861f027a3d9c1db8f7b078e189c473811116a600ac2728009208a40647d188c50f8e2a7c42088a305e224140af8ff502ae0fcc33e810482af3c5c52b883b10ea1a647f28a671f0e233c7cd88d902c23ffc3258559202240242478b3d10262cb4441840315a22b540b785a4827b2ff409c885501f904e609c83c71ef6381440f8d9503be24845cd8e91152a39943c182ab150a21c45fe81b71ece098c7c38f9b1732187c1db862701f636040888b530012411480c8fa311b238641658b070446284c52b820302cd04e60888b5300560c740ce8a8d133227644ea81ff11b612cc2558b41008a1cea088c02b02ad00fe6018bc90d460ce4309801309ca01941a4803107961b4417c895f0a0d00ae015803f1802044441c88e502c5044601f8c0300120fcc11b89b4805704f400483f3078e300440084e11e2e381440f87f50f063a4401f86a91e56411480c8f7b1f460dac41d8d9509d2122c17480b303be178449086c50c0e0dc4311802b05d20fcc0cc89b50ad6090436f8adb02f100ae6018ff5053e2d4c520831d02223f9409c89b1135e3d9c70c83b715f2189c54288cf075a2a544d389531f0e3e6c46c81611ffe192c2ac9011077a00ac341417980be085209ec8011e2e3cac7488e05103e360414d89210f0630040d1813d1c3213bc54283ad152a269c1e38f7b09c22dec3138a411fca002433e83f3007e411480c8fa30eca2f5c4678f67171e1b9c4a98f871f3623640b087d71fd20ed41018a911e6a3c7c260819710aa240c11689c30f9e061c29481ea827b0f1c7bd8c01100213847958e911e2e381440f87f51b020a6c490860706e2188c07d8d950c9e0eb454a89a7161a189c004803f080202cc17481a314823f941f9823f0f061aa482290191f4605e44678f1f1e6a2a4450b8f870d7223640b087d71fd20ed4101819d09d2262c09e85e100b23fd4138855c834700241f9803f0cde300a0c8c85d107e23120bcce911c3207da0bbc0b305d21aa41ea83db0306090446a855682cf0ed47f282a31fd21f5a082c3230be6010c5c7810482c71f7421e41058986041209cc765149604e40ce84070472215424582e9054a0f540d5805914d504f6274898b00be203a07ec8c5107e04e205dc309127a06b2055c5011336061c33e870b0156203201fcbfd10aa00fc472886e807f381440f8783180200fc18e8fa317fa21547958009208a40647bd8e911c32083c3bb83c712422e6c54a88011e2e29042708863134e3f945868627119e03f449181391b2a3d9c57c8953150a3e1c4388f9b1e3e236479a80ba81fb207c4908b9b152a3cac78b89a7180213847d18e6517fa3dec6c084ef150a21c478f8f35152223ac7c38f9b11b205843eb8fe9076a080c518876501f904e646289ff108207fa01fcbfd007e215408dc8e510dd03f61f28d95179502c63ab8a86815709240dc40819e56300455b81d8807f3e8c702881f0f06002460186a317fa215427a8f2b1802411480c8f7b0a0200fc1e38383032e23144688d811b2a03ec12f829b036e05b45cb8f350c3e1894313822309c22a444758f871f36386404281fd07ca28c201fcc03001214046008fa31c0a207c3c186a317fa2154795904520323dec0e08e19041e24845cd83c707062d240cb8e910eee187c55b803f1e56002460186a30a020e0c0cb8ab7078e0704420883f1f46300482290191ef60b7404081ff155902067b3826d03b20edc78b8f870c4e138409e403f807e3cac702881f041e24845cd800918061a8c28083831692065c55b87770c3e3a441e38e19108220fc7d1878317fa13d47328c01208a40647bd876503fe36542998d81034a06dc07d828117a63cd43138a171f0e3e6c0428a3110020f9201fcf6703b20edc7c386271f3602141018b21034a15cc600824d007d01f60558467110900b613a8619164500260b18aa900fa00b404087f310c22b7c09c800902ce314411681bb01fa239447480b100fa20640b140b191e22c94591811b1666186406886a90cfa0d7c0bb80b111e200ec39d40b1835606340c1820d0162076a0b3c02d01021fcc0b1800900fa04e455488610dca23c459288370236244459e8b3301a21aa433e835f02ee1e020b1c02d0bf202020a0c5f10bda15142a18b4280fb210441f802d01021fcc430834b023628cc51a8a77149e17e455487150db20342016c02d00fa02046008b531552068c58286a9016604444ac8a3482230c3417b84e9157900b6600802d1806020403e811113d21e6453a850116ea1bec4ac8b24827b3e6c78f80851e6a04de5488202805b00b443088e510dd00b60168861026e27ac4f684b3118904de43a802d827a27b46008c03010200b406680cf0e062dd411f816305bd00b609e89eb13da12cc0408c030d620fdc0a682e900fa) (q (ReplayFast.packedGroup 6 0xeb454a8f2b156e2ae407687f50c0e0dc4270862317a603bc7d188d90596291c51a89d913aa06745398a67080e1cbc7fa8c0302d203f405584b31fca23a429a8161091e1904017408980120de403f85090e560dcc5cf407f820a002403f808907e606fc5ed85e5190e3e8c07d8d950f0638147bd80b3080e036c52980bb0f9a148c515871106460c0421c85c4820b002403f808907e606fc5ed8c8710aa3e8c07d8d950f0638147bd80b301b602ec2618acf00b2099a05dc3c71ece3cac60084e1103e077c490885501660eb43fa86071d222a541328623076e189c1f98c871fea411478b89a712a63e1c7cd88d905963c7c55c8203076a0a8c7ff864b0ce2249c15688c51c321a2c6c080bb07c9036e7488af110e102262f281bf07e619f45c78b930d921b3c032837909ca142c16281a702fa07a4373821f04361b1425f8c0d0152022206cc6df089102ee5838af11cc902ce0ef8a851c322be203fc07f07ee2ab203fca470012175c2e481bf17b61b2436788551f4603ec6ca8ff518061e0c7028e911ef601fc523840680ff01fc066872f155a28dc70c89d913aa12cc2c088c50a6a2b744ba85c311d23604482822f152a07dc05d84e102d2299c7f2848f0166175c2e486c90d9e321c0df80651196223405486c508d60c5406d832d0af618cc22e40b39e562adc5bd8627119e18e4017407f8012300c2e485d7094e02cc0b4807e805f38646ca87831c0a03ec6c081f7208a3dec01781a51cca2c1c0db80ed11b205847ff901108f240347fd8fe9076a28c440083e4817730040598065165101fe2eb84a70bca321c33e83fd0b8e19f43d5832100fe15541e781a701b2190c20540b3837e2f6c2f28c0103ca0ccc032832d07861b1416281e902fa1f12055c7ff0de22832050cb850e4500fe05d8c00805f0bc401f8893112e00ba01fcbfd0d5202cc4be83f304aa0ba40df867d0bca271c4d2815300b2017c1a086df018605da017c6a9016625f419f83f304aa1b5c01f81bf0cfa271c4d2828f0d92054c43e802f00be18640c186df127611b201fc3f313361232015c1a708a205d40b94009805600fc00485f917f90026004885511ca21ba01fc837001300fc015810507e61aa403e85f90cfa2e3c36280091532295c40c87d1038226fc3b581ab05ca0bac0a0891080133a44702881f041e04844048a95005600fc3f98009020a048c56283f30cfa2e3c7d185f91c321aa403e83c71ece1e0c82290191ef63f94050802b020a00fc3f983f30cfa2e3c491836d015502866c084ef0982187c1db8627119e02840e088f704ba0bc4483890116822cf4089823f031a060c56081da8227123c0d5805d022617347c382248143381440f820f12421e0c70c84ef150a0eb454a83f30d5201f433e8b8f0d8a3e8c1e38f7b02263e1c7cd88d90142401c24882710a7a09d458884cf0c2e2192091ca69148628da089c23f07e63d9c34c8f170e22044a090c02b007e1fcc08283f30cfa2e3c354807d10aa240c11682e30f0224443fe85ed0be20b94175829313cd02ae354806505d2106c3ac84010f76064a050cfe50142184c13a80aa81db3dec0764105820a2ab44ec89d5096614ec3f3819c820b00ac01f87f280e72a8c21d403f97fa00fc48188550daa00ac0398c030d4614045958bd90c26071c19c83f30cfa2c8416e8b110f0220c41a084e90ced03d6297852910d103b635c80ed1f0d03be7bd83c70c4d03b647584ed142d038e42088f4815719f430983390d461404405846913a50226090869515d901ce01f8bfd1246215459088d111d220fc4208bfd007e240c42a82e3045a00ac032807307e619f45c780ab0d8a1e040448713025a033c06680e3044e1d7a044c26d07e619f45c78089024604cc35b804505ce0bbc1f9867d171e1394362878103061b8c2de85ed0be22e240fa8aed064a1a54498897307c61ef427e40ab97fa119c06588ad07661f7c33b408989ca01940a186c50f021c4c19d8183044e022401a86190b7a295c596851d0806153c0d8407397fa240c23781ff0fb2100c5e78a770fbe1c542bf403f815600fc1f9802b0be601cc01884c30e22247456d89110a4502ae01f83c71ef63d9c78b8e05103e36540ef892117363a4454a878301560aac54288710d323e1c7cd81051e5a3c7c79a8b99143e0edc313800907e600ac2729045203203b4055803f00120f1c7bd8f671e2e381440f8d9503be24845cd8e91152a1e0c1558a8510e21a647c38f9b01f636040828f2d134e2e6450f83b70c4e00ac0328bfd10aa399482290191c322c1c34d820305660b2c077881903823e8c1da844105b63fd2077c3c7208a3dec3f48fa281db300c19c86a3125214042d48fa3074e04dc04240ab807e19f45fe885511ce0fcc01588c50f8e2a7c17884e500ca2e3c07a80ef0dce0b142d0878501ca213c06780ed0f020c6c0c5403f97fa215407e8e05103e36540ef8e91173224845cd8a95020a287c796878305562a144388ab710023c5c78f8bd3007e03ec6c0802b09ca2ff47328009208a40647bd8fa31c322c1c34d816b1f0e18ac35c88d9059624247f281610fae3fa41da8a3114360a5c0ac83bd0bfe3fd41f980aa80970f4c574403f820a300c01584e500ca184c19c83c1001200fc7d186a300263fdc7968e05103e36540ef892117363a4454a87830556) (ReplayFast.packedGroup 6 0x3e209ec5e5176504e62048688826f0484252407d8d9201f2099c6bf0101048614d864e8237024423a40f59d222ff47328e19160d036660186130e59032e19080f4815f212444a40a786362b6a042c183137a164c2a781a680cf0c6c36f404f851a2912025c3b70c5100ae46f88e90ed1002e2ee8c00800b00140048067037e001417480090016100404287010ffa0de429288cb0a5a1f1422882f3064e06ac17f809900560e643c48396805723e4573860b037e291c529802b0bb61b3c364804b009d0216004800b073230043c4839680cf019c3778c03103220fc4208ba30fe5019e1748c0114da1e245208aaf1806100430c81991616252402f86d1005e019c41f88410209019e24384ab12b62b9a025c4d70862030c0f2402b83c20774084400b837e001417482d10012300c0cc86ef039218143f68345180208840338a6d022e1e2406586a50a26245444d879d09f600bc19f8a33036a029c18480d906a60fdc40d8b57057615c400588930a75002e01582a1018619f40364005800a0024032804b0242002400589cd1559002e7b38009009623e46c084a90f0638647108a4512422e6c5fe88550c36411400580fb000a39947488777152a287c1db80af1c0a13bc542887101823654583811b1ece406479686bf1f46300c3098085098e2b9a090cb3917fa21541688a5710320e6454c8619169a2d4442084b3036629941bd411b84463c5a060cb7713ca04845bb40859ece3cb434d8f6f1f12127431680850d1e286c14b8278815f2394437404b8012012c1cc8ae7148e294c5fe885504120fcc16c80b2809b0bc4465404b801600144fd8c0304e6004c27283f30d46295419c8341015e117a018c9030e19002e004878900160e641cb400b80121e843c4800500162abc59c89870182046c5fe8855000a300c309806500621d24025801309ca10a43518339153a01340d0411b85b20274340810b008a0fcc30440c194da131c51b40318086002414380310f42272c0dd82df15ba0bd2005cc0304e62ff40df80050c26215400585d70b7e0304413821d00760bc4426858281830194601860309ca1a8c19c8a9d07de02a442b400b8012001413b8c030a260de428d82fa800b00246008789000a0e641cb400581f6002460087a10f0638645fe8277208a045c3c484e110aa0b447d1800b180600140048c0117fa045c42a81bf0c0a09cc2eb85bf0f56030408d8499043a00ec17882e303cd046e3408bc506360cba005d019155e2d3c5ab811b1c0a04dc748800a80f300d45b4400b9b0212a47108a4512422e6c2778a85007e3d9c7328e6f17fa13d46ca8663092e0204795800b0c1a099431183b7034a04cc03c41378f1229b45fe885516ee048c3c9890313c21c6425985a311fe0dfa099cd81160e280a089c0fd11a1030642a88e510721602002c00918021e8400285dd1d221e0c70c800918021e846c084a91c42291400280c1022638142778a85203203ec4908b9b17fa09dc82281171ece1e242708f2b10aa39947d18b99152a188c1db813318021e8411141339e2e01fc4388f1f15723dbc7c4849d0c5a02143478b01160e36545bb812193c212cc468411390721c1451140c18012300413b8c0307e61a0406041058d7a1d0c0d440ad84220cec0cd82f10fa901e67b7868f1f121274316808480572ff417486a5033206fc3028b590dbe029c0568217005601e207eca71107e210435e8a3281df1fc40c886bc8197300458f80ca81db002447c40cb8b0e2504259403f97fa399427a8ba4805f30042ba8577067e24ca004c02f10a600bc43080cb007e00242da85e5000e142411f83f3089209044fe8c0101d602cc49386e481d7294c1ad40cb8196074401740cb807e002405d802f13ae291c51a40bb847e100405d403f805e074401f407f9e2e300479584e115e500fe01f8a2d001201fc0df85130c0a201c16c82510492032c3628a97016d038e0d583310acd01fe0048007005d00fe03f8bfd005e218401f89030b760024493407f805e2ff42308c02807f00bc0e883f301c600bc4308bfd0012300c5da807f16ea17940df867d171e2e4c6018bdb124e2ebc56e8b1101661e041a08a53036a02a433b840708aa13c419f806700ca09641c582610e3600fa03fc0090bca06fc33e8b8f1726142401788610e6e2ec426580b30e8a1e14171805907fa0bc4162807e81c72ff401784611805036e1fd865c805f002406d802f11ca112411c886e81b72ff442a802f11ca21ba044cd951c322be2017c02f01120e5206cc9b1135e2ba42cf40bb85d201fa059c1bf16221d12044c0090bae1eac0178881178901f62f38584805f02241f9867d171e00240df8bdb005e02cc004808907e619f45c781bf0c16142c05d86a901b201f403186c5080902ee017800901122ff442a892711a102ce600835b14a61e143c080ab17fa112449385d88157215448182e2811300240448bfd0a12291c03d8a34811300bc523885511a2038c194407f87e606fc2f28bdb0cfa2e3c5c9817106360cbc588821d0fee03ac072402f801200bc5fe89a1005e2ff400485d70f5614245a3402f805e0024284807f15a617946018927011221646008b5b09750226004850900fe2b4c0df808b04762e32017c8011e2e1e0c42a80090a1238146ca80b3011230041f980db1e3e3a4440f81df1242)))) (q (q (ReplayFast.packedGroup 6 0x2b643f7402180ce0022001c12f001200840df83f300062b9c00c8a530e89000e010812f037e02040028bdb000619f41f980850e0206aa010c009004229c433e83f30056119c33b402b800a04bc004802f0cfa008404083f3010a000c03282e908022ddc57389e513c212cc12e8969005600245738b7713c22794259825d12d22d0433e88f715b61f8c18d84ab0a9a2e8c4d184030b5e18640e6402b8ffa1e04372853b13461f8c255402180061fcc040400397fa000c42a80090225000e044812f010200142f28379005e000c5fe88550012278c33e8aa90f6620a403e8021170e2e0401584cb11f20dcc037801903422d3406682df009a05f433083550a2e1434581838e811300bc0018bfd10aa00244f18aa90f661c545c38b8100df2ff442a800914661cbc18140698012278c42a87b317022e1c5548715038223dc47f890501a20c0c5e64003825e020400280030bca0de403480218cfa008404283fd05e501a609780810006002447c8bfd10aa01f433e8ae714a600ac00c81a1019a0fcc026c0990bca06fc032806f06fa0c6c034848308fa1f140be81e9121e13ac177888c805706fc5ed87810d8a013417140038056020433e8003001204bc002808115ce00ac5fe867d00ca00bc5e08855030608644888b4104ba20fc42086bd146613a40448791013e02b405788ad07e6294c215817b0a6e1584103895c8007000c00e8321065d000e1f9812f00122ff417f8ae7149e290c032802f17822154059883f10821af451984e90006294c3c2400383561e04362800305ba0b8c45782f1016a0fac057830b127e1d02059c12f17fa294c33e885515ba2c443da408992222d0412e884108060222057c59d0766066c055c2f114bd00ae7b3812f1c0a207c6ca81df12422e6c07d80050102002447c8d81024200fc7328bfd09ea05ac1328e9110e2187c1db802f0f0603d479082630cfa06f40dd82f3010a070412e8b33167a2d0407c8fa3203201945e088551fca23dc57389750b022414521896b0056123c3a98a130c523dbc4678a6111b205840af825702ae128c80889c91fea184c21386f905fe02d42c8408992222d045968bd50c32054c5b98834810b0c840574081805e002404087cb1802251c5368b530af227a43c4840301fa25645974081825e00bc00480810176019a040c12f005e00245fe885500ce30043c4894714da2d4c2bc800b1466039c1f989e114a612cc56e80b280cf30044a38a6d16a615e4005806718021e245a988a114da210425986bd08061284517406784ba2564073402f9806140401780670a4e2ff2033c00901022154060402f801200bc4f1808118021e62017c0ed1806019c0408085180208740048a71025204b457483eb136208b447b8bfd0fc600ba042c067180202045eb821d00360014601894f0cfa0bfc02c899f100a02ac0498bfd01ca0ba41f54067980202045eb80050cfa00245388c03010a186404480cf14661e241f989e1096614ec09e890309fe019c5fe408998063004002867d010a18640408bd700122ad409e883f10822e8a042c08117ae00245388c03000a0214094812d14661e244f08b0b09660664370853a810b06540d0818c8103300c2808085043a049c0328c030c260204430808911ce03ba044c085025e049c0448008810b049c60186130109068600f8aaa832b2ad462381d303ae1ab408584690126153c56d418d9016008c05b412780123004536808113c628ca077c7c7108d039656d81d3039e0752040c12f0102002447c80890102300c309808481132ba41f083dd028e08740328c030c2619f424483f30026139419c808905be2b9c18d8a53099e039422381fb0b2102260a38c0312ae04ec16a82e105de1a4c14440859806071c351895f09ca0ce454e80a908d102066018081047221545fe83f313690206600808118060024536808514a628da042c12f037e17946008009010a1e245368089007608742d84089800a06fc2f2807d0c0a19f40048a3309fe2ad41fb89e1013201bc06680cf09660df418d81a712ea120c23e819504b62de4093869d0d9e0a52042c8c5108203ba040cfa31ece04bc702881f1b2a077c490878301122a141d681671d222a541328179076e4064600800518060ddc7fb8fe500121e840d281ad07ee26d40cb8081010a130c78b8f1f0341021660080090f1200147b3812f1d22381404487831b2a077c542881f12420eb454a816704ca05e41db8fe51fee300c1bb90191f461e840d281ad13c212cc1fb8a6d010a285457489b1140e15e2042c401000a08fc33e8c03010a033c16f8067063606320d6cc0114da28ca042c94f0cfa021412741a590e206dc04081a195723dbc2584193816a137a097c1d1025e06844e382390325068e3c18b5483432ff442a819391ca21ba0c8c15704ad019e33e89b500ce01ba097c837025d0636601850108d20d1c26c8b410c2904be1f98c03031a26d4472812e831b23945fe885510dd013e3c1804e831719240b083771fe905de7f4817682f33cac60084e10c4505860b0864082ef058480041759f123e720b9cf870c5505ae3fa860c82d3180430641678fea181a0b1c6010c0d057e82285ce82b341142f54157a08a174204fc09f0a9100b6380802c81c7038c60141538b3606a20a1c3a5075102b620280ac828314b428a40f990aa) (q (ReplayFast.packedGroup 6 0xb642f280df030e0ac4035413385b204ca0a5c85112dd05062f2818716fe1d9a09fc51d15f5039660084e11e563c5c7bd89a7078e039209ec09d098626da09cc2f3062d04de545877881bb03743e741238d020fcc2174121980213940f2410d808a010c4ef410781122c5a057c84114dd021e160826a803f007c5fd4083810e020c135401f8006007c05786190c26300c55482d916462cb44868b4103821202011c083004502be436809d05b20604011821900ca21f458581c105e214d2011c003010e1a34135401f813a1a343058023003e006c16c8181037e038413540a3814602ba05cc0bd030215a4043826a816b091c2fb8b1b067a2d52058c03b006a0d0409040af817209aa038c14b097e0452037c15b0f3e124a02ecbff106612ba01fc16b02ce13d47288246806717942ca40299182044c0d3401987e62ed45fd801916e22edc60186b3019e2ec443a85b5131e0274340899b1806022c36882d9055e00fc59a40198052006402e81bf17f500665da8b71176e0b640148c0300322dc443a401987e628b44cf8019105613a44cd8033070d006600c8033049d01764e589d0807f000c05280bd0cbe02c2019c0b704e617ea014cbff16de2dc45db8bb518061acc01483f30cfa2e3c5fd803f0a2a19a405a82ff0066294c51a40338f9e2b3c18d8a87006621d4086402997f62ed45b78b710cfa2edc1f98c0317fe00a460086b3007e14543b0893913361fe419540518d76071201fcc030a021084001809d07e6157c16c8187008e0144135845908ce20b402d84e9007e20ac01a811480a3171c0c382d918061b140288b4100de16f2028cc03164a1ec40e0878f0f01011e33f844c80532ed460180290c262fea014c6b3176a300c19c800300e2011c0148b7100a200ec16c809d16fa21d4084814680a32ed402886b300ba041a048c9cb16222fea014c2d918060fa40c080910c76197c21b86d1005202e401281ec80bb2ed42808c02808f2dc42ea8bb518060ce4057804716e22fec02e83cb0092027416c898f021221d2057c0af17f5024611e809107d218ec05240af8d662ed45db80510026300c04587ab0da20be4057407196de2ffc3608bff176a022c5b78bfb00260504272807118060ce403283cb00a22dc435986030a261f2441c80f3095e06ac17f809d008e263c461810880e32ed4601861317f501465da8c03176e0ce45b886b300060b6409b86610c7a01c4028812308a904de19c8955024713a451940df9366037c4c640f5939203d207cca430f7d03d607a877b01f2055c12b400380062fea076cf831fca03b40ba88cf0245044e1b48112826717940c383590ecd04be5368a47139a28f2096cf7b078e29e2090c3f1034d04667958ab7023100861e38f7b0f0e04cc01040818ea2020427981208253399c5fe83f902d5046660084e101c901367958c0115020462010c0ad14fe23647c182cb102e01347f28020824f143c204831882472364010c177031603bc12b815701e200841bb8ff50ef50466270873c814f1384053404b8e7a29fc0258081023104867b38a7e81f3403407c404b878e012a08cc8cf11b2046208ecbfb1c320472026cabf0c9203bc12b8157009a03c208ec783103904664e4816101ea03c40c8411388120c3a004c2ef0d560022080c4a903462fea07ecbfb174225b2010d013004103e680982d681eb40440ac40f1a0220082077d01902bd03b61db817281cb2c3431340e38c4a189a068ca19142d029e5488f70809f013c053406380c62ffa00cc019034100c60188bfe819719745fd40c1802204e2027c04f108902ee5448178809f013c5fd40b5803e006c601818f06a102ce5dc8bfa815f257c07140ad9ef60f1c3a840a78f0615ba04fcb83168a23ca04ccaa517a9024e03283f30d460ce40a6899b017e02dc1e086c508ca084c52d811d05ce046408040898a3a2a8454c83bb180502162258af70f8102061e38a6080ef2754383406f814e259a034c3390d46162a033cb3f096d018e4768839113901361bb88be807f069c1fa84568007000c5ff402f87a61c22016cb3f13e627dc25c402b831e164c2c54021a032128a004c4e70ea9000e0018009139a2ab2002c67d0869000e0018509001219f40108a71000a0fcc2338676800b00240108005005e19f4001851d025e00ac1f9803f005a00fc001850f08022b6a016c0cb099e2ddc57389e513c2219c259809311e200b446a8911035e018c0d58ba31346152c36d81890b122bba01fc021001200bc001851d0e2a156c5fe89030f26048c5738a4f0afd00ae28e8c010f960c74582865b12b20f7a010c02f000600ac010850f0a220b7c032813f005e1394010402b805610043f98009005e000c46a81af0a3a30041ef8a6d063a2c1435e8959147d00ae1f98bfd025e000c01580cb001200bc33e84cf025e000c010806510aa143c28882df15ce219c04988d5035e00d401f8add05c603c441f82f10e5204ea01fc6d70e2500ae7b3812f1c0a207c6ca81df12422e6c07d8009000a00bc001850111f23604090803f02ce099428e8e190f0604dc5fe84f51cca198c24b861f076e1c547d18bc11fea144428790191fca07040de8adb00d2174c55880f904ba03d4179871116a23cb459e81b7142604cc3b48f6f0c52298446788d9139219240af825702ae128c808900900ee) (ReplayFast.packedGroup 6 0x20e441f8bfb07e601a45fd80110002047c5298ae7146e13a41a0877480d3300c0348087024612fc2628187171e1e04389826b0586087c4988a5c80d31af457384cb122e007a000c055000200d400182d90d0202740518181017a027c08a861900d2078c5a085b904ba136a000c0010006027434082d9014a08f40c08083017a028c2af82f3034e01cc4e584b317f6297c178807100060b64340809d0106028c0c080bd0ac20b24052823704720ecc0b784cb010e10ba038cc030c2601c2039c681022a1864038825d10322fec5a0883703b501c660183350ac501a60018681013a0b6405e80a30302027c08a8619010620dc28a8c030a3a01a2000c003013a1a0416c80a5030202f4051855f00022a1c01a809f00e608ac16f807101560b6404180a3030202f42b082c705822d042f685b904ba3034095869d180502ae0f1896306a9027e4e5883903d90156001868105b202740748055000204d405180a5030202ac54389cb1072027a09ac09d026a000c321876c826b0d0403e8122825313a451b40e980061a0416c809d108202ac06986430ed9034e001876d0006157c0d782f30d022a1c0698a5315ce28dc27488e3065d034e340809d068210ba055c0a50ca2190c095405580061a0416c809d0252015407480ab014602f404180a503021944321877902561df452489cb03d902ae094800300fa190c3b6407d80061a045298ae7065e28dc27484cb07ee0b6404e80d3035611640c3826a80ab04a45298ae70252130c52980030d020b6404e83f3026a1944321823700fa130c52988c700061a0416c809d167202640d484cb146e2fec0b784e900aa028c05e80830c4220543be83b3139602aa03ec187171e09ac52e81ab014602f404185550ef21df4192825d12de272c03e413580061db203cc2d906360c840d38079035504ae05e80830ef209743be405587e61a0416c832f064a034c23b896f0356129c02a8b210f721ada077c1f301dd04a65fd811f07fe0c6c3e7411f80060b6404e855f05be023401a8443037a018c09186d70f1a0d02046c55f05e602340d340b3921603ba054c0b31805021e08f812918f208f40b2808711aa02a2094c83705b200d40948011001a2b6c5fd4087847a021c0958adb17f504ae0438a87006a20dc16c81298b2a0f9c43b4087887e191c00183f3047a1a0416c809d00221b740628129013a1a0441184c51f4611147bd86a31fea1a7c0018e51106e381440f8247032e3c5c232846708c63a4416c83c71ece290440c8bfb1e5a272c10786c702da03c41e880210f02061c04388b882532b342aa8b41017a09740488340824b000c3b6411f80061db208dc0030ed9045609b8b26803329b41348a3707e6294c340809d0031040e59f814a819b2c944df8b2c8193010c16c8017013a130c2af8aa6812b273c507408d847a023406680950d02006406440178022005c09c405d85be0172025c0070095024641c8090815b14240038b46809f013c5fd4081810202b201fc03f025103c62fb8a89177d03be31c80ef01e2040c12b410f9c32000c48f410b9c32000c728824a8207001c0ab40f5800e03d2076c00701d90086003802081df001c07740f9800e0e02075c00707750376003870a816f001c1ca40b3800e0522058c00716b902a60038390811f001c333407d90962462020c2d91806164c0818219083e030c0208adb0ee5019e60186a317b101760d3808f0235008e0528b14803f0b7c572400797fe01f432f867f000e2fec00f89ed16ea27ac03384b313a2061c478854d0e760c6c054401f800e01f4001823717fa2fec16c823b0c9a198432f85b5013a19fc265805d06fa006454382df0162027400f80bd004630043bc862f1806159430a803507cd02c617f8035022902a601a8a86813f00d40f6407d80061db202ec40906361f3a029c03b0e750106023851b034d003e00784bc80330374217400989960aba003c003000e0024045855f0f89001e0048bfb000e147c1b9872a80132fec0df8bfb0b6a1a041f9805d0626300400380530d46181400482d900fa0bfc00c809d008216d434083f300ba0c4c600800700a6144c351880705b201f417f83370476006404e808b013e04ac092827712f9010613b83f101660d0410984c50081027e08786b7069e02c202ec05d05b201f202ec01900a6001c289880718020174263834f04760b7c5168bc505fe0b6401a86b680fb014c5fd818f0c0a000c04e8681014621f202ec053178a001c289880704760b7c00c844280a7014c2da8bff180630041f980170dfa022c18d87cf099627b436983971719014e6008bfb00060fcc34080530b6a0fcc3408b8e80a7014c02e84c701d602a42338407146e129c1a682df0c9a108a02ecbff180630045fd86d30b8d014e00c8003013a022c16c855f1566042a00ccbfb029a2ff460085b50006022c1f9868117fe21b40df89dd07da103c528805d09d2104c2af8b8d00320c4c02983f30c0a266c41080b680a70e5c601401997fe001c0a68bfd10da2fec0df8c0100ba000c045855f171a027c03e887516ea0fb427480f9126a0f344ee88a307e6006416f81a7094e06bc1a580530d460d941cf8c0280a704d4302800904e6047c238805305e2064c43e413598060e7c09a41538cfe142400781c30265053611b844880d7000c33f82370a12))) (q (ReplayFast.packedGroup 6 0x255406a89f70eb9009e0008009000e010428083390d46184c0158a47077e1d9409789b108161d6c011875d167e20dc192881512e2004c21080c1008a069c16f82ff046607ec2d040258e421cfa00dc1110001003e00089d91559003600081af001a26ac0aa8b6a801b009401381af000e140419c86a30c2600ac00480010286003401180691775003600380010012010425385010d46291c3ae8837124a036446387f705e21c32004c6a3000e0ce40018501024e002416c800d047a08ec543834909ca003c0308bfb0c2600ac176400d87e60372004c2d9000e049c00483f301b900265ff8acb04722a1c1ec80370d99001e0008a4718022ffc0038acb00122ce449780990ee22fec537819d12fe18d2004c01b000e14040a28bff106e00240068bfa8037008c5fd400d949a0e4c574400780063944600800117fe1d946ca8ba1048e058c08b8f7b148e3cac7d183771e2e001c70288370e4e01bc0218ff717f638647f2801b014203f411b816d00623a4423f85f71cca09946c083c70019001e5ff8c010002001c59c8bbb013206744bf80af0ee1001e6008f2b1e2e000c728800117fe1d946ca8ba1048e058c0ef85f70c3a03ec08b8f7b1f460ddc7f28bfb0046028400d8837006211fc5a48ff71d22360408e800680870d9c59f8001177625fc0ce4007878e001a006c0db1376001a004cf2b1802000c7288fa300023fdc28083771fca13843518473022e3dec5ff8e910eca20e400d8d9517f638640858239046e0284210800d01fa0f6473282cd0bee02ec3988d81050a036c55b81191376233c00480ee800f218c4a2878701a2038c0034041948e04a201fc51b0006011c01f81bf0622071429687a6807f2ffc0118001030e2ce430982d9021a1b2c29c890909b5008e00182d9030e19fc28d80470046025c416826b00ea016c01f83f7007627342db84e9033900fe16c8875146a131c44f8a7b0211008e33f8501004200045238023146900ee02880008047000c400867f0a0200840008023008e2ffc16c83f7139a27544ec84b30cf61a8c06e8067008208e40d5878115b60cdc2d98581013a10644fb89ef055d008e5a0877900a611a2010c1bf0265007660083e5014e04b200dc3f301b9005e41b8017119a300200cc151026229ba00bc06b17f5002e39e808080133cac0268a810101001e46780b280032ffc748800305b2000404e83f3052e0074340855f1ca23e8c5fd8e19021e006404e8001002e001c65d88f90011001e001809d0002005c274814701923c5c5fd8ae900b2002c5fe821d0216386474882971ca23e8c7b38f7b078e006c41b881914ae290410789cb0c3222f408d8c0101e217dc24c887d001a2d241f083d105de0b9c0108ff50afa1a8c0038bfb01263002003c38d000e19e200dc00100060b6401d809d07e6007400d855f0046300c3518003011600045fd8ae907e6157c529803f1e5a3cac1d580bf0f561054549403f9fee0f1c7bd8e91021e000c000814701923c5c1b88bfb15d2002c7328bfd1672042c70c82971ca23e8c7b3862307a200fc031820f0bee1cc454a80211326056c3cf8084807f3fdc60180030002051c0648f17052e007416c809d0abe39447d18f671b02204425482df016a146454a80eb001a0082011c7cf0636007a00ccfe5008e1db448d818701221b0c11c8bfd1cca234435a8f17001a36541b8814700b2005c5d084e9016a2d2409d8863128a0b7c067831b159a25345a088bd04ba1e1c00c401790762f0c51b400b96720fcc340823700162cb40668a151801002e28e8a990151000600186810002246c5fe400197fe000c3408e511f463d9c0008c011e56138400b876d12363994748804307e6000c34080171236399447c8d81095200fc728824700023004536876d1d22061c7f284e11e5602747d186c31e2e0dc4311802316822cfc2168197059a1e1c58d8b49134e00643a6800b12b2039a011c4e100061db474886811236399447c8d81095200fc1b886231ca2091c3c48fa31c32003408087870bee2d244d3801904ba2d4c01140439ef60fcc5c78825059a3c5c0b483710c4600c43c38a7f025a03b403f8a9502162c6a018ce190019008e51784b280333d9c6018ff706ee012a00bc0011802000c34082d9013a2ce404c8a4107e6013c00b8789155e041430c81af15ce00645298867113e023406180230c8602e406940178002300459c83f317f6290460180030d020b6404e855f0d4601c41e38f7b0002300459c83f3021e042c70c8bfb14823fdc2708f2b00063e8c7b38237047a3a4473280310d020b6404e80430986005c33a87cf15b6028c0c0839b03dd00c678b800d06e2188c1e88021152a00c45b3407184de029404789b90112041c33a83410a3204fc19287b1113e272c145847712fe28b407082df10762da2027c0011802290405b8c0280632c6c08087251b01003674882390006065c018883907b236546c080fb07f6013a000c003001a0004340832f00ab157c023875e801b000416c809d001a004401a80550682048c25f84c50996067c28a8bfb15b601c434a869f121e1c4a038c001013a0d0403e812280d32d0439d4055800601540d788c7002200340008681013a157c1a0832f0246049446886b517f605c406780ff00f1015601a8011035e000402a80030d020b6404e855f1396) (q (ReplayFast.packedGroup 5 0x2944002400b85b220b40844009801200145298007000217942848321141e03dc3fd4009800e00042f2818717f606fc36281ef05b10016003800117f606fc0198009030e2ffc2f282d9143a0ac400288cd18062ef451b40098006061c003876d000217945fd82d90562027433f826b0abe011c0df85091802182c4fe852d0caa035c3d780e100aa01b2003c00517f600244008a4717fe001c0df8033008a1a5a004cbff000e14240048bfb148e002c03d80ad1476033c290400b97fe00140058a4717fa24bc41c81031139002e5ff800717f6015c600800500162334601400b97f628ac0458028801300240038bfe801300243b28c0080132ffc5fd8005037e015c0198801008a291c34b400597f600240018005008e142416c81530076291c4c681c50186031406381870cfe008404b826b00ea016c0908117080e116a004c00717fd00165ff80070006004c002800d1802045c07c8e6517fa3dec2708f2b148e3c5c74885090cfe3f947288fa31c32043c1b88623001e2a544d380e5119e00240068005002600445ff400998063fdc1bb86390eca365407e80150f0e002c23f872711b2360403780f507f6032c004401597fe001c0018013000a003460080f91cca39443988bfd148e3a44284899300de057406f82a8801f042c5fd8141001d00466008a4710722d4c4398019146a00b4201400d97fe001c009805717f500165ff80070a12027433f85e3098600e4191800506c600bc4db400597fe001c284882f02fe0c8c2f185510cfe00e4261809d05b20014008836f006e0e8c079801e800b2ffc0038509105e05fc19185e30aa219fc01c84c3013a0b64179800501ee003400a805c801b130c04e8bff000e1424417817f00260c8c33f80390bc60b640d38301022604f4601803d0e120124006810880272ffc1f9867f171e005c11b8bfd047608f411c80010026328c35a88d117f6006c17f86bb02e1006e5fd85090006027416c867f030a02f4183854f00be2a1a00bc0030ed9004e00980030ed9004e11c886e801f2c6c4fd82cc801b2ffc00b80190a6601dc5fe4007800e300c000800d029e05540ff8a47146900360078bfb000612cc12e8b3f167201a401a8b41008e0154566400993760072003cbfb000e14045ff8009107200fa004cbff000e01940008a470cfe14040068001000e0ce4020861300120f04280803f0002291c1b38997146d00365fe89db0161002601380070a02003400482f9002620dc01f40098012000400380410a020ce435186130056291c0188ae712aa035400d8025004500c600784870d46140400480070672184c0158023000201045238aad15ce) (ReplayFast.packedGroup 1 0x2803507e6001c00085e50006061c284867f17f6027416c82b100aa133c04a826a800b000c0c3867f000a294c004809b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800240000004000040000000008002004a0000004202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800240000004000040000000008002004a0000004202000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800240000004000040000000008002004a0000004202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 58, 85, 87, 90, 101, 115, 154, 174, 202, 205, 219, 235, 250] 0x40008000800240000004000040000000008002004a0000004202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
