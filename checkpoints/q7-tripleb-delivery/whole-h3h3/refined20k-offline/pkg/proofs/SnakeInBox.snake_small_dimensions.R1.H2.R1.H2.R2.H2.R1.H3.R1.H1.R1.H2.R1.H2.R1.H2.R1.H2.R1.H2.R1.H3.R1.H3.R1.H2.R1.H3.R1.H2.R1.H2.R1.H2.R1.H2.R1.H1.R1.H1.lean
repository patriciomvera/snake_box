import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15787e)) (leaf 0x1e22c457831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043e871) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0xd618c2582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c32863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16629c51883) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x19e31c61847)) (.fork (leaf 0x1d21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a839) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1141b3)) (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23a472869)) (.fork (leaf 0x115195) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21dc33857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61d439853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ba2744681d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021f43d875) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b9)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b819) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846e8a1)) (.fork (leaf 0x14622c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ea1d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e2444788b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c43786d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114a27)) (.fork (leaf 0x1422744a81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x20230440841)) (.fork (leaf 0x1de2fc578a7) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da39471865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10d197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33857) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45288d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16228448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7506a)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61b43584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4b88f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3785f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18ff1862e)) (leaf 0x1e22c456891)) (.fork (leaf 0xc21642b819) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x116a2b)) (.fork (leaf 0x20220438861) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045e8b1)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2c45782f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c23827) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19431845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a224447889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1b43584b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021f43a83d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x63e)) (leaf 0x1e62ec59893)) (.fork (leaf 0x104159) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f899) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0x130830))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1021c434831) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(finish h)⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842e821) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x1141a1) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1b432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c53867)) (.fork (leaf 0x12e25449883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a452889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3446684d)) (.fork (leaf 0xf61bc3584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043f879) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c457891) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18bf102ae)) (leaf 0x1622b454831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c658c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x118a2f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2644a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x101147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1662ac51883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1101d9)) (.fork (leaf 0x1021e434839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c45788f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722d459835)) (.fork (leaf 0xc217c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x104131) (leaf 0x1e639471863)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f4588ad) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61cc35863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d83d) (leaf 0x134838))) (.fork (.fork (leaf 0x101153) (leaf 0x20238440861)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bd)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642b819) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846c8a1)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1a433827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2644a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d432835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c437851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422744681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe15c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842f851) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3584f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x340380600a113826048020) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3946686d)) (.fork (leaf 0x114197) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a22c448889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1722a453889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc35863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b5)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642b849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8d9)) (.fork (leaf 0x20220430841) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc34867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1722d41c835)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2d452835)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239471865)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10c145) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122814))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c45682d) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xea1b434865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16224446889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x72064)) (.fork (leaf 0x1131a7) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56891) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xc21742681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0x15224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4c821) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c64869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc39857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2b45588d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc3a873) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a432849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2544681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842c821) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629451883) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1131ed)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca19422825) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722c454889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac2582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043f861) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457891) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1578fe)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043e841) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c629c51883) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644a889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021e434859) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1161b3)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c48821) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c23827) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2c45688d) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c71867)) (.fork (leaf 0x12223c46889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x87)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19e334658c3)) (.fork (leaf 0x104169) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43d85d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bb)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619431823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e470881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d454839)) (.fork (leaf 0x1021842f859) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea39471865)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227448821) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394668ad)) (.fork (leaf 0x110197) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219422825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c53867)) (.fork (leaf 0x1a228448889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61dc39853) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x79072)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3346584d)) (.fork (leaf 0xf61b43582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2844f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b3)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21842c857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023846f8dd)) (.fork (leaf 0x20220438841) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1a233c6584f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11318d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1151c7)) (.fork (leaf 0xf21a433829) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2bc558a7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17a2e45a835)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d2394718c5)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0x129822))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844e899) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b44682d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c69893)) (.fork (leaf 0xf61dc39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5d03a)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0xde1b43582b) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619268))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x105159) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f899) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2b45582d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20238460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x102a03) (leaf 0x10d613424))) (.fork (.fork (leaf 0x104151) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x13a2344580d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14e29451883) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0x123816))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x16625449883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a23344684d)) (.fork (leaf 0xf61bc3582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043f871) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457831) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18c7112ae)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642b849) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2022043c861) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de344678cb)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045f8bd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xce19431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x109147) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c62cc51883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21c434867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722844c889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021e42c839) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16a2cc52895)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f821) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce1bc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c45682d) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xd219431845) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19e3346588b)) (.fork (leaf 0xf61bc3686b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43a86d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bf)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x202384688a1)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a631c61883)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a473867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469893)) (.fork (leaf 0x1021c436851) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b232462889)) (.fork (leaf 0xf21a432849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2f45089d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842e859) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2744688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10ea1b)) (.fork (leaf 0x10e1a1) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3945686d)) (.fork (leaf 0x117197) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c63867)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61ec39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac3182b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f87d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc54831) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b7)) (leaf 0x1762d459893)) (.fork (leaf 0x1b21642b849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3646b857)) (.fork (leaf 0xea1cc32835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c61ac32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469893)) (.fork (leaf 0x108a0f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da394718c5)) (.fork (leaf 0x1962ac45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1181f7)) (.fork (leaf 0x1822844e891) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xda1a432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a224446889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xee1cc31853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x73066)) (.fork (leaf 0x1161a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1ac3182b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10f1b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ce39471863)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e31c4784f)) (.fork (leaf 0x1da1b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc33847) (leaf 0x121812))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c54869)) (.fork (leaf 0x114195) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x85)) (.fork (leaf 0x1131a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2744a81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10a17b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4561234))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15629c51883) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b22644b889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a859) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3746a895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22c454889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3746684d)) (.fork (leaf 0xf61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043f841) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc48831) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1edc60587b4896722f449244ad895a2dca13ccde504f2379a256c58f0b050ac61588b6a894712c45ec84b2893f1e643d2832a89370afc2e4417182e21d6c5b6449785722daa246c57f16e511fe220850a86c30d841ae828888ef2db42408489014a12f414a443786ca10da23ac209043a1f72238c929183224b2235c93912660a5a234c6e916c9119e22a84658b5a15ea21dc9ab087510f612b8987087726bc14b44398dda2d9221bc363051110d608f8121052910ce5e6882e884b2c6c2c1441b8b5e15ea20cc57b082f0f7c1ee828887ef099c5df826284af260c12b8986865b252419643ef9292273a1f2c3bb07820a521f1d00920310c3e1878e4887b70c3c72343d9861e39121dac30f1c850ea61878e4085b70b6c6b143a785b635821cdc2db1abd0e6616d8d5c870b0b6c6ad42fd85fa35521c0c2fd1aa50de617e8d5086df0bf46a7436d85fa353217fc2ff1a6d0d9e17f8d3486b70bfc699435985fe34c21abc2ff1a5d0d560058d2686170c2c66a43538616334a1a8c30b19a10d3e1858cce85eb0bd465a4301860232921a6c30119450c0e1818c9685c70c0c64a42df990e0b7c1718c7886970b7c63a434396c20d0a192cb5d0649061e5b0818686470c8c4588b6c8693272c61089ce86772d9c04a842902210cbe1af850e865b27cc4e4432b8fca2ff43f143198eca1f8a18bc7e90ea61ef218ac29b0d1a255c3414313822a2d9a188ce5b118e3972187ce3d000238fa027cb670222013c08b405f8716017c1c9430d96d21ef45fb87ba860b32b434c8cae85ff34ac1508d2c85fb35246a581858ed206145b742ef9a722edc69d42e19aca359c0d9c1b30f122da216dcd57054a356216ccd171a2a33ac5d78cec8017002c6888d0280170c34187830b19ae0c1c664830519720c0465582ff05b60b8417782fd05b2002c80b90151875002e0058c4885b30b6462b42fd85fa3182177c2ef18dd0b861708c7e85b70b6c64742ff85fe3272187ccd919d10c36185830705ea33f467f8ceb19da33646728cd5198e32d46568b9f195d0b7e16f8c630532319216fc2df18cd0c2e66582a319990c1e17a8305196d0bd6183830b05ea0b8c16f8c891916320c63b8c7918e6319c0cb8c6486170c0c64c43078602329a182c30506060bfc64d4305860232a2181cc910006324a180cc9f0536328217fc2db05ea323216dc2e105b631f2170c2ef05c231b2177c2fd05de317a17ec2fd05fe40548098c3885ff002c62342fd85b2315217ac2db05c631ea16dc2e105b631aa170c2ef05c23172177c2ef05ea404c8088c3685eb002c62242ef85b2314a171c2db05be31a216dc2e105b6316a170c2e105c640448078c3485c7002c62142e185b2314216fc2db18b20b7c170900d201630c2170c00b187d0b7e16c8c4c85b70b6c16f900f201a30ca16fc00b18810b6e62782d996c2312a005cb5d187900260048bf500150b260048bf300150afe0048bf100150aae0048bef00150a9e0048be50015001e0048bd1001500160028b8f000d0a960028b8d000d0a8e0028b8b000d000e0028b89000d00060008b8700050a860008b8500050a6e0008b8300050a660008b8100050a5e5b18b5f16f50a565b08b5d16f10a4e5af8b6316ed0a265ae8b6116e909d646f800684b7236c003425791ae001a120c8d5000d08ee3bf8006846b1df4003421f8ef2001a0ffc775000d07f63a3800283f71d0400141f78e7a000a0fac6cb000d07ce364800683df1b1400341ed8d86001a0f2c6c1000d074e35f800683a31a0400141c98cfe000a0d7c67d000506ae33d8002834f19e400141a18ce2001a0cfc66d000d06763338006833718b400141998c56000a0cbc6270005065600386250009064e00386230009064600386210009063e003861f00090636003861d000905e6003861b000905d600186150001058e00186130001057600186110001056e001860f00010566004860d00150556004860b0015054e00486090015054600486050015053e00486030015053600486010015052e00485ff0015052600485fb0015051e2f48008828b179c004411d8bca0022087c5e3001104362f080088217171400441098b860022081c5c1001104062df800881ff156400440fd887a002207dc437001103e61ad800481ef0d5c00240f586aa001206ec3530009036e1a8800481b30d3c00240cb869a0012064c34b0009031e1a48004818b0c5400040c3861e0002060c30b000102fe1838008817b0c1400440ab86020022054c19f0009029e0ce8004814b066400240a3832a0012050c1930009027e0c88004813b063c002409b831a001204cc1530001021e0a68000810b02ac00240838152001203dc0a7000901e6052800480eb028c002407381420012038c09f000901be04e800480d7026c002406981320012033c07500010196035800480c701a4002406180ce001202fc06500090176031800480b70184002405980be001202ac05d0009013e02d800480930164002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1b4e53e8b6e8bd72a145b742c9859217aa077c0ef16c91b463728b648d9f1b9c5b246cd90922daa365c84516d5061e0c281868d93000418d448189022db2363c2a102ad10fe153843e8d8b0a943c046c3853601da074c0e916c903ce0798b6481d703ac5b240ed81da2d92078c0f116c91b0614c8030891312245b64485890a2db2241c48316d9121e2438b6c896b12d45b744b189622dba2adc2ab0ab507860f08b688d7f076c5b4406d800601b20ebc1d716d11af60ee8b6883bf077c5b4450d8a1a2dc2283c50716e1142e2858b708a1314245b8430985421d22003c0070611143e2878b708d77292c5b646b9949a2db235bc7bb16d11ad63de8b688d631edc5b446af949e2db2356c2c9167900260048b448d53212c5b546a7948a2db2089c11316cd04460888b668afb15f45b942b5856a2daa15bc2b716d51a8e14d86828d4321345b5469f908e2daa2fac84316d5130e00485f486b7130c2648b7c86a32db455985930bbd0c0e1ad83511a3e0b646908d031a0e33c466c830286a30d4434f86a106a233641818cf319b60d3c31382e1069a0b8c323834b18e22e5463946a186a233b46788cd906051a7e6758cf119b20c0a34ec2ed05751a6e5b58845181e21220ecc1d916d11a564ee834886d30da41b5828885eb2dbc2db8b6f03060bd2347c9c9183e273a344cd990fe2366a342c44d0511045e08b8b668c630a64473865d0c610c663f483188d03018c14a46478c8e32121a9c3531fb919fe1a98fda86a30d4468642e185c232c2313c627197d19f601f8065071919ee137826d052a0c842f683928cf3025417b825c8cef09345dc82508ceb3ab41e18eae8ce73bf44d88efe8ce30bc421681128cdf0e2c06d838c8cdb1ffc10d82970cd7001414a46699c460bc471046679bea37446ec46659d5a24ec7574663936e2dfa32fc4170aba0fe232dcb6501d62ea40744541959615045b74659867e12d232ac39317260e3a329c53f0a0b14345ed85048ca32544232c46516e519365b68321097a1212325cb6501e62e4c0774649812a16dc12e460396d606c416082b68a9b151c0d4851085e321fc1788b6a895f2dac163856c86ab15ec5b94305836215b217fcb6d0892146c24042fd895e2dba17ac54d0c0505c614c863082df05bc0b88b6885df255c4a9829282372d9c1898ba302350b6e4e68c231391002e177864905b60bf41808d4705fe002c66c82f519c20d5416c8cf480170d5416c830519f2343c0058d288c9306dc6b842ef9b0a360c3248d7305de35d2324c3011a860e041d38367836e35ba180c3670c920d446878301060a33ea324cd2506a2342c6814351860233dc66c830385be3372180c2df05ea338a16fc3510c92192c18083030c8e0b7a325c2e1196519263138cc08c8f32043308c828c7738bc0038e308c5f39a40028e6a8c5b39dc4788e788c572d9c79c842d1e6d14c6298862b16da3eb455b8fae8a632da47d685311f5d18ae7d6851f1f5d0d4e7ec85931fad0c2e7fc82c91ff50c1e800800920050c1617a8ce70616189c1838cc485eb0d4c18282e105e90c163138cc285c332b41828b65010232ba0dbcd65036e35941708b6b0f1e359a0dbcb691ace06dc5b843119cba0c445b783411cb518a603f89dd16c9189e65d80971979189668a8d170e661cb414b46239d4e3aec75e8ead1d5e3a845ef8e988c4318dc372461f852e187615182948c370ce41b4831a8c3318fc3df46178eca1f8226acf8d09aa3e3a263cf8d098e3e3a30acb6d1496305c5264613843a2df2308c3d7079a0a52306c5b70c1a183e2ea808d052918360bd85d88c173bf44df8efe8c13086c0eb460784c6097404f8186865f2dc429e832e8c0b16045b940cb87f2032c1ff4603867e12aa300c7b916d106ce0d9878f16d5164e2c98b728bdb09ac1368271052a0f242f68b7c8bff218c1698b688bfb14542908b7c8bf72df4173826b04c517e65b88525035a141a2fbc6eb16c917ce5b481a916d2059c10181de8be309b40b382508bdf060412e45ed8a2a0f2c1c945e9897a12fc14a45e7816a02dc14445e588c6118414445178a2e148c5be45e3930e305c4c445e187ca0e322efca4716d9176613682648bab0974131809f0ba709bc14a45cf8e5e1cc45bf45cd95222a345458a8f052e1ca43958b7e8b933e345498f8e8b8f10ec1fd85c59376270414b45c384962e74127451f8a3e2dc22e0cb710a1a2f74283416996da12fc0b484868b7f27b44fc8b7e8b7b0cdc20783fa850737941418de68b731a2c37245b38bae2dac42f878510fe211a2d8c8e90525168e7ef85bb1fc115e629e85788b33217c42245919b3e36ca2bfcde504e6379a2bcc33f0771046608c8b668aef2dac3c2884c8aeb2dc422a853d0acd15ce22484ac8ae32dc422a853f0acd15b61598b6a8ad3136c5be45678a0a2dc22b2cfc105563f0a2b1c8e513a1157e7c68f8f153a2a7c14b4559852e22a44c5411596ce2e8408a45579da23b922aacf45054e3d1a2a8cfe30aa1154e22a857a89ef13dc7f6455189ee3faa2a7ca8d15162dfa2a5c4430a5515265418b6e843f2da43dc821f0f6d14e63aa82968a5f20343a4452b96e616b425645298f0a21d43f587e289ff1fac3f78b7e89f73e342608f8e89ef3f9c15f8fe889eb1f6c60587dc89e324d449b8b7e89d7231c5b744e596d2) (ReplayFast.packedGroup 6 0x24923c4cb730b5e0d523c1c5930c091e062fa8c0d0d991dfe5b4852502da1dfc0da81d88eff2da4292816d063e1ddc0ec46398c7205c23bec26d02ee1d223bdc7930f220a4a3bcc7950a0d1dde0d682888eeb2d942e6875b0c7e077235dcb6d16fe153c55686ba8ee70bac15d47718f1a1e2c149476f8c7a05c2222c447088a0a220bfc15f02fe1b1a3b6c15f03461b1a3b5c38d17a60e423b4c26f0ec7023413047618d1a2c64381c8af0e051d7e14b846b117224ba3aeca1b143a0a4a000ca1b00011d6e5478a91052d1a6634c8b648e9b2da4103874b807e076a3a4c265174e099a000c8a500011a162838bc50a1d112e225868485f30b9417c8b7c8e8f0cf4364474596e616bc2bd42dd858e0b74366474388be117414442038406081c14a45d9812601f42ec474196d20b3c0af81d88e7f00dc0de86c08e7b277c4ec89dd16ca1494020838c8e173c347788ed51db91c0e4ec89828e032dac3c288570d511bfe5b587930be916865b784bb0b4212d237ecb6f0b6e060425546fb9ed23e0a1dacf591e5a0ed237ccf031e2d1bde76c8ef28deb3b6477646f39d663b22359c3111d3919b67448e9c8c773a24751462d8c7618b2334cdeb1c01191e6f58e0687af0f5c6ea462f9b82375230fcdc11bb50db61b68db2836f06dc6c845fb9af236422eec1b71b15176e6bc8d8a87530ea43818f0487530ea43808eee87530ea437f8eda87530dbc37e8eca86df0d343348eb4869b0c443178e9e86230c441a6836f0752394a188c3111d150d362ed834d0df638622edc5650df2380a2b2c5310dee37b2298c3d70dea375a1ebc3d70de6370a1ebc36d0c8e36d21c2c58d0b1217ea1b6c357070a36821abc1b706da36320dbc357036e35ea018c00f001a0a64029836100610f361eb893f128e0f3430f452f8fee084c33644e38f22287415087670ea214ba218cb390d650d1e218834687c7177427142258bba08920c4c5dd03110c9e2ed832685bf0b7c38542e385be341c17185651a390d5e16f835707c634221a9c53106a5191632283528e0f14c4383473b8c8a1c1a39ccf8b1f391cde7c48f9c8e6b3e2c7cd47319f123e6a397cf611eed1cb67b08f748e573c8c1ed47299df63c42393cef91e211c9677d8f0e8e473be478747219da23b9a38fced31dc91c767548ebe8e373aac75f47199d563b0238bc39b1d290c3e706830e8e2b383c18747139bc237da388cde31bf11c3e6dd8dcc8017002c6d6470d801636aa385cd0706ad0b7e38582df19bd1c2e66d8cf2860f3fc418343a79fde0c1a1c0cff11fe90d9e7f78ff486030c046ca434b8602364a005c3010016365a181c34b1af90c063858367074e0e0418183011a891c2e1a58d808e130d2c6bf43079fe60c1a27bcfe509ed0d4e7ea83528e0f3f4c1a9467f9fa219fa382cfcf0cfd14c67d585308c8b3ea4298462b9f4a1912313cfa10c4d0f6e79a83da87b33ccc1ec45559e6215543158f3e8aab15547a647039dd61c0676b86ff9d8e1bf675886699d3618be1888e86873739641cd43999cae0e621bcce5506f118b6728836e86230ea4316862f1c9e0c4472f462f8c5e39b2316c62d1cf50c3e70f830e86b338741ac434f9c360d3a31dce1706990ea637d83a90c7638543348e248c7718ec71946fb9bfe1be66f486f79ba61bd66df86f39b62191e6ce83859b120db60db8d7686af346c17141b78aca06dc1c2836d1a7a34641ab41b7836e35a22b2cd0507c7336c67742e198e60b82185cc7105c10c1e1f1830706163ffa183c307200d0f8e1f1856506163ff22b2c307200914c62b28fbf0a623ed22b2c5651f9119163228fbd0a623eca322c5651f8d189e3138fbb0a623ec2313c5651f890f6e1ed862b1e850f6e2aa8f5087b30f643158f4087b315547a743b5876a18ac79e43b58aaa3d2a1cdc39b076a0c4473343b58c5e39d21cdc62d1d050e661cc839b062239921cdc62f1ce50e663168e8086f30de41cc83111cc50e663178e7086f318b473f436f86de0de41888e6086f318bc737436f8c5a39f2187c30f06de19a4716436f8c7638ea1acc3db06b219a471543598c7638e21a7c3d9069e19a4714434f8c7638da1a6c3b5069a19a4713434d8c7638d21a5c34b07360c0c6a08378869706dc6b642e385c60e641b783591a7d0b8e0db8d6a85c30d3c31382e1069a0b8c1a5864688b719140218b64889f116c5b7844f143e2db2378cfb70a823ee2343cf2913be3c9a216c42d16cd17b613785ec88332dcc2d584188cc72dcc2d7841882af0a840dc817d02ad182e77e8eff0c16198a000c00111da22fc44d44af96d606c4257468385361a1c34146178fd2185a03bc29b00fa01da376cb6f0b56196230dc0010c351bae150844702c2055a30ccb690fda1862374c29b015e023c03b460996d200fc30446e78536024c03b45d9853601da2e7c1770bb117365458a8d0b9e173218dc001063e111418d45b98b722d9218bc31716d11b9625084a704b90f865b983e108350ae65b582c30571119e2338b728a0b14145b846e387fe2f6420046e1901e0c5221cc07900d20ff2201c40317460ff20eecb650dce300421c41db96d2076c5d981dc822b045408c46dd908e2daa056c2a30159160e2c18b728af715ec5b944ab89562dba36dc7bf16d11b665248b6c8daf29fc5b746d5857e2cd2002c00511c1))) (q (ReplayFast.packedGroup 6 0x257c4b182928a33070c0068365006e24ca289c123024a0d6c21a40e18a32144a06fc0df01c219bc21a4935856e2eac15849338512179c36047878cba1e1c31b8170925f13345be492d8f0e18c248fcb6513c6190c367491d93ba272a48dc5b70bdd24560af81e28ad33e347c784d50ad120ce6f288331bcd244e28d85e08cf7146c33d4215842a08645be491181221b0a461c0af01620a22260c4c109ba2dbc14a8a9d1185243620e8b7c8cfb19bc33e829492173c2c7cb8f1f1f0a0f64483c8951ee1241604a88e091ff2da40d688ce90b7216c55786ac91fb1a4414b48fb899e2a4c5b748e782222ea408948e38d16229414948e187fe2f541fe459996d61dc42cc48d7854e2dfa0b1c16302b6235c5b548d591aa2db246fc09507fd2376026811491b702545b3469990b21a5c368408181021a62467cb690a4a233a46cc82900060a5233dc76b007a19ea46bc8570ee21b2a46ac6d9180e1aba469c9c10eb62346001840f0529233e02081d88bc30d7c2f048cd809a0462465c03d10a5232602c811a918f059412448c380060a5a460c0dd01ee195245fc2651742098245ec2cf049122e64f189ca916f0594240485d85e2025412e46bf90ae217435f48b5812a044a459c8ab009e032c14a48b19d323adc75c86651d0a19b2455cb67023e022c08b48a781d601cc076441b88362dca109cd991b36084c10d8294914310a4421c09507f1028e0ec80a30d7d200e47289e313991ede091812516f90e465b4851b16da1d6455b86b087130e245ed83908d0f277c21689d28bbb0a9414b430b90322612171c5dd06160b8a2eecb6d06163e1c39c88770f6d0db63788d8716ca200c67685dd0b2220ec1b6414386161a1c4218ebd1d9e3adc0a147b586161ed244fc30b0f6d191618586448e571a1c39543b590861a1c1da46278616189a2aac6870aa91c2637887088c5b1f2431643118de21f2417083111d450de63e483788acb1bc417085651c0d0e663e483988e2f1f2438b434b8de20d2a181c6f1060506de17086f1036d0c063788300869b1bc43e482e106991ace17086f10f921aca1ebc6f105c20f5a298c6f105c214c21b7c2e10de21f241b78ec8913b0b8437885dc91370b8437885651c01226637882e106d90d5e37882e106ad0b6637882e105b11c3e005870e8e770c2c39d435386160d4a383c30b0e0d18ae185862a8e5f210c397472d90861cb21ecc68707b10f6e3438f2507b5225e4218f5c912b210c7af489383021b1a15ccb6b05da0ae2448c33d07f101760ec805d03bd223e0c18264911b07040e182889117142c5e3850e910715fc6f9483596d2186431f87ed110520ce41a8833052d22265b782970eb622e42a4431396ce10a408b83130122014c14444eb877a10fc5be4341868213aa443c9851826261a442c41101ba0a5236dcb690db6220e6038600879b3ab41e68eae903b277440e4881806e1daa43fc2f107ed1046204841116f921ee1e0803d072116065b985af0b0121e65b581bb05d60ada43bcf971f3217247bd8f8090df21ac358486d96d60bb405982b490d30b8437883570d121642433c5250362218e2838beb0a110ef61de83bf16f92156040898290a72d940768b9d01e121465b885250352142a128c07f04de0942427c16d008214b40f1484d86163e1c16f87390e0e18ac425c4f710931c142a88840908f238c4738292907f2a4c2688b6e8e1b22942ef400b8de21c344238d87108a20fc00548478696002a422c7f91ae5210e5b88f53089e3d52378cd3902de34ea185c6f116e10b8642182e108b60c2a421cb690616011417048419fee0c1a41fc303060120f60d8853d0a2120ee3448d7490732dbc19f853d095520c65b480350a3a20b60b681d890571a4c4e0898090532aa45538296904f345c0938d14904b014c411c0350d812086191881d8d2e260a40ccc011315205e12d82411309205629f851090272dac0dd82f3056120465b48ab30eb2139228fc51f16d9202601c86c083ff07fc3ee44a38bd2128a403c51d0a0d029e053829482873b347718ef502850f161e282948ea72da43f48753062e2fe436d45138a262df23e1cb6b05d61f0a402c7e9052d08361e9820c85c73e1c39c87b705bf3e5c7cc84fb1ef23e0216cc2df05b20b8a401c30b00860b82400ce8d1d411ff66cc88051b351fee7c68aa91f1d1fe66cc820b1b351fae77e84151dfd1f962db833f07f22f8c20247d99eda3e022e2cb67012a04420facefd0b8a3bfa0f6c1f503da261a3eac13f05291f460b6848683df262c0f789828f9f022405647cd9b321fdc6cd47b596de3dec27d87311f0a3e5c3db44bb89761ed23dec19d0fc5050e394870b0e563c7c39683d90f7904f668b8d15027a050c14a420d841a156a3e5cef51e151f2672583231c991f0e0dd82b08f8314f428747bf85da0ac20cfc6b1033e1ad23dec7311ebe1edc3ddcf710f733e147cb47b78e7618ac27b870506ce15441d347b589722df23d9cdc51bb11a163428b708f5b2dc429f87ac8c6b18d40b84559887a10ec34985588f632dc428e85c08f5f2d9434b886b0da11eb65b881bb0acd1ea62db81830cf11e9634987028f472db42928b690eb22adc35c479f90ae15da3cec5410a8e24923cdc07b00ea03c23ccc52500820e2a3cbc2611776098a3c7c2930ef605c23c5c5410a7a) (q (ReplayFast.packedGroup 6 0x340c413835694db149c2844a678b5e19e252fc16502ad293e66c8a4e94bb371c6ec8a12940302545004a5b87b23a923e8cb6d0a3a1f42049c09307f12966406880f05252956224872e850f0f9414383bc94a726046118984949f0b646814a4d93b2262a525c85f0d3d292629285088ee706ec3b948e38616238c2f145eb8a92306c2f54a4782de05b42ef430596d60b041828b6a948b04c41e7843e8c9b2db4190864d17721222371c08b0dc5177620789bb0bb9210e2db884294870cfc2db88a094832dac42c869a8c13182414a4a3f9d5a18447574a3d869e37bc7024a3b9d5a24b64968eae9473277c1a446e3882a1b8a518c5551ed928b65b2885301e6277c42a4a2b8cc2014c49546eb83021baa1a7c873069d18b6439862c86b321cc1ac471590e61c52187c873061d0d36439834c8d6721cc359436f90e60dba2eec5dd052928a628d8b7089572dbc19f86ed014212aa513cb6b05862252512cb6b0bae1f0a511c417091928865b884550a151eee5b884410a3a142a38fc183096d188e7468ea70c461c64767871f1dc21c8c77a898f1e161cc44d287bb113d01de1ef809100ed287e5b6816b097e121a50cc6731dd123ee47d883f0529113e2278b70933b195c4ce4a178a4e146c30a4a1596e214940d885068f872dac43c8bab0f85202e6cc880b1b35251e75689471d5d284e2bf8dee93fb3d8c7b6477996e21e144fe87789423149c28d86a691b320fc46c42c98b1a0b22186c80506191b5e477865d12491b4e5b786d318561b5a507c9d911ca274a506c657128e249a248cf7909223dea260cf8d1f1e2a7c2604a0b96e21f045e185748ac727642b14a098cae1fb43ef4a0793be27643cc48d991f62362319cb690fda18cc36d4a0585da098c04f825c91fb23f421e47cf80fe1f3a497c9ab125d280e5b8852503621702500c2ed04b927f62928b688ac727cc2b149fb84e209ac5be49f784da05ec45f49f18fd21b124bccb65023e25e2486c41f121921ce70982d31c210c06439830113de363a180c3011b4d27be6cc8d9b1796361a4f5cec512b23b0a260cf8d09823e3a4f4cb6d0eb222bc4eac6a7138f30ac2ef41a183420a5a4b3c45911250cc619886c890ef146c18f838a8f8311543e04825836a20922b9cb6d0db2305435c42098ae62dca102c209040a2df2345c68b0d4501a643b896700d202b24e2cef51f0a3c2c4d289068ff335d42fd8b691b4636943fc8d870bb50ace1598b6a930f277c4c3491d92b224723dfc7bf16d5268e2aa89439e0e3c243398ee90de924d65b487e90eaa1ad2497c8ad061522565b5856d175a0ada397cb730b1e2552388c7111ba23772367c5d70bca15ea0f2c6cf03ca1b42396c2c305751cae395872e87b70f6c397437987b61cb21a7c34f06f10d2e1a58da690e70c046d4472f912a1cba1cdc8951ee50e661cc87c907363a5a433c3991d250f661cc8e9085af3c841ec42d385a62da416b887316c911be0c689a288db11b42378942872314941c8484f859e213a412c0b110491e8e4338b708f3f146c3d141a38f3e2daa0bfc1a302fd1cfe1b2873e925b24fc30889470bb9222e31e892c90333e347c784c7125d130626f84c0902f24d45b5425b91162dc2120c24104b6206440b47818f022daa000c95300010c9619183248bf71c242fd49c396ce022408b49bd830a0bb413349b996ce04645d6811288af115c22c82888d8702e436149b78bca1b22123c247136b05b45b449b388aa2dba4d6cb71086e26a628d8506934b3c7c1ec49a393462db2162c2c5057a2df2078cb65006e03c24d1c75b0eae1b624d0c751061126763f687e093370bb41fb499788a2114c14443ef93ba0fba4c9c0b901760a224c8cb67022e2e6408c498f8e561cb24c6ce851d1925f62e48b6e8c530f441ea8b7c84970d5c44c85910ff2361a035c561049601ac5b48bb310ee25641a489df0c522774074406b80d6175c5b845ff9ec63b7c77b8f0b1e3e17fa4bdc9dd139d01a6034806f049925e65b2807f0c95225e7838555912e3c6c2aa495d8042006434f82f1011217522ffc3d9112a3dc439c88970aaa257478d406b8ac215ac4bc8959069218a42ff806b004200642e9808d015925e63c28b6a92db008400c85d301121e5a4b5caa11f1d04b60968b6692d30fd4774496780f2021412649658a6a2434275487780e601ec12645f796ca11a45fb85f6900b1fb440245ff96d6021403885fe80d72dac03d806b0bff09342ff88ea8f9f008400f80190ba61f3a420cd171a2a04b45b3473996da3d8c7b68f870e721cec27b88410aa21c1443b862a92c325644ec834884971584010801912b2174c12586290691257e58a86ac92bb3c1c76a86f687630ec474c43d59d5a0f5475743d19d5e0f44756484d9d5a2f7c75746f98df20ed2424c3f11dd11bee7b78f87109a1ce47b1873b0df613dc7cc884892b72dc4292895a909318ac42448eb8d3e0bc413148b9917216c647585b092b71e54285495596e615f45f0858292a327744ea494f96d207845cb81de929b336416c8d029297256434a4945897604ec0a085e8928717a44a0c24900ea093a49dcdd91bdd21be5b4864310dd24e631587bb912a1eea141c03b040f081c0f14279850609e45be47cf886a1f3a2e9c26d0ba503a65b28041059e03a23eec76515921f7460787e09267) (ReplayFast.packedGroup 6 0x2c42327cb670242237231ac64f0c692ca603e86e8956b163c2be49e793ce257a44dc89b0c5924b64968f8c825b2d9c0968ab480132ca400447058e0a00125abc2f105da17d25aacdef0c8d04a60948b6696a7374452e4b239646174a002c43b0eb6001414b456594b2065c3ed434f8aca0d3a34cc69916c92d462c98488969f16bc30742b796d60b0415b4b4d9ef22dbc5b68f630b921ee25a5c5910c3d2d2631787f70b212d1e4f986d69177277c2f1466987ae15fc3344005917622b400247f98ff22af2560ceb9158117fe0928b6d088617fc23b4b399d1a2ce25a2c10d02022df25a1cd0305b12d061e78294967f345c0998d14928f10a4587448996da12245da8482826f345409ac135026d24a627889288c3b251c31644dd9f1a3e3c2af84df09ba187259ecb1916d9239e4738b6695cf2b9c5b341eb83d6097213cc62d04f219a2473c09505ee239a444c195031e064c4444b3b87363e124a3cb050cd122c67568eaf128e1c12426cac1109a22c259ccea1164d2cde2bf8dee966b3bf477f8b338816104c5be413f827e2512171cf0b1dba269477883db112e0b8a598ce0906b11d2e5b482150e962ae247dcf8d11f63e3a2eec4150bb922462d58289082e2242597cda315792cb626888d1112d2c3e1ef8b0e965714bc6cd409387be024a593ceb715812c964ec834896470f244fd4b2186060c0455f8dcb11052c7e2ed859085cb0b940034b1d80de02144704b1b885a274a588c3d9069e168a15ccb6b01660ae210acefd1dfe2ae4209840b04292c3e04883f895db05f433c492d95da3e3a0a1cea50e32155c7428ee91d1a168c7508efd1dfe050c4e08ead1d4a1c642ab8e851dd23a342d18ea10fd624b40a14b0d845e1812585c5911b8d2c2604b87968687032c1fc834106852c1e3cb80cb0ba52c162c8862e814302841304b039e0e19fe77e8eff0fd617722a8c67f0aa129ee53d86f2960319b451d86f295ff3a3c75045dd93821772550caa104c12bf67788afb9d6e2b0476e4af98eb615223fbcd991b36084c15187f69097241c7e6884a95ef3b747b68ef1112d2bd6702834e95e716446e38dd884a7174c1294af1812a2812425cf851f2e18ac4254137826e2df2364c59716f9167619c86c885a316742c4860485930b44164452d96da163c0b6852d132e1202577cb6d0a5a270a3dcc731120e1ee444f4aed89ba137c14a425f812a27ec173825e90533e344148f8e95d73b7c7788ed512851cfe02880b10e7d1f5609c87d48c37186c1444ae9806e00c2573c09511cd107e16a841f05912b9605982c30d3922de5b6858f116d270e4e18b6c95c7167c570c5890b0529463ab8a5095bf19b43794add91ce2d9a140cde50502379a004c87d0011183e3be860e95b705943634ad9891e1922569c55715a512162428b6c8fdb2dac52c8a408c7f2da43f6863f0c012b5e48d899295ab119c5b74ad38e46263a568cdfb122524be6c3892e959f032c2ea46d193ba1b42497c89d125d2b3632e8170835706ac1494acb931e1cc255cc7eb052a103e77e840f1dfd24be2c8883b0495234677e8eff0fd623440fa46af96da22b435748fd925e23f23fbc7f70ffe0a5a4fec15f12cd0a366f2828d1bcd27ae0af86c6914b229452c423585460a5a0ffc23503fd24fe0198ab890e71acc379481d9dfa102c77f47c98cba1f6a3dac8a510391c1649f82968df725244f989d085c33b54170461b882e186a378c7050aa1188e5b985870b3e160a2ffc5870b162df22d1c9eb0b46188a171c5a307360b8c3da89fc849736bc66c824a876b168c37d43a98b4617fa170c9eb19b236bc43983b50f920b8437883a91e2d1ce62d18738958b168c171414393d6168c0a1436d99b236bc1b648699b5e3364434489f8b46227a379c9eb0de50c466d78cd910e60c422b2ccd91b5e1592390c9eb0e41155e4f58556836f33640db434d99b236bc1a646b399b236bc35943d799b236bc1eb453199b236bc298489d99b2227244dccd91b5e226a44cccd91b5e22621abccd906ad0b6666c82d88b2336bc2c8470f9b5e1c3a005cdaf001636ec6e744f78b4613da2a8c5a30aa12b064f58ecc957f36bc6dc4abd9b5e36da55dc9eb1d9d2ae602386c08bd72dbc3b28a910bd52ad6044811282c3058436349c382da163c240412985ce04a44e1436f9b5e27ac66c834d0de6199c1b7484b8b461c1c425482991f60a8c41441f796da22bc0fb829305de06ac38141f783ee07f42ef4aad8b463d8c37b8f0d134a241c4d18738955729640d14aa983022172551c0b316cd191e323834e954306143ed4a9d81f202a414a4a9b884e130a54cc8af1499199e4268e988523377c333428d85220a3414a4a9796e2149434248839ba237744414a9583a206ac4c24a8f807e0e3253fca7f16cd12162448bb909092a2e099811295133e04518cf0714612a1e01f85e0950b241c7c24a8391da23bc1494a8196da2dcc2c7848d090e059420b4a7f90ba280434f46af96da2a3c3574a7d96d60bb44c982b48eef06d43bb4a7b8cda244e334862c88b70a5401e8912808b116c0228b688dcf0a242f384170dcd29e6477878694ef19744954a7596da2a3c46a47638b5e1d8a13ecde504fa379a539c2ed03620b1c05985d7057509460b6825094e311242c787d084a30b3c12846d982de1b62537ccd916ce)))) (q (q (ReplayFast.packedGroup 6 0x954088424785a6217c123417782ee19e2561c3ff085a2492416c82d16d120c65b482cf106126b64d68b70926f24dc561892a95232dac161886c92bf33b45b28b671a06209c5ad459193b6257a298ca4f0e12363c59785db0b222cdc6de85310afe191a41ec525107925b64468ae48a231ddc292851080af0d7c02b46af8d5e2db245ec5ad09191df64d080688b4f05b445e44d992b22f7a1e3c1650b850f161e383c4866725245b0412d89b2042c08484d7086a2f1414a40fd81621b0202bc05716e503065b688ad14e9015e060854717ca2d9442f8a910b4e17445b38057085216bc17b809512da1df441781130f2e0f9413583b912960ccc1828b07025a03f402d8be68b4f2f945b28a9110be03042a38b6700ae10a42d782f7012a173c4b685a70f2e20bc08983e504d60ee44a58333159e04b402d813117cf247c2fe838e9773155c3914a9197ca2d944a4869493cf2ac44f34a1192921a5217ac5d305e927a63948668883f172c20f45df96da1d3c50e85de905f167c1388262850b0eec1e08284840306a410182008d77209414446b590ae1d6435a461596da1d5454886148d732db435d8b13142116a6349882e850b0a2c142442f8b5210bc26146af963227a229ccb6d0eb61ae43578538818303045b949e996da2acc4f44a9b8b6a2a6a034c5d300d20a52096cb67025a2ee25e2c07f01592c7642f86ca95fb09b4137845a9527155457e8f06849b2df44fd82cb0499237638b88dc951b2c7414a4a1196da235454686ba938f271c508459b95ba2d92270c1bb0d510f8e541832c86ef1b545bf40c186ee03042c7844912962f7a1bbcbe516c90dce0de8bc4851f0dcc1bb885285170a3c1458294818303044a58be516c90bd60bb826885a311542cd40db85ee2f62060c35f05a2172c5f685d70ba22db45b380570a8e10a406d8be710be1a544a4895312ae1dc434f82f10f522d3c3be8bdf0b5e0bd404a88a1060a0f042c487970226030413580fd00c20c944fd85fd0652156c1f18a9309c12f9e5f28b6489572dbc2d584aa97cb2d9c02b82f717952f8e092843e8eeb3e7c31542d186be1e2422a8b6f089e2db45b380570646151c21480db0b0216bc17b809505a21e5c2c9858d0b4e2d3c089826b11aa0a1409880610bfa2a4c2ad83848b9b1dd42e68aeb8d2217da4b5c96b1f1903ce03f80f280d301fc03446bb96da1aec5588b6d0d762c542ef46699dbe3d8c5758ef10aaa3c344d283790cd120e65b785ab10712f7e2d7848c8b4f169c54d4a49835229225ecc5ad030609724bacb6d12ea10ec3aa86a6911f16b44474bd790ae29643654bd59b8a24ee49d8af48a9b14942a6441f8a42107a5e8c5fb0d122cba5e7c58f14be288e2d78a2285e7175c05982f281b7031c06d83b8979b2adc28749a184da26825e5cb6708522b9a5e2c1b9051126860b585c285e706ec179872c8ea31124287426596321d444d0869710b206142198264978337bc1ac4bbd931e2ab25dcc13305292ebe5278bae87033bc474783808a8315045b84a6f96ca33b45374bb79d761c825dacb73088616ac2464bb38cca3a125d8c8af13852ebe2fd8b2e9757175c5b94ba9915e240a5a1cb430bb52e9e22487b0974b2da416788ce97470d042a449ad889226b25d0c79305dd2e7e0bc81f497072e0c785482d859e20b25cdcb6b058222525ccc0b316cd0e067508afa860f0e04183408b81160462485c5af082e161244fc7311dba227c77b890a8afb3f342be858f169904de09b8d16869f37441a74b9786b20e6231cc65d0c712e563bb850685af3c1c16b43a7874e27641a44b9390ce3a9201dc03b03b52e461738006971f10744fd4b8b88c61794488c4171221186e2f2861a95c3163457049fd83ca0a5a46fc1ad13f90c162d788de856f2dac0d88305175a0ada3fac59312a90e9e5b887f509fa2da41d380410a4a1d045c54b8d8b5e2bb25c4c8c513e6138c5c44b8b886e01dc5b34b898dae0a4a3facb6916e21fd41d3409196ce02bc0484b7b85822e021d3cb6516f627744e5436786ce0e9a5c3ca910d892e1611881d8812716bc0494b8396ee3bd25c0c9930d392dee5b88b6911e21fd434a8b648feb28e43cc47f38fe61fd45bf4499894212642bd4b7985b2176a5bbcebb157d0b8e1e682e296732ce476e42e39d4a3aec390872305c52b862c487b68b37166c57043a9931e0ea2171cea1157e2c9c77a82e296eb2ddc5ba49a38dee268a5bbcb7109f22da4503834896eb1a545b240a196ea174c050829496eb03e419983fa96c327cc507409181220462036c04d00d92cde6de8dc50c3e2cda5afcb69059e090c4674b5d9dee3c2a4c8c0951321085e6cc82171b352d6e6de85310afe244a2ffc11f024604842ff4a4d93b2293460189889647083c003428793f60f3c5914285850e0a141de4b2b804202242ea4abb9dee2ab246ccb2b1b311c567c688d91f1d1466008800f0a310e6638a8398861f0c3c1cc47178e2a1c5a27bc30f0e2d0e0627b838086cf13dc1b3472195761c825accabb1dc52afe55d8ee086970d2c55f430186022afa1acce0b06b12af66d28abc8d9f1b3c5b942d185a22dca571cae316e51f063e08b7088df06442374ae981622ba2538ca7116d901de0578076953b021454e4669920e1ce2316c6690c592c4626b84d9086923767048e0506b2) (q (ReplayFast.packedGroup 6 0x13940f28832828f3a140a389dd16ca02cc5b3402d805a2dcc22a85d70831051e4a68f131daa1bec7748b6716e62dac5b885d716de11544aa8895028e2a44005853f1b0e1c246c78c1b1b961c4429d85331f3e3dec7e68dfd0e5e08f411c8b9b057a3d8c3638b1f166a220c2478b371f1a2372419c75508d5115e5b98b6b16e2175c5b784550a090ffe05d80b908ae2dc2037c06f010a0ffa11ac80b04691bbe4ee86970ddd0fae1f58b668a8f2dc42a3835f14910fae5b883eb017602e42f28b728c8f16bc5004427884e2df22d1c55316e50fae15783e1139e27745b280b316cd0d665b486891b0e35cc1818d8f165e0d2c6e5888306b20f642bf800b0e221c5c6e88a9b16da2dbc2e48f7907de3ba47b182af05522dcc7e687890b5e3b54789894d163e18bc32385a31dfa20741f588328e9315ec4ac8a0e82e7198c0b987489893149461949fd96ca2da4619885f0c8627f21f7c3ef16ca02cc5b343ef93e60fba3b6c17d0ed9311e2e085270a4a2f5e5eb8b68984f273461389ca956b0f5c2bf8646906727ec131466b84fa19ac4194a9b95362dc42248b7295370abc54d88f116ce02cc5b289dd1396256455a486f95661d644374a8b96ce012c5454a9b855a0abc4d44207807e081a4d4c9a916e1231e2c788c6872f0f94046826304ee02141de8a9b084e0e5c1fd4c4586be1de2449c1651125144e55986a689972da442b8810898b144c26284cb0f6d211e04a8b668c730a4c4238638988705f45334c4192262abe1408aae88ff146c23f4c3593be0d2225ccb6f0a6612e425844b391da12ca4a0c1650b1e2502376cb6f0a7a11543764c1185e20cea4cbc9970512105c2cec31f0b391d063a08b68856f2dac2eb82b696b70bbc59245538b56154a404c1b506ca202256acac915aa2dc258acf7909523dea588cb6d088612ec243475196e2146c3a849c78a3e271a557c833000609f414a476f82b616c43b74a9186021c2452748a796e20da42b342358ffa08d41094681914e1a043b5410396221eda05ec0bd0206051c5be481596d206a45d241df840a077a3c6c525086e20522a2c5370a8a2df2064c0c90ab51536144844b02c1128e47888e507871494020866e87672dbc22084a286172614185808101d505c602b854d16d104fe492893102e20f0c09f4111876e0ecc088476f8f1a1dba15ccb6b15222f1c15c49e599da035c6754903867e10a420248a993ca190c5598ba890cb10dc614421f96e611242eb872e83432d945b4864311ca2d945b4885f16b61dc45b289e503ca087c300846b034222a448141dd85820aea0d0c1dd03ca0682356c9e5162a2abc43286ac98132dc429f84550a192ec61918bb08dbb015c5b4445996e211642b34445888a2b6a14fc2d3053e1b72497c27109ae126a37ecb6f067e1bf240ac1a9102921a6527892e849721a41258b6897f70cfc61d4bc996ca230c4bc4ab5956a2dca4c3c98706460e2a4bac82716cd0d2e1a58d9906020c0c6ba8d731792366a111cb690fe2088a110cb690fe208820e2cb6903660712132c80d04c915f62be8b7292e725cc4ba4bcf979e2dca5f5cc3516d5226644c8bea97bf22646044b1d963a2daa511ca2316e52efe5df87f8848f21641234ba197be2dca168c2d116e518e63c98638958f1e445d04a4994922dc22a6c35f0a990026563800894bf117c44949e798222daa438cbfb16e111362268a5e904b21c44f3436b86d620924a2c9451df92f465e887f8987f007400c8212987b008c00f8212987716dc1fd4c39830a07c43f0474180821d024c8c99116cd29365998a4c814f121c05381de986f0cdc0bd843498632dc42b38bc30a1d017e28d805e97af217c6184bbf8e122dc45e88c1b1ae6363c6c38547149115c61b9857096ff2f5c5b54b1396262c545bf492f925e2c7a2e6c5cd16c928a644685668d0b23c45148684952f23c454b41ab83fa06aa4d8c2d310be0ad2258cb6f096a2efc258494593623bfa053c05d014d04fe022838c8273251409f81390bd130d617682b0849f27ec1274071810a01c4134427b886a09ec3db4c118d3e30442fa431b867a0c6a619cb6910be1e1441a4c3196d21e1449a4c2f96e206e4616c4630a0930a65b8851b08921a124dbc9b7051130965b3842902252ade00b8011082e16bc1fc451f956e147a60fcb710a4e141a60ec42d1399306e59786890ff130660d8879516d52c7e6c38b691ae61a2458f4c1786d215d260ac5330a761eda1fec341118a0ff2609cb67024a108c08b4c0d8ba60a542e1809b117d0cc65b78ac90da50c7618e833088ef2db414a832108ed302e0bd88b298132fac57a4c07885a27cc1ff44b393e612ca602cf090aa9300e4ef8348980324fc14a428784da09bc14383cb07a60a52543c5250032006c5434bff80ee1aea01dc03b05292ff60c182f704d11aee1b486ba97f7151c1af885097f3021414a4bf78f2a142a045cb67023e022a5fac1850fc12fce03a864a95630b3c2e9806902ce170a2c8cab10b2122f645e8b7289b313645b948a18b5e228250acb710bae28525f8c18504b92fbe5b2869713ba11a25f5ca4f0e12363c5978b5297d30cf44214be796d21e143a94bc589a2234244dcdd11135169e03e85a696c32d9c681882711392d6e5b289e50b711d8622a8b7084b3255c3b0421384261a245b4425584b2) (ReplayFast.packedGroup 6 0x35cc3448bae927f1d0c58586891ae909063878240925f187c4328711110626720dbc951036d247e75e8abe91733af45ac47219d7a1c82433cebb16b10d361a68ac08d671acc56046f3869a1bca38cc8670e3122de4338ea687b30f6438c48a987b23a9a1a5c34b1b9122661a58dca80170d2c005430186023722432c3011b95187e180800a8497092c30f462f849618ba3a1c24b1b8d17ee52785fa8e13293c38442d985b217ea2dcc899156913864e38b6c837f06fc2704015802a1d0a156c2ad16e1112e2258b708ae716e42b9485b90ca2dc21b0c361132d111600984448ff32aac5b5476f982e2dc21a7c899069d1c6e04a899a8b3b2e9c5b8445788ae2dc21b6c71b16e50d761ae859c866b1654497425f962e216a0aeca5516e5053e0ae876e829705540ac814f0296097a18fc0bb06ca070c49f417196e616bc1ef8170861f05c45b942c780220c7a071c0e3061e2dcc4a68b7081c7038c6768dfb149e1c24180833518360b1a187c0e3149e1c241808d871b1e306c454836d123e2d4c5cb40e3916e35cc1818301061e2dcc5b885d7034a3a145b38d0301660b645e888a91b9637444418b9714ba1fe458f869d01c6200c2168990916f0c3c5b98b7114e62d9a3fcc1b103762c7a187cdfb034a3a141878d0305b21c2418082c791520b1a187c8591a060b643fc869b101e203453c82ef11710a066c78281165d09063888240858f0c3c45b8b30855f0b1c157499d96620c3a120c241061d22de6e588828ebf10a43af41a5834a35d41818301116e1c5c4418d7506060c046e587f9149d06960d283010e120b64681480b9ba215fc38941a5901622dc38b866b1b9606924a8c2d90e110696527870917a20aa46b981a516ce2b945d58b70929b0bcc5b3491f9b96371c148480b9bf622dc27b466b9ba215fc0a14281850230fc405866a91bb0c8432a48b79ba2002c2bf87129153002c6e58710866b2d9c6818827036d08565b784410669084600188fa841f0854107821116691d1e2a0853f0fb51d0e3a1874691472c9c2f683cd187a18b2426ce991d42190a156c525055920e6564899c8fff014c08a44819592282418c829688a7114c45b40a98152170a053c481014d15363bb854c8f632da41d385108ebf2d9c04a82ed15e222ca240c0f509011b665b38295086a011c08a46b18086010435844e596da2c64272466d9b32366c61f87ff1051190e4268b2688872dcc2c78443117918565b885d7145117be2eb896c8bdb2c9c56086670cd914b65b9858f17690c7e5b68015063e14b22dccb6d0e9e2354451829288d711ac2388ac90cae1d7a2becb71035230222a3c365086e17944f5451f859e17c2225c44b0f6112fe4d9883885fb2dbc0bd84bf05f913a65b68ab30c29130e1698857056912367cf8b7116e63f342338b4d089215f2234cb7106be282a10ec21d08210ffe2c78ba0872f16b42f742b385660e9a1acc2fb09850cbe0b385c285670c8c4c142af83620aca156c7770a110aa66c386890df509064418b3083e72db405181d911a61b620b9c51f065d05c63028bed091905165b8854717da21c206bc5330a762df2068c42d15b902de0b88a9b16da22bc456891f13ba0c8c15783ef11ba25545b982ad05520f842d78b710b821414623835f074e05146248543052e217c34885e303e611a42c480b701a2035c43d83890bda05cc1cb417184823a1415788dd12aa164c4a683ff16de2a6c5b682ad16e23e7c2e0850514060d7c2938171028a14542a18b69163e2efc2748759166e36f41ac4241855e23744aa8593123e0ffc5b78a9b16da0ab45b885c1188e280c2938b690bbe09040598b6684832da4321885f13c625542c989fd0b7216c4454824112b2106a369c1850b761b4a48fcb6501662d9a434c8690c5d23765b98b7108c2118c4c98b668acf29b45b8445d802e00445b9845d08310ffe1ff82ad055e2dc41af853d0acd0ffe1ff8b6686db340c5b38b65104e0db222fc8c515921b5a19acb6f066a12f4258417f88be05fa38dc58f0886160a38cc7190e36199c75243398852025419c8ab68bb7293c2ed47e796e21494285420b84161f9a419ca1315e91c364a489508df7363c597430b9316277c185468181da19bc34046d18f2e2a82326c5410a7e1e143ef45638da22d922a9c44f083513a64ea8b6c89cb2db450d870c891f1e143ca87bb16d1115e0da87ba86fb08743f88b6886e319342e942e39292262a15ec9dd0df507963238095030222420a1cddd1be500b65b98b6f16e211545b585d7005a07040e18418826b0df4742402d826a3a146fe8b731522002c5b88b6f08aa2dac2eb802d0a0e14945b4868908ae14fc6c38d730606363c5978dcb0e2213dc4d48f6316da14f474c8f9f1f9a3c4c4a68b1f1b8e0a4459883d903ca2bd40a1841b07ba0fd45b38bad15ad07966e88a5c82873ba475287191d0a3b547bd8e8d02863e347c787fb107e2344171413596e62dbc5b8845516d6175c016850708ae27645b88b6f11ca14ec2998b7308aa2dac2eb855312aa25642c9814513a22e642168b67112a1cbc1688b9b057a0b14169838706fa2db45b48a99123e2ccc09a843e828f25242b1402d96e62dac5b78b7108ae23c422a85d7005a154c4ac814716d613a447885d713b20dc45cc83a716ca190c5b38895173622dc1698ab31152))) (q (q (ReplayFast.packedGroup 6 0xbc45b884f30f2a2dcc2e885cb143a30ac41b8861054e30e4330865d15ce03443ae82ef0846273c35189fb13ae25fc4bb82ab06ed10fe21f8591054d10fe3ca8c390db6197402282ef16b630d41c6438387062d921e2cb69036a105c21f815b11de197424c878f1486240c02289f3184e24c404289df12020f141c6443f943a2dc41778349050e1cf21dac2ef06910e0e53c837f85de1a52153c273012a1fa43f787f10ab627ec153842309fe2c4c2e386d4847f29ac53187951a0625446c3899110ca37ec7898b730b563e7c5b88fcd089e17d419587db0d3e279c0ce865d05a636f46e88883125e1d742bf89f71b8a2cc40e88ed51bb20d245928695147a277c7428b6519da1c6474688270aae22dc11f868906321e9c0fa83cd1ae61bcc5bb83110e4a2c9c76e8ef70dee3c2c78389a50aaa0f6c1cd8aad076a28dc51986f9152a0dfc37a423f96ca2da40da83c3035a0104511865b00fe08fc304437f88763ba2171ca63143a29ac5b88b730bae1ea40a5844f087e111404a8b7316e216ac50e8a6b089e0bc4607883710ba2aa41fb84a909fa1f9c2858b690a4e145441c893505c602545b88b730ba2172c14c875d03a227ec34a8b650162304a171c41705c60a6c5418499065a290a171cb710a2a02545b985d10b9616ac2278417144626dc2c9832307060dfc4fd82330452108c32d85c71122277417144458c920ea45b484450cba1e4c3ed444596e21d7414d88df086d10fe5328b7116e616ac2eb85d10b96052c534844f0d36025422282f110ba2aa41fb84a909fa1f9c2858b690a2a217c5b28077105e09ac14389fb0f6e108c20e8c13087e02c4599889113e625244d34445889e2dcc5b8814b0bae1bfc3c085f50eba2da414d895b086e06044f543a996e20d7c74c836511e237446c38dfb1e262dcc2d58f9f1f9a29ac53186890f0a13d4195869f13ce0c6432e8d030f4e217c6de875d1ae62d94676857f13ee0d2c4418241053613dc4af88270b723b541e68b31086e3ba443987191d1e2e4c4688181088a155c1888b771ec61c8c59383a88c9337446c38dfb1e262dcc2d58f9f16e23f343f3850b16d235cc28d86890f0a13d41818f630d3e279c18c865d0552340c42f8dbd12be2194441892f16ca33b42bf89f71662209c2dc8ed5079a1c6474788d116b6155c45b83111d0a2ddc593836f0e4a3b744c78aba89fb2dc45b9835f06ca10dc20b829b0931139e5b88b7308ba168c28283df06e50b1620b852c84732694162414b96e214fc5b982390bae2dac5b384a7094229a45358a6514c6286c0a58a1d16e214f45b384a512c212640ad8b5a8297195c5b98b6709ce172c27c84a7094214ec29984fd12b20d244a589df16ca22fc0a589f713f60a1c2118393071a2f8c01e888489fb2dcc5b385cb094a129c250853b0a660c3c32489f312c6269c04a814b070a2ccc27e464988060404421842301ae0b9c32446578eba1dec32e885d0fb513f6211840489ef27cc4b189c8893329a4531875d0dae2d1c2168842858b241c2aa8738847313f4162842d16e214fc6c3800b0a7a3a6425284a7094214ec7cf8b7314d6298c50d8c2b089e12642c1859312b22d9c681823912a226443bc88650e2227cc7748b0f08ba21744ce87db06562da46b986570cba1fa43448b790eba2c2c590836d093e06ac381893b1d0a0e6427b423996d62dc45b98499089e12842c184a716ce11741ef888d112a08e436389930f7d13f6250844f16e62dc41b28583094e13f424c84170d8e2d9c11788be858b2dc425384a114d2113c16288f109fa1e2c5b3865d0eba0a6c21b85830d8e08bc45f42c596e214fc6c3800b14d6113c16287790a7a298c68189511322219438889ab12e63ba42508a6916ce1b5c3ae829b1d32129c29d8f9f16e60d5442e83dd0fb6267432b8a0f0dc22da46b98e851b7a0c645bc8b211b8a1c5c27bc68916e6113c3708dbd169607d476a8f1316ce3f342c182d106da16346e88647029624ec2bf8b051bf618a41ec8a5b147a244c2ab8b771d1a18ec56f87231dea2c9c334449f85361a2c3418b65052e25b445685770f42127c35342c596e214fc5318a690a7a113c25089ab0dae1d7414d8e991b0e129c29d85331f3e3f345b98a1b16d61e8c5b48d7306060aa427b83dd1e26223460f89a90b060b44162868b16ca289c5b344f7889e12841aa42c5889e1fd47b18ed500160c0c43287110d1237f45b581f71d0a13dc4d78229058a08f46f283d1103a36f438e85db1b8a220c2ab8b4b166228f45c98e8d16ee3a843928b27131e3b7477b8f0b134a241c5628f6d0aaa3c1c778896904c126be44a8b6693571284227895906a926764ce8b7092e725cc47889c892e72dc429f897316e214fc29e844f0ef22d9c5328a69134e129c250845f0eba0a6c42e845d0eee26bc4d5848116d125ce4b983489367025c5b382ed04b925ce5b9857508be1d7422785070a4a2da428284a7094226a460f8a6914d62994615877916ce20e44d981a70d4a25cc42e87f5090222b44c249b392e6269a4cec52517291d563aa89f092632b2446289308d1f10b434742018a7e0802241c48717a6120a49dcdd10afe37645e0427d9d0a2ddc48f83cd1d4230f413e8e8d161624ea4cbcb730b1e136216cc2d9165e2af44f78b78932325446c78abd055235d45bc494d96d2) (ReplayFast.packedGroup 6 0x32c5b382a501220344216804b11cd034614a806f0ec502465b8836317b613e45b985d70b96174428188f116d60b6c2d5819d026a025c603832d085a0fe424984a913961a545b280cb16ce0a9421a80d113b627b44fc8a65061e21742c9816f075219845b480910a8d05be56481ff0fba1fcc11d86d4820304045b98135012e036c5b341019b0e26440b78b6110ca084c585829116620f6452d85571ba209f4187885d04ba0ea477a810105ce2da46ba87290c5201045ef862d1d1a2b7c75088a3105a19a20d0c5ab01b6217456387c882df01bc3b140d1831a276c4f689f9085a2dac5b985ab16ce04d404b8a6b185617744df840b082605bc02580d105d208345be416f8fe61f743308115117e230c1398a5f02de1b120cecb730b5623c40ce89f305b506765b98b71089e04d45b38363033a1d740d083df0346223428284a714022d9a0d1c44f14c62dc409a8b67033629ac774819d0eba068474c8f1316e62dc41b2841704aa2dac5548dfb0b06361c0d783df1daa0d8c7cf8fcd1ba2060445f82e30eee1e545b48d730d4228241958d0303461fa4344830316f207d44c88dbd02ba27dc2bf83cd16422c2c5a5892f1ec628f438e8b3115a60e0a171c22f14bd06860d78b7306ca105c5ed88f10bae140c48e8b6515521e043a0419d8cba056c5b98b7106ca105c1ef8a6314d629a45b3819b11e2286c2278925085a067427c81a1188609da0cecb6716e629ac5318a1b089e06745b5825503c90a9e77a89e884ef1dec153425596e214fc61741e582b61dec171419d83ca2dca0cdcb7303360c3413b8b67026a025c5b98a6b14c6036c12a82f105da13d45b587850fc60c640ce8661026a2d9c2148b7106be15e432e87050d4a1d7212acb6708522dcc2d6819b026a025c5b8844f072e168c20c825d04c60f7c029825500561dba186c46916d109de5b98135012e2d9c76a8d0312a20c345b28be51b0e26444328ced104e10fc5b88339089e066c5218959088a10c43bb8d730e860a4430f87110a7a0c746fd8b3107322da43448bdf0e32155c50d85ad1e263e7c7e68a6b14c637443168e8f116e09dc295857f1ec6160c3fa83870e0636f4742836f06220d3476f86f7123e3bdc786872906f208e2222c135012e2d9c0cd8a6b14c6113c0d382770eb910c65b8853d0a090c765b8888d0a090c365b98135012e2d9c4ee8a4312b210fc19c819b16e214f45358a63089e09dc3ae81a70bc6074c18e842917f6290c4ac89dd0bc626ec21f833913ba2dc422787f513060c8c5178a3506be3114234830d0f610c765b582ed111a246c453427788522dcc21f829903ca036c5b5879305c5066e18e875d16e604d404b8a63143a29ac5b88b6703360bc41cb83e304ed066e5b985d716d6025c06d87930dfe279c3ed881b0336207c21884451292267c4e44445812e2d8c355443f8b560cfc4a3436996e221c436e431d96e62dc409a809716ce0a6c2eb81af087e17d4178839704ee0da40e4844f012e17d417885ad04ba05ec1318397133e25ec5b28bcb00a60134144841712060c745fc427784ee290c21480531296166a1b4c2f1072e0da221fcb7106be2dcc5b885d716d6303c09a81af16e62dc42eb8b6b0a7a113c3c0895b16d10f165b985ab16e215c41ee8354876b0bc42404387846e21fc3fc43839ec6340c42b885f1b7a2d94676895f104e3a3c18888b7123e3bd478589a5120e1ce42aa8f071de23b7459386670d650dde42f862085a31ad45b44277882e290a0d5c8651105052e17382770112098a09acb6702962dc45b9844f026a2dac2eb81ab0eba0a6c22e888d0a0906ae09a814b089e068614c8b7316e22dac2eb8419038214120acc5db160904fe4458b5a826f0a643c985ab13ce217455484a9012a197a09acb730b56286c0a58f9f16e23f345358a631856113c09f845d0b4614142c184e712b20f7c76a8795111a164c7898d870eee37ec0058b691ae6340c344883906062de44c88b0b10ca0a443888b3107320b8c3ae86e11b7a2d2c09a836d06be10dc7b18e9901322aa46e889f70ed20cac18c857f160a28fc24f81f5147a244c38e81ab17263a3c2ab870316ee3a8474287250c862b7c4c78edd1dee08e209ac13f08ba2dc4227814b0a0a2dcc2d183df0eee2da43448a6b09ce298c3ca8d031b0e35cc5bc899116160b8c3ae86e11b7a2d2c168830310ca0a440058711111a37ec598839910723c4c2d585831daa256450d8a1d1f3e3f342878bcd0ea2148428a80950afe0d6451e81370e32155c6b98b7916d21a242c985ab1ba22c144898e8f116e0e140ac83d108460ddc742813503422a641c38b3317c50dde6b98b7916d21a2458289131ec63b5431d8643123e3b7477b8729131e08e41b78adf19da3a644ee88e317ae0cfc2e3435988560d6211ccf630dee3c344a1823885c72dcc2d582990cba1064153caa90fb504fe5b985ab143628745b885d70b9617443d482e30a0613cc11f82f110ba2aa40bd84a9012a0fdc1e28b7116e6175c5318a1d14ca29ac2d587a905c6140c279823f05e202541fb885d092a12a455487950ba2172c0a58839054e2dcc5348a6302b60a64477865d1116105c24c8a4313e6309c4ef813e854f0a1c153873d07690a9e42e8a1d07062dcc5b885cb0ba20a1c43a887d09e6140c50e8c2b087e09cc04a887510fa)) (q (ReplayFast.packedGroup 6 0x484215828700f6174a209cb7316da11242c78405038606d45b4802b004a00bc0d98b6d132e2db428d8b6b1496279c34f8b6513420b4c34089df069110266e8857f0c3910165b68b730892265c4ec83488803049c37743fb8b1e1df21e2c67516ed0ee62bf8bd487531a245858dfb1ba20e766ec83878afe28f21c1c9490ab10dc64a987ec80f7146c03d40ef877a03ba08fc42d141d03ce5b2811f01e50d361ce8adc867f19cc7748ef0801f2dc4009800f035a112a19ec2f104c50cee5b380b10db10c7621689f311b6032a186c021003e0064169885710be01a45b2421d9b32366c10b821d04250ba674688a8850706a414142e396ca2d9c4138ced1a0637ec5b486891ae6374431642a78a262db2152c3fb17c2100214fcb6910ae2f9a13ece8f0c7509de28e89c284b710dc0e4409d92b215ea04dc09d01361af212ac62f160a210446c424796d6125c5e382b4847f2b2453b423b8a7e1c7a0d9c1b318322da211ccb69035214943a642159f1a2a947c7420d976e041439041ff833a0aa46ba41e58d12074e5bc8b0482570254481411d9b0e2642087c235160904365bb891f020b199c750404f96ce025402740ef8a6a156a068cb6700a60cea041c3bb11b901ee190838e80f30b4c42b856c80e70d7c039842916cd01ce5b38b6f067e14f422080d100e617a402683c1077101ce1af8b6f0a7a2d9c03982fb00320854306407396de16dc5b38429011a14f419f84410b4212e40f2807300f2020c204808508220384287825b168a04740878b6b091e01ec077820d16d503be077810504c501ee08a811305e2074a039c1e516ce10a40468b6f0b6e14f419f84410b421bf425c84050a36143c12d850b16d6123c0ff8b6500e600ac20b8b7280e708e4039807b02562df4086820c84732d9c214808d0232014c20b8b72841b091c47541ff8f9e2d9a0f2cb6716de16dc0a541d396d60a7c4f3867683930a1c33d41af84de17a41b841a385e20bb434f41a18b2a1b220cec5fb165e2af44f785da833708f412280ea82df244c1098b04827f2d2c2bf8a3c826f15544a28f06826b2cbc42282d882032c14422862e81b72d9c17b88b481a32dbc29e84b0812323c4428407596ce1ea45b98b7101a2175c6fd85d10b96287403a8dbd0122066c74c8b67026a025c7cf8a6b14c6113c6c3834b026e036c0cd8b67026a025c5b98a6b143a298c08081c912b20bbc24c84a9034104062278b730b562dc406885d10b96175c50e80db01222d9c09a809714d6298c1a4873d050e1494080413796d235cc34483030552340c6e2888304822de45988b4b1daa04dc3448b730b5637ec7898fcd05e2217443f882f1ba20604135857f160a04fc3148913147a3a1438e8e8f15be2e4c14385571d422ddc5938edd1dee1bdc3948f0d134a0f6c11c89970a5a0d2434a841713be22045b241378f0213d40d7865d0eb9040645f887f094e08fc32440d181b602445b38a6b14c6286c22780d10eba0a645b88b730832004c00b857103c90346048844f01a2036c227809116e616b43bc80751b7a361c1a5866b0e1e1c440808dfb16620e6476a8d03095a2dc4233815b0536286c5b38f9f1f9a11744ce8b691ae63d8c3448dfb1e2625844a58e8516ca33b41ec882717be155c74688b716fe37446de857f06220dbc1a6891f1dbe3bdc3948bbc8203286c06d809116ce2dcc5358a63089e1eb40f2875d0536117430a84a70c8d036e5b38b7116e60adc5b480db01222dac2278b7316e2175c14d8101026a2dac25084a71365040622e861481b71d7453c82b916c901d603a813516ce025c06d8b7281a30a6c1e2407596e616b40808b6b026a03440e481af02b60a6c0488b6716e2286c22787ed06921a6c5b289df05a6215c5b4813712c21e6429280410186196c3bb87e70d7e028c253867d00ea22fa09bc10116d604d406881af0d36215c5b481c90692277c50d815b0fda2d940d3809116e205bc3cc8323026e26640ce413782022dac09a80d1035e2dcc34d885716d2024450d815b0fda2d945b8819b03920d244ef816f0f320c8c74c8dfb19da1c246c38d8f1aea176c55e81ab16623a1452d892f07b20f0c1698b670082196c41385ad1ba2069c14d8f13012e3e7c7e6844f1dd204dc3bb8ed5067a0c6c6818b190aae10e4529821303a62f7c3168a3b1d1a2b7c4268b77054d067658c898482df0964068413785a62d945b48b710fce149402084a50d7e028c32d83f908721a3c33e410196e62dc42eb813501a20a6c0488b67012e113c2d682ed0dca15ec1ee861481a32dcc06883dd01a21d7450e8a8301222d9c5b88b7314d6298c50d844f0202175c3d682ed07be079450a888d102e2da43c38b648203298c535813516ce1d7414c80d116e616b404b8a1b16d6036c32e8277082d03465b98b71089e11942eb8a1b16d61d740cd8b6716e229a4531844f17122dac5b985ad0e8a0c3c09b842d0dad02465b9844f033a16ac1aa8b730b5606745b888f116ce04d404b8a6b143a298c2eb8b6b065a0b6c21683f9095202440d082ee812323c40cd8b7316e2175c5b5832d0b56067409a809705b610b41fc84a90196301c7748d0312a237ec28185d10b963b545ed8e9916ce3c4c7cf8fcd164a1a547428b6519da209c0d2810116e623c434a8b65065a16ac0ce8135012e0b6c21683f90952) (ReplayFast.packedGroup 6 0x138213bc27716d90c565258b6a802b0f7400a430986ee2d92175c5b506b10af62298b6c84cb120c5b6425d90c62dc2125c1bf0495094e223889284030e7424941bf833a1d0a0dbc07f036d06ee3f88600836f163c1294197836e2cba0b1c5570e49009e2678aa7107e009a08dc96b042a235c40c408f80de0ccc0478b7081b70c8c3cc408f811e2d9c3d48b6e811f023c5b98145011e015c5b4408f80de252458c808f16d2138c1f18349101e1a3427b831511e2281c191899914a5023e037808f101a203c1f1408f80de2dcc04785d702c6036c27b875d0eb2000414987710ece0c2206dcb73011e175c4768b6710ae2c643ac80db0ee21a3421981ec81b7215c365408f96e6023c29f845509cd023e037808f101a203c1f1408f823606a406d806f118a27cc5b981970eb22dcc54b8b670e7e0bdc04741978f3a29242828365032e2d9a08dc1bf1a062d9c67680db1ef201bc46289f3023601bc5b988f118523d8c6b98303037e33b40ce886516ce209c681874305223de47cf8fcd0b923a140d28f1305ee3b543398dd11bb208041798dfa82371e746b98ed500de19cc5b98c2f1f9a172478981bb02363d8a0ddc19d104e1d0c6e88dd905ee0c0c43282910e7e3e7c74281a5040237ec0dd81970a09080674c8e8516620f641c38e8d095a0caa047c8ed089e179414d8a830ee20c240c285e5011e01f412e856f0dd106fe5b3875910ae01bc5b98b190d2e000415e88ef14b210cc0f6419996ca277434c406f96e20664037845516e5036618f8b8a80df2dcc06c806f03322dc423084630bce2fb417581bb0e5903660cc8b7116e611245b680d90eb22d9442c85af00de0bac5b7844f163200044ee869706ee29640df877104ca0a4a06cc06f16e22da45b981bb03322fb4230846316f62d9a064c0d9019106660cc820116e201bc0dd8ae516cd07ee4938c21125506661008b7100de06ec5b981fb16ca1a5c27e89dd06ee066458c8b730eb2215c0008a59086607b45b341fb83f62dba27ecb6704022dc45b4806f03762dcc20d83dd0eda2dea100c06f16e2175c5b9404b809608020ccc06f16da087c5b840db81b60662279c00b1015055e742880080df2dc45b9806f16ce1cfc27981970cc62554121815689eb33b45b044f396e62dc45f6806f16ce1cfc5c6841716e62e8411b81ec895b3a84593840508722d3a087c10f1225127e2118be284f325ac10a85be82ef0f441ea827880df2dcc5b2885917de211c2d78a41129620344078a8305b610b418e8b6700de0bdc0bb8a8b05291266774849880df0234037879689331c2c0828ef488ef3ba43938ef51daa0862082c867020a22e2234cb6d0b1e11a423b44979a2e345459f85550e662c0a249ce99172610021fec3fd1585123e7478ea10c8511a65b6858f143d112e5d98872888b379c1398de48873008c0108a3e886305e40c688b08827064c0ca88b0880b006400d8a3e833306645b9440196ee2ecc10c425f93c2097a195c55704321c944c7889e861726947e687b883d711543c641e7887622b418541d383ce07aa0dfc68d0dc210cc584419996ca2dc45b3873f1886066403b85e48333105c3c441978bca118c057807d1221051e5b48d730ffa074a09acb4b070d049e2f68edc8227363c09a40fb9ba20caa06dcb7316e21f5c42c80db0bae1a7c3668199101a0bbc34a40db96e203ec5b3842d16de1f5c42c8661171a036c17b81130b8a065c08d8b6d0002296436685af13260f74230857a8237112442d83df0e8903ee5b880fb033227745b787d710b210145b6800114b21b342d781b307d60bac4a582bb047a0c3a07dcb6f13ba1a5c42c8661080a2db4000811b14b2100414c8197177605f4377856316ce198c093846101f5046e4ee840516da16bc34b87d710b206fc35483eb05d60aec1618563032e051c34b88590fae1aa40df82eb05760b0c2b18045032e16bc33088f10d82046c14d86cf082e2e345b3411b82362a0a0a3c14713a2154c13282ee880b112434281470e8910065338b6687ff2c2c49d43ef964e22e21e2c3ef0d95009e1e68026873b2e4c1e242199d1a0862086ce8514b604341c38e8c86572c2c1ce421b96162d2a10cc8b7021907ee5b884550ca507b604a85af0f2d07865b88449100d051e4ac89d082371d74132411393ba2164200869881f7230c08d40e7808201142b140e5947a2ce206ec909121e2732063c5511f3e189a038cbed0a11019e0f685a880cb031c06e82a480c301c43e7405d845e09a202dc4371339015600c8b2a80930ffc5b9403f96d200fc5b98b7100322da400e805b0406018410d805504322d9c02488e512c2051c4ec82db060a0d2404a85af12a6255c4dc81130ce22dac17d877b0bea0cac187818503f60e1445f863901f6039a024c04916e2016c030806516d2015410c852501ca01740f084370a061404033874483c314945b98b670e7a0e341a4895912920c1407d80950b5e044c17d8385061d039e119865a81cb2da429281ad00b9016e5b481e103ae2f0c5b8404996d2012402d81e103ae2f0c5b8405b80aa018408a40498092016c08a407b96d20a243bb8830805f039407386768057112422a8af916d9009e5578a7a804b10142098b6705e22dcc5b6802b004e0094017807b16e62db422489970d2901ee5b2841f0b5e025408d8ae7067a))))) (q (q (q (ReplayFast.packedGroup 6 0x223413442558236062c0fe8f631dd21c246de830103fe37f41208883166214ac5b98e991b8a361c6e8857f1bb228f45c9820d1daa124c2708f13131e09545b48d730d12176c204848f1d1e12644d28b711f3e084422a82aa84d3025413442ab96e616bc5b589550f120f741ef8b67111a025417688950452098a12ac11b16e62dc415b8b6684232dbc7bc835283fb2dac10f8b7083172db40ae8b708237046c5b289490d29051e21c84130fed046e5b2811b0f261e441bf411b8e1236f418081ff16ca2dc40a38bab1bf609044418b310a56252c0c5811b1daa155c2968f631b0e0c546ba85db16d23c4c774861d1d3237146e8857f1bb228f424985dd09c226941bc8f9f03fa3e7c77487091b7a0c040ff8b6516e2051c5d58dfb0482220c598852b1296062c08d8ed50aae37146e88dd90afe28f424984e10a5a3d8c74c8d87062a35d42ed8b690bba0de478989a50c3a172428083fd060e0ddc3158f9709fe3db45b38dbd19d607fc6e28dd11bb215fc51e8d870bb63ba474c8b651a06064c2478edd08963bc424b41fd9ef62a142dc83fd060e0ddc3158f971f323e347c787fb0cda3e0441f88d10812154208dcb73031616ac3848dbd060207fc5b28b71028e2eac6fd824111062cc4295869512ae254c6118f131296172c2e88bed1dd2187474c8dc510fa21d45b38dd110ba02542bf8609117a376419e8a3d1ec63b542c9826b050e2e4c106849309c2263c7cf821110be166453c882506fe046c2b7874f03fa1f2c4d2850107fa0c1c1bb862b1f2e2a147bd8b150b9a0fe446a8573142e3074191897111e20aaa108cb650c3a2dc40a38b73031616ac5b3885d05e2015404a8f9f0c123d8c7898ee91d321c246de830103fe220c5d58dfb166237146e88dd90afe28f45c982410a56083476a849309c2263c6818d8716d235d42ed85dd03262694747848f1dba084476a86091ec62dcc2d58f1312962eac6fd8ee90b9212a428083f907fa10b4183880306ee3a1431582550a8d08467bd855504220d5a155c38f008a158a0c5c7091b7a0c040ff8b6516e2051c5d58dfb0482220c598852b1e263ba430e8e991b8a361c5b78f790b9237442bf86091bb228f47b18ed51726083424984e1131e1cc40c58b7116ca2eac5b98b6f1daa33ac3848dbd060207fc4418dfb166237146e88dd90afe28f42498e9917260904295820d0c123d8c423894b0b5e18742e48f791e263ba4178833d16ce340c137826d147e3e7c2aa8edd091e2c9c4898ea110d23a3459f8e85159e10b4401418b862a2da46ba85db0bba26945428f97073a0c1c1bb8f9f0c55051e0a38b7316e211542d5835512962d920a3cb6512962d9c5b98b710f12118c2308581108e3c4c7cf8ed516ca18247b185af0c3a2dbc2e48f791dd20c2c5b9878908c611842278581108e33ac3848dbd060207fc44184471b8a24ec1cc852b1daa155c5b286091ec637446ec85af0afe2dbc564861d1b0e0bc443e8875067a2fc402a8d0304da08a44448607147e062c1a383430856108c1c282ab08ee2d5451e88691bf618945c081b1028d0c2e1858dfb05da098c114823317021b0c446430b9f3e1c246de830103fe220c2238dc512760e6429585571ba237642bf8e991b0e28f424984e10616263c3108efc88ef2dbc2e48f791dd23a64249847706163a14356860a8c4f3bfc0fa89c10eca00aa310ceff091a27044dd89a509022da46ba85db0bb90d5e77484991dba26947788555150a1fec2dc81f507fa225c1838f6d06ad187e74c8b3114b610042228a3c8c3b2db45b28b710c132dcc2d7858f12960c3a225cee91dba3bc444b8c050fd6103c37a8213089518064ff80088bf71e1418a42559b7a3b747788897180a3bf477f87eb0dea270412a415996d235cc34481588bbb36f43e584ad1dfa3bfc3f58ef1138223642ee8edc8beb123c76e45dd8812123a22cc1c108b109a65b582ed04d1095651d85dc832715fc6e88dbd19d62d9420489130f9a18bc12a81930c49144e7b785128a1b145c06b850c8bbb23642048ade8b7f2dac5b881b1173509a644a82b11326259c0c0822704d104d61c381351076092a225ce9908960dba2dcc5010e6e17247bd45b589f625f20e8c1d1069116a644b8c050fd62c0437a41ff8e1207fa2d0c8991105166e10281e288f311f423c4591846a1bea2b8cadf0ded15be59a82ab0c15154e2b7819c86af3e041bb8f990c550a066808356828737440d5828102850d4e54285c906a511e623c86548aa3123c57b447797263a3423b8ea1131e2c9c39884990aa104164338553020908365db820d0aa719944c643538e62154a047cb7316e2023c5b68b670e7e11245e742df9eca2db427f82df0c560ddc1a983068adf211437d456d86ee0c1a2aac4e11de2263c27e85548ab33bc42188afa832f0b6442281968aab1cc44d2884a86171c8c3e5898f0615154e1fe8f970aa60d9a2a8c3fd134a15441b345538c560dda2a8c93906ed0d4e1a987370a0213ec7bc45479f2e14d67b684fe8a573a6438e8bb307b10e6e1cd87348a270e6c7c34501920e1cd227fc9071f0d13f677b8f0c89c33bd439344ad9dea3c32241c61f0e25114e3878712888f187c388400b80161c421fecfcd0e750e767e6870686ef3f34378435991c20ff2015c44f005506be0d78b6c86570034488431f8a36) (q (ReplayFast.packedGroup 6 0x14440ee8f791bf624bc59880fb07be2564789899d0eee0ab42f2859d08c60e9c01c8dbd00ca1ecc1928a3d06521c640c4809b0ed222fc10985d308122cfc68185b706222ddc2cc8afb131e3bc439884fd069d03ee5b68b6716d201142d786050af62dc478981ff0e1207746fd892f1b0e154c4418b311aea176c2148095019613fc2c68905043a03ec38c88a106820d7c33a8ed5042214947b18ee90062000456483af0a1206cc32480e71b7a10242db8b770aae263c24689a50c4e1f2a073c03115922dc45b4852516ca216434b80e7036101165b88b6904222d9429289dd012a16bc018810500022b2442c81990d2e2c6402281b112aa16040b8846108c625643bb8437056614220d8c1b116d2090c11b823d03b222fc19e81d70366061410586a10cba29620d8cb6905da06c41608b8504c5192604a80cb00062b3c2e982f1117e1b440c287bc83bb2dc417681b103b914465b8835f0a7a119c22a845d07be14421bdcb6513ba0dec177462b934a181e54285be8b472694315456d8b7e15b22cecb7116d21ddc1af8b650d2e0ab42ce8b3d0565061e59f86068137026c0c343818f9612b409f8380818f3b547b180310bea3bc427e89a5150a16fc2d18367018e3e4c3ec8897032207d42748e84892b12547b2400b8696002a2a9c55311310bd6089889883bb2e6c05b81dc8047008c00d82f70b5e025417a46458c7e2002321c3cd152518fe10d8386851b10e4202828c83233b540c8400993ea002231dc5af012a23aa2bbc74b112d120e6e8857f0905117e4f9845e825f0bb409745739d3215cc2bb8bb31001188674c8aff0c41114613e812686bb11441ee835c85230a4450c85988b5302542d78a04832318ec0c885a88beb3a642fa463b9daa225c5cf85a99d3216a2105c20b0fb504de542873707fa0c1c1bb85dd026e1f62315ca850c5518de21c8413188100c60188b668c571cdc312c5bf073a15b21a7c3fd134a0d3c1b3462187de2ecc2b145478a8e2ecc2aa461d8dee2a22309c5d3050e2a3a305c9a507b61cc41fe834f060d181e1888afa8c071f642ee45ed934a0c1c1a7ca850b7e0dda09acdbd02690c6e1ee831a86171c5418587d886230d3c44d8e8f0621154e384855303fd044e08e8951022517767cc8774873b3e5c1ce45bf9f2e1dd22dbce8f116d0ff67cf83fc8b473e7c32244e1976e13822ccc72109c1155e2ab84e08aef2edc39145738e421c8a2b4cbb70e490a463908724837f06fc14845638bda22e22aac5ed1dbd151e5938ede8a1b14345b841358aaa04d2158c2b116d50aae1558afc88b7151c5b44459910e1162195c2ab08b5091e2eb824682030404434401380260caa00ac011002915560cb893e887f0e64295424196620904295443d92660c221a9c7770fcd0c264f98a8313910ad61bd8b64848f115412342559632254c3da403196e62dbc2d6830916d60bb412a80950e361ea448d8b7108aa00c40828b6b0bae0254176822b046e02ec485403196e2175c21f8339006109565b9830916d609542eb8b7084ab0ad41a38b7306122dac1768b6f0b5a2d945b885bf08aa2da4328802d0b0626c412a83530b2620d408289dd11fa05cc49a42b596e60c245b582ed16de16b45b884550bae00b42c1823d0569109643589dd08790c265b78b650aaa158c5b98b71012a2dbc2d68b6510b20c242eb894b0d2a0c3c563823711d50c265b98b7116ca21645b78455012a16b421289dd07c207f41aa895508ba20845b683df046e0c2445f899b10fe06042bb86a1086e2da41d3895a8ac71ea4082894b14850c265b2882116e20c245b483a70eee14122aacb6512921a52184cb650d2e260c18488a48aa336646cd82170c25152e19e86d084bb2dc4292877704b910f634b83170c7e10f222cc98713090dee31b87ae804f3e347c787fb004d065e0cb81fe848f0d7c41e403186be14f4214888d08b214244c9828900a600c41bd85788457098c1158246828f051c31644a586462d42250c4a50942100a2a3c51d08fa0762185c7eb112d04be1858b6682532d9c2b4812905ce04bc08b404b803a012a27fc54305d5136e04a85b717f90eb6202843110510a2e21c828a874b0e941d6850a89ab2ddc10c843908261fdc07d449d962a0fe224cc1bf1bb1125e4378b68892b16d47b1448f9b0e176a1f5c3eb0ee511de02b8d74872700641c9444b96d6264c3df439380421da45dd860e871f2dac4c9881280970064025428b880a0a2c314435792c2110a125cdbd1ae6092c2bf8a3c82633bc42028afa825f3e347c784d5125a136c097813086a72dac2eb8812868f2dc45b6860916c90b7e7b28f9f05be3c4c518430b81760342162cdd10afe05645aa42b190be23aa155c51b06be0c841dd839284d30b145b942558f0a06cc158413396ce01340998c2484232dac1768602841b21f443a860a83fb152c5b9418b9b7a2b7c21c8405147e0a340c5413182622df20accd8702b1062e420836e82df125424e8486827f36f43f5840f088a05ba08dc439169104165b9811b16d604142eb8b70820b2d9c74c87091b7a0c040ff8883023637f45988dc51b0e2dcc5b882b71ae6176c5b48689027e2e4c120852b041a062c12a86730812123c08287251f3e19cc5b98b6b03fa16bc7b18ed51dba2d741bc82110b4611741ef82688423084478989a484d3) (ReplayFast.packedGroup 6 0x92c13140e796ce04fc016884716e616bc11a8b6f0d5e3a141058f631d321a245b880e31e26361c1768a7315e2098c5f88d730606340c15482f516f2220c1ff80e714b6074c3f482730eae2e1a0e9cee91daa23441e681d2849716ec19841d397722e0c0e9423596e22dcc2eb815c84172dc45b98b6d0bae05720f3c1e7100900b60168b70830f05ec13041339ba205dc1c3413196ce16bc09784170415037e1ef85d881372bec209809a80db048403640bb804e187204ecee91daa1f2c25681310cfd00b605d835f005a2dcc04e85af08c2118c2f385d716ce061c43682ed15e213bc06f83128183032c54640bb827e2dcc2eb809d08c2118c2f382af16d204cc22a8b6f089e11245b68b1901823d8c0168e851bfa04fc5b78ac91b0e35cc1818b690d121bec44c88831daa187c74c81a516620f645b98f13017619cc2f58163046a074c4008b5d15f60f342d48b6681773ba42ab81d30f9612b477e8eff0fd6103c77889c1147602ea036c03d078201b2121c949084908d62228a3c82673744099422b96ce340c41383d683df0ddc2df85dd0b923dec3ec4133826605da0ccc4370cf902765b985d708360f7c1ee888d102e0bb45b3407986c60c6a016cb730bae08ac5b9821f16da22bc58c89d90bae1abc3ac8b6f054e16b43b0809d153207bc13a8805005a01e4320829703322d9a115cb69055e2e6210ecb6f0bd211041d98c37096108464ac87a484172d9c059875f16cd081e76a8219100207c676a87cb095a15640fa41ed96f218fa053cb6d0a3a05b405387d083bb07fc6c3889d03b907a64f988e513b225244e941df9a0604746c38b6103bb126441d8af283af21a44ba41d396de3de42e4860a833329cc0cc41d196de14f432c41b193b20e0a03ccab30eb212bc40886b7036601e20ccc29f01660bb43df84c303661d4a056c13b0159064e4c484a5110d062657d863708a1061e5b380b317d505de08e8d8716d235cc3448b7915e504fe5b8808f05722d9a099c2b91a01046e5ae833f09f9043e23f8b70820b23c44e440fb9ae60c0c5b4849316ee28f421c84130b221eca073c71d07b210e4209823507fd039676a838081b3157c2df400380062dca064ce99172615ca063c13f152610e4209828d021d02ee55780e481732bec0bb85f4813717d457d811b1225024e2df85dd092a1f62048c91308a101be76a85f51de20642033cf79006100e62fa80319de213f44d2806680072d94037800316e2175c5b580390d2a255c018834700021dc418a82f1104a217c2d789dd17da2b2453c884714fe1f4c43e837f0eba2f640be81f103f217343a78a170a161524478843706823074049406f80722dc45b481a9047216bc5b2800317da1a544a5884709b21e5c5838229045e10b44a782db03a6024201ccb6516e218245b28b710006175c01c8b6b0f0a217c18a887d13ba00c45b688250b9a01bc082803116ca2dc400185d70b5e2dac42f85b316ce02545f8869b12962b2453c81d1148622843ae8ba280df2d944ee82b504aa1fb201cc03916ca2dc4304406787b6225c1cd8b3b0c4901167748a5b16ee155c4c7873107fa0c1c1bb85bf150a26943e584ad0fd6103c77882130c8a2bea01ccb7100063b542eb8dfb19d607fc6c3855311062cc42d7857f0e1224bc6e8803116da17247b18d750bb62da45b28b6b1e26172c2e88bed1dd21a544a588471592000456384d9007219d4470804516d6039c5b340459b7a1ecc51e871916ce340c2148a43032619240658f790b6e08742008557131e1cc41fe830706ee16fc54289a50f9612b433f81871de100e60188001020a039c5b3400380062dc40ae400396e22d9c02285af15da07b4033800300ae00e2001cb6512962d9c02281ed16e216bc57680670c0a08a42c6857b08c2113c586803116da00e476a8ceb0e1201bc6de83010cd61ea47bc8a670afe120c6e885c91ec63ba40f881f903d22e041758dfb050e2cc41cc852b013613b47898d030172000c59f82071ae6092c31784931226155c56580c681730bdc04a85af0c1e2c1c21183850192156c07c840281372d9c0228a6703f20bac0f88b710b5e2bb40f680670af6113c5b68783006200e45b289dd04d6025417b882f0a1229242b385fd186614e42118691160e2a2c2fb403996e216bc576809516d208e429281a901360f7c1ee8417086e0ab401c81d303b5026e5b4809505ee20bc0f685af0c0a2c1c586858d045210ac21181de80cf16bc43c838f04520f742308584808b01144a58b64808b2d9c0228b6d00ce02e45b88339013610a404a85af0af6228406583410176174c0018b6513ba2dc40188ac901b20bc45f8813315d600aa06ccb650f0a0c5205dc78516ca025415840b996e20ce404d8429012a16bc17680b704c602e41ef888d057608a44aa85e5025d02e604a85af05da098c5b8841b0c0a2b3c11980d8813702542d78b6b05da098c04d83df111a2254225822908c6255204dc5af08361814231822914f9019e5b88b6513ba02542d78031020a000453c8697163221ac3ac80b90f0a138c52c837b0866095c033809a817302542d78b6b05da098c1158237017602e42f2895481370cf4240404596ca27746758d870aa607fc4418b67012a16bc2bf8dd100622db42e48f631dd21c245b88b691aea14942ed8ed5008a19d41af84290672))) (q (ReplayFast.packedGroup 6 0x37442d081df1662187c41983d90aae063c4c785a282132db4000802d16d6138c4a4845f13e60794149868d0dc20424095c8f109ed0426462852500822db458c8ac90f320e3422c8323141a265421d876508de01d41984073804e00040168b6b011e17245b98ac91daa038c7428d871bf62da46b986890f0a215c5bf83030df6279c6e885a116ce340c22f863314f223bc32e8177166204cc77482e30c2e187c1ec88470b5e155c2fa81f510ba3c4c16d8031085a1272013cb71004e2dbc0398a4316cd01ce5b3802700e62dbc5b985ad08aa2524013853d06be2db458c812f008214941b58c310fce06b42e885cb1422025421481d102561f94084845901021ba430d83231316277c39e865b059a0ef20cacdfb05ea220c59882190752227434a8cec825f009c5b98f131ec600b45b5808f1b0e35cc1818b690d121bec44c888316de11542d68d0316f20ffc7428dfb02660ba407183d90cea19cc76a82190ad2263c3c28b6d129214f47bd81a315f62d744d281d1025612ac54280f9086a1cdc1fe830706ee16fc3fd812f04962e8411e8194834709f434a82e2804f009c5b841438f562fd2013cb6716de110c01341318d2a29e41b8402796da2dcc013809516de16b40168b6b02621a5442c89dd148209544ab880d0ef618ec53f8a830346027c0c08c1d040d04c60a18b6d1ec6009c0d38d03005a2dac0478d8719da154c6ba882716de3b546fd8245037e09d40168b6b011e361c67685531aea3c4c77488271d323dec5b78ed501c63a146fd8245037e200459883d9031e155c4d28379150a1cdc1fe8131060d082e7428e9910023ba47bd8b6f1daa220c59882410926155c0c7898f134a2a1439b83fd02620d9a103cbe9040d04c61bb85bf0bba3e347c787fb0fb213440984143804e3c4c0d3802d16d6038c742808f1b0e37ec681895105ea050c59883d916da00b4123820b19d9091e74c802d1bf62dac0478d8716de2dcc22a85ad1a060bd44a881431662296c08e8f6316da3ba47bd8ed516c20ea426a8801031e0a4412389a506f23bc4542873707fa0c1c1bb85bf0bba3e347c787fb165a1f62013cb6f0886009a09fc77706a6116c5ba402784ae35d44a48827034e2dbc76a802d16d6023c6c38dfb0d2a33b42a98d03037e091413a802d16d6023c6c389490d2a33b42a98f1316da2c647b182571aea19cc41381a716de3a647bd8ed501c63a146fd81bf16620f640b1898f048a200409f8f7b0ce63a140168b6b01c637ec4138d7519da023c6c38553037e2cc41ec8163131e3a645b7824510023e347c7866d0ff613441e68afb16ba269409b86f7004e37441eb413f8e620ff418383770b7e2a144d2813f16ba2bec0c484390fee37441eb42759662124a122cd75005a2dac0478d8719da209c5b985ad1bf62f7c18784671b32366c10b82450b1217441be890d15c203a212bc9490ce6069c5b78e991daa00b45b580e31d0a023c6c38dfb1a06047417a888316620f6452d8f130d2a33b45b083a909aa20040b1824b088619cc5b78b730b5a11547bd8f63131e095c5b78f8d1f1e133c2688435059e06545d042578e62091c1fe8b5d0bd9092e0168b6b10ae1e144f989c9078a23bc4768a58848f02545b98afb07a20f541aa8ba10ba20e12121c7cb134a2a1409b87371de20ff457d8307080a10c41bb88290b7d069e74c8e85005a37ec5b5808f1b0e35cc1818b690d121bec2d08b3114b6038c1ec8b6f1daa340c099880109260a441218b6f0886069a121cee9031e3c4c4d283db046a110c7b1423596d23dec5b78e85150a1cdc1fe830706ee16fc2ee84fb0fb22db403782e30417095453c87ec834f25243398e85005a2dac0718dfb011e361c6b9830316d21a2437d85a116620f6474c8a5b1daa340c099849310020a446e88f7b16de2db47b18f130d2a263c67682e3045617d45ae81a6840f230c459418f90023ba40c741e796ce02541788c0b10b905ee5b3809505e2217419e817b0f3610d4464829483cb277c1a440bd85e202540d880bc83a73bc401885c905bd067e228819f05c506c602980b11821069e4d28a85026e16e437b83fd004e15b20cfca79087904be4a48b1916d21d64435812e83372dc428a85330a1d0656122864a81db1a1c076418f840e063404e4157812a304a09fc195031e07d42098ed50f962d747748afb0362055a098c8d10c8504be4ee861911f90446029851881cf2da46b981e4817b0e5c14440b788660cf2016cb7316e200b45b48a7316cd00b60738949005a02f405b8b7106be082c3ac88570f0a2c645b985d7025e11542d6824702e615d42c18243062e067c358829d08760444349813e825f2dcc05e8b71026204ba09fc8bb033504be5b3846308c204bc2f2807d0dcd04c65b78b7316e2175c05e8a03041600b40738949016e0d7c3ac88570f0a2c642d7841b12aa0f741ef83f307ea0fc444685c1183e0c7c1688243062e067c35888ad0b8e201434988bb0335044605b875910ae1e1458c8a0302e60b440cf86b103cd039e5b9802d017a211c07382ed16cd039e05b8b710bae04c408881c1185902f65b980e70b5a2dc42eb84550b06119c22e884707be223428285330a762d9c55182ed0e361a7405e8c1281cf082c3ac802d10ae2c645b784e30002039c22f88c516ce0a4c52c82ed0dc2069c04b8433137a) (q (ReplayFast.packedGroup 6 0x16b457d8ead1d5e0b3c4fb89790c21032621b825c80cf019c7b28b6d005a2dac0478b6902f63a647428dfb1b0e35cc18186890df616845988a5b01c60f6476a8dd1004e340c099880109260a4409f8e85005a2dac0718dfb011e361c6b9830316d21a2437d85a116620f6474c8a5b1daa340c099849310020a445b380671eca2db40bd867308be0324171812716ba0de4789810c827f3ba40c7894b06f23c4c67682e3134a08ac093813f1de20b7a086c9a5021a3a1476a8e991002049c5b88b6d0892146c7b2802709f614041fe830706ee16fc29a88970dee0fb456f84050f9e11a2086cf79150a1cdc1fe830706ee16fc2ee8f8d1f1e1f6454f84df112e0f342b840c993e61fb4476870c80cf00b45b5808f16d2215c0bd8ac91d0a038c6fd8d871ae60c0c34486fb0b422cc41ec87851daa374474c802702ee138c2e480011dd2211c1ef83dd17c23c4c05b81a7053218cc32e85db05122d9c30b83a915e604340fa880101922dac5b4878513ce0b8c554812700cd06fe0b187cb037d05ee013817b1e263ba47bd8e991d0a00b46fd8b6b011e361c6b9830316d21a2437d85a11662296c07183d912b2252c68181a305c604cc2b1806f031e0a444d283db16761cdc0e88234816f1d6458c8b6b10ae1a5c12a8a790ff2296405b41d187fa12540e8417b804e0f741ef802d16d6023c76a8e8501c637ec6c38d7306062da434486fb0b422cc41ec867316e22dbc68181330926058c74c880116ce16b47bd88570f0a009c4ac8f130d2a0b8c0938b5d134a0f6c0bd85270a360c5c7b18137048e1bda0bdc2671daa3a140168b6b01c637ec0478d871ae60c0c5b486890df6168459883d90ce62dc468181330926058c74c8801004e256434a82e3024e2d7478989a507b63dec12b834913be05ec28d83751ec63ab42b8813682f700dc5b8836516de16b40138b6912b2092c5b7802d16d61e14337838d02f6279a133cb6916e2009c4ac826706ca00dc1c589df0691099e0168b6b16de16b442b87850512060453f40bb9ef62dbc74c8e85150a1cdc1fe830706ee16fc05d85dc84c73dec5b787cb134a2a1439b83fd060e0ddc2df85dd1f1e1fec3ec84d10c85095e5b785ad005a2dac42b87850512060453f424795be27dc1e642458dd610da11fcb7108c617e211ec3a103ca0e32103cb5d134a0f6c1218495006101ce1ed8b3b073601ca0dfc98f134a025e3988a8500e70ff40e84027804e2dc2012c02515d1009e0138b7308920122013cb6700e6025c2148095005a2dac5b985af004e254c4ab877b13ce0bc419e885d1796027c02680c0804f025c5b985af00e6009c04a842914863de445083051e26081c1878339047e01cc5b98097004e02542148a431ef222841828f13040e16bc065802d16d6023c6c38d0305ea04744138b6d0b923d8c7748ed501c63a146fd878511062cc41ec823d0ba2172c0ca8557131e1cc41fe830706ee16fc54289a50f9606fc10783a900da227467685b30ba908fe594877716bd08f60398027012e02542148a431ef22dcc45083051e26081c1b5874516521792103c02d16d6023c6c38d0305ea2db42e48f631dd219d476a80e31d0a37ec5b48785110604cc598821905d20f64270898f0e620ff40df89a503e72a140e8c5bf06ee0c1a0dfced504323ba40c787cb07623bfc56e89c113760ed204bcb73012e11240244097804e2db45b98073037e2da40e88bed12920d7c0168b6b0692025c39e83a112b5025e0168b6b09c62524184834913ce1b8439e82f1012e0e8c1a641d196ce01cc0df8b6916e60dac3a28b290bc906fe013802d16da2dac3c289f300020b6c4778b7e8347340c6c38dfb0266068a039cb7300e61124024413f9d0a3bf477f87eb081e27044dd8aaf0982244c280806f0a6a1892081cafb1d5a0f545388aef02060a3a095c041000200b45b584e31292117c0bb81e50526296414d869b05a604ac2248877027e26720d3c75916d6215c58c829314b21fe43468433067905de3ac8b6b10ae00042718b191592117c462829314b21fe434686e108660bc404b887f04c61b4c1334073804e2db4000802d16d617242718f6316e62b2403980410212211c2d781a711e20d8c78982db16ce10b418e8c07104e0fe41a081bf12ae0bbc3bd865d047e279c2a582f110ba05dc04f8085162a0d0c4598611025e0d144f28389064e0c920dfcb73004e2db403981090b5e211c0d388f105b610b41fc8b67104e3c4c2e48f630d2a33b40df8b730b5e0c3c0168b6b08aa05dc23289e70a061e145af41bf9ef204ba0d3cb6716e6009c5b68073021216bc0168b6b108e00042e484e31ec6209c78981a71846255c3bd8a8313ce30741fc81771ef204bc676885911d608dc18741a7804e2db403981090d2a33b478988270b923d8c0d38b6d00e600b45b5802703ca1e64191810916e60d244eb89db0d2a33b41e18f13104e149402080011632115403a81bf0f2a303c3c9878512b61dec52c84a10d1a0b7422c841503e506fe5b68075005a2dac0478d871a0607fc77485c91ec63a6476a80e31d0a37ec4f38dd10b420bc443a887d03be2cc42a7861f10660f6446a8557031e35d44c789a50a020ff418383770b7e14d4037862d187e18320d3cf79025d05de2d784a910b904be0168b6b011e361c0ff8ee91d323b540718e851bf6) (ReplayFast.packedGroup 6 0xf7c3c28067010a1a7a05ecb6d0d3e02160238b710a360d7c0418027016e2d9c04a842917da17442e58be105e206c442e833d1796105c04f804d013210d414a850b0296021413f896480cf17247b18067005a2dac42b8b670f0a02f434f40678a02019a05dcb6708520f745b786ed097e13140c0841711861ffa05bcb710206011c5b38b7109fe0d7c05b851b08921d444aa862308f6162c32a83bd073e0b9c5e540b7804e011c08485c9005a2dac0478b6907be0f745b38ed51bf6361c6b983030d121bec2d08b311d0a340c0998219012a3c4c5f080e307b23d8c0648f79016e3de47b185c916d6138c76a8dfb1b0e35cc1818b690d121bec2d08b311a0604cc10c8f130ce6058c4c7873107fa0c1c1bb85bf150a269405d8b5c816f3ba42ab898f0e620ff418383770b7e2a144d284ad1de202dc171845082132dc45b384ff08520f741af8b6f0dda12fc3e081810a42105c46184c50ffd040e0ae8b6c81932c643ac802d16d6215c047878516e20d7c22a80750f8205cc05e879f072213943548a5714c21592039c8010f962bec4d28ef100e502ee5b58b690f0a11440cf82e3101e2c72055cb6f1ef613ec04b406787fa3de40f9404781923d945b680671daa374401389591d322dc40168b6b01c63a140478d871bf62d9c6818827023a168459883d914b604242e585d10ad61a547898ced16c2077426a883310020a444c780ab0192009c0338b6d16e214940208129008e231433989f301923d9401381091e263a140168b6b01c637ec0478d871a0604742d08b3107b23a6452d8ed500ce256434a8ced16c213546e88b67104e077441988010522263c2b58b710ba2172c2b08b6d0892092c0818b5d01760b7c778896910920f7c1ee83ed0eee043428083fd060e0ddc2df8a851ef21bac09585251ef205a45b38b6d092214cc2538489090e09842a6832103aa09ec5f9833a825710dc3dd412987be0f743bb882c81573ba40c7884707be0f744d2877702520b7c7788afb07a20f5421c840514e204b44278b7d01561752094c20f109d04365b38ac9025210745f183cf141a1372081cb6d0892040a084cb7101922db40ae40c9805a2dac0478047000217242718ac916e2019c2928041004e2564064884707be0f745f08777021215842e585d117da1a54676810d1ec620b45b588470f0a215c0d38a7f11de19740a18acc821b3b54742802d16d6038c6fd808f1b0e340c08e85a116620f647748e9914b62d8426a85571ba22d9c41381dd1066063c0138f13134a0f6c4008b7107be0f743bb8be10a4a05dc2808f7907fa0c1c1bb85bf0a6a01bc0868b6b0f0a215c0d38a7f05320604511410d9aea18b409f8c3d1de215da084c06716e2009c0168b6b011e0f7c1ee877717c2211c023800109c62b242928959021a042422489ad03c20584478818512aa11ec1d38785034e197456687ab0fc104267b181091ef2009c0648f13008e17244ac869519da05da086cb710a0a14241b285e48213019c5b8802707be0f7412e88df086d0326023806716e204ac08440bb9e262692023c02712b22dbc7bd80bb1e2605ec0338b71004e02ec1ef83dd0eee3c4c7748b6f0b5a11547bd8ed512b23a640168b6b01c63a140478d871bf62d9c681811d0b422cc41ec8a5b0d2a33b45b084d50aae04bc7b184950dd6105c4618809008e03240868030825f3b54742802d16d6038c6fd808f1b0e340c08e85a116620f647748e9914b62d8426a85571ba22d9c41381dd1066063c4d283db10023dec5b7812f1f1a3e3c3fd8bc504c505ee5b68f6509f61a54676817796ce209c09740c99dfa2ae41f482fc81772dbc05d8b6d09f63d943398b7108aa3dec03385251daa374474c8027005a2dac0718e85011e361c6fd8b671a06209c08e85a116620f6452d80c90ac22844789816919da2d840ee84d51066058c400898f0e620ff418383770b7e2a144d28b5d15f628fc16782c711be2f22064cb6f01762db403380c9004d051e1a58dd11d0a16843d982410c3e06fa064c0c916e104fe57d8147024d03261ef83dd04ba1ddc12240bb8ce62dbc5b8845500ce3b54013813f1aea03242b08a111e2602ec7b18b710a4a010446f882d036a288a05dce851d3200b45b5808f1a0604746c38b791bf62d9c4138dd119da077c419880101c6168459883d914b613540b18b6f0b5a2dc4013898f07ba02ec4d28b5d15f63ab475782cf11be27dc5e486108193019c064802681773a1474c88011ef600b45b5808f1b0e37ec54285b907fa0c1c1bb85bf0cda08ac0c480ba80e7225c03940c996de2dc446f83df07ba032209fcb671d323a140168dfb16d6023c6c38d03023a16845988a5b01c60f64413867316de16b45b884551ef6019c76a8dd1004e25643c2824b027e28442e585d11e2633b45b081df106613544008163021a05dc1038f6312d20f7c1ee83f30eee12e43758417086e0a6440483530cc21504259854b14b21c04178815713f505de5ae89a51d0a00b45b580e31bf6023c6c3811d0b422cc41ec81630f0a2dc45b784551ef6009c4c7824310920f7c1ee83ed150a16e41fe830711be0ddc21b85bf06a6131c2a08f8d1f1e2b6426682f105ce2df4504890d148a20a209fc02700ce2dbc1ef83dd04ba23c4196410d9d0a3a640168b6b011e2d9c4138dd119da077c6fd88331002)))) (q (q (ReplayFast.packedGroup 6 0x28409287f10b2e165407781a0814f2db42c7844912822da40d680a680d301a4606812d16d1037e1e083bb00d1021e5b6802d0b1e11241a382cf0a3a021c0b682831561029e1a38b69059e029a066c0cd049102d605a80de825b2dac186895c801b0034032412b971e0722086c10d16cd04a622a8b6d0a3611a2091cb6500ee0262090c7cf082a2a6208bc1211195043609088cc80d3174c167832f00d1042629182c880770b3c0d485f30075007e00c801f004201a2063cdbd018d040e0a98151029a0524020859a81eb2d9c6818827032d02ce1af887a815b16342c480b2811b1a245b48041042e366c6cc837d187a1544486867d00fe09bc04684110159039e5be890d0792127a059c421084d02660328b7116ce0b0c05985d70c8e1a742f780990386118433140e385860fac3e140e18b561d22064c58f16f236f46e884091342062a052cb6f08aa0292051c21b0145023e5b6808f02d60992060c5ad13ed02f64c485e317622db423681928177010c5aa40ab91060902016c02d00c902a616c8d870d1207b2052c35b0969028e2bf8bc0813f1e143ca8ba4813b2da416780410a4a1d04051819903b5025e2c785a6811f0294054408794e203d413b402d805a023c5b5406580062d944a489dd13e6273a02acb6d1ec61fec04b40279ec62db474c84930f9626944008afb1de2225c29a85b907fa07bc183400d96e22d9c0168b6b004e00343c8879305de276447289ca807314ec175400d805a00344f3400f82363bc44d28a850e6e0ff418383770b7e0c2c2ee400d85e2003401c80550b5e025421481b11796013442e833d013e03041ef84170bca026404382a10b5e0cf4060895905e22f2c01380ab00ca14740078561013a121c54e83a5054901960168b6b0b5e0cf4060895905e22f2c3308027181e2da40a780648157009c3578b6907560edc3f3409d93b209642d889ca80cb009c4ec802d16fe23a44e540558666009a027c2010cce2dda023c5d10a8610ba01cc02700722db422489610091010e6c380e6807300b45b5802704be00342e4808f09c6013c7bc8065012a16bc77488e50cca361c2798dfb1a0604742d08b31087e3a646e88c0f104e02ac02a851d1daa09644ec80010c720a4c60e8ced0c62197444581df008620cc5c9849309c23c4c4b080cb07f20d0449b8047041a00e202ac0ab001a17240168b6b011e138c013804f1ef2019404a85af1dd223943328d8709e637ec681811d0b422cc421f8e991ba2303c17888271ec63b5412c89d9163200043578639052630746ba8ced0c6a077c4198b930926138404e862d1b32366c61f80550a5e0844567409d9d322bfc04e83790e620ff418383770b7e2a1478989a4815700342e4804f1ef201947748ed50179013e006806501562db422a80950b5e0bc402780b102ae21740fe858f10fe20bc2e8823104d603840b740ab804e2764178802d16d602541cb85af1592239460784e300ea09644578b1900020a4c14c86350c62197420b80e306b210b4415847108d61d6c47b8a5080cb0ccc013400d85e22dbc05d8095072e003452181b1082d013e1788095072e105c024400d817602545b7845505e200345b680ab0a3a03242e585d1020602c40ab804f004e276447289971635013e02788ab022e048c10e80d70a66161c0324103801a2db45b782f1012a0e5c22a8417009101962ff816900ca0cea064c00d16da2dbc2d68208815700345b68f651daa00b45b5808f1b0e13cc6fd8d03023a1684598843f1d3202ec774802716d20a7c09984930aae04c478982e3131e2bfc05581f11349003605d809516de11540168b6b10fa21d4178802704be22bc0068f630192172c2e881030162042401389d911ca265c58d410995ce013c45581170cc2048c10e8c150a8214cc15f84f103f60d04152884312b22932081c00d1ec60bc45b78095072e115420b8048819300347b18b6f0b5a082205ec02d16d6023c6c384f31bf6340c08e85a1166210fc607802716d20a7c265849702660b8c32084930bea07d42ab87cb1de20b5c1ed873107fa0c1c1bb85bf16763c4c44b400d805a2dac013808f017602547748b6f08aa3dec17880bd0192172c006802713b2239404a8b6f1636136411b887e801b2b9c0718029001a0044058811706a620bc60a40c9805a2dac04780271ef602ec77480bd16de115417880c9001a00440818959023e2b9c014825c82072dbc22a85ad06a9038e1788095072e16b420b8891015e079a064c2f116de02541cb8418817b2dac12f8ed51b0e13cc6fd8d03023a1684598843f1d32239443e8875181e2da414f84cb092e04cc1718ab30c82124c57f85f505a207d42ab81f11de21f1c3e2837905ae2a1439b83fd060e0ddc2df821504f224a205dc333004d02de39b81d1026d011e6ba8046810b2dc44ce80c30f31009e0138b7280cf0e8439e8348808f20b40168b6b011e361c6fd862d1b3230fc10981cd039606da013c02716e2011c033808517da2564292804106be0f7c1ee823d06a50216013804716ce2dc4033836b06be08fc20b4073843201ca033c02d16d62da43c28857017a009c742802d16d6038c6fd808f1b0e35cc1818b690d121bec2d08b3107b2215c05b895903463b54023867516ce209c681819502660ba41488afb02363c4c4d283db16e2172c2e880bb07ba) (q (ReplayFast.packedGroup 6 0x5cc0868b3114b636f42bf8dd108a610fc0748f790b9617445f68f13009201642eb803b06663a1474c8dfb02e604345988a5b1b7a15fc6e88453087e03a45b789490ce63de45f6804100fa021c0d4802d0b92026c2e585d102e614dc4fd84f90a4a06a400f82cf0b1e05b4081824e803f3d8c02082cf1e260d24601873d0cde007c16785cb0ba215742c48b7d040a0be40a885cf0fa9007e00f8ab1040610140318b770ad205444c785450e62167c0a4830f0f2e16fc4b489c4809335cc0ce816b1002124c148804902e636f42bf8dd108a6175c01d810d1bf62cc421f819d02d6124c1998e851d32296c400829117da3c4c03983d50a6e145457d811b134a1cac06c813506ca06f428540738b96174403981731b7a15fc6e884530bae00ec0868dfb166210fc0ce816b09260ccc7428e9914b6200414880e91ef22dbc2e585d11e260f4457d811b134a1cac05380b7026a0d94095407393f616bc423879680932d9c0ac89130172046c4d2872b01b2163c4d0804907da1f3c51f807281b33de45b780b796da3d8c2e4814c814f16bc4238796813714944f98949020901f60b98dbd0afe374422985d7007604346fd8b31087e3a641998e850e120aa40b5880114b6124c1488b6f16ce03a47bc85d11e2616bc423807d02e636f42bf8dd108a6175c5088ced021a37ec598843f1d321c24154816b1002296c24982910d12361c0748f790b1e26841288a3f15f6046c4d2872b16c21024039407d96da3d8c2e4898f0e6205242df8a85134a05ec08d407395be1bdc4d180b680b3175c01d83331d0a3a646fd81731b7a03a43398f7916de172c2e88bed16d235d40a1815702d620045b38077014e172406c81731b7a15fc6e88453021a2cc421f8f130b5e3b542498163131e1cc40a485bf150a269408d8afb1d5a0a1c423809b0f2e123a01dc1731b7a15fc6e884530bae37ec5f68f1300063b5402c8b691aea0b3c18183010cd62cc421f807302e636f42bf8dd108a601646ba8303060219ac2eb8dfb166210fc5b48ed500063ba47bc8b6f0b9617445f68f131d3219945b38d0300ee0b640b584930aae029c2e481131ec6263c3988525029216fc54289a50f9603943f5840f041e2de401d8d8680e73a140ab814302d6051c04b807d1ec617c4039414782e63b540018f7916de029c2e4813d01b303647b141439aea0b646814113932e2c92053cb69059e2db405380d980920f7403d40739dd2124c2ab8f7916de3a64742813d031e3e347c789a5153e23441e6807280b305cc76a85af1b7a15fc6e884531ef22dbc2eb8dfb16d62fb4789805909b2265c2c98b6d1ec6172406e814080b305cc6de857f1ba2114c2eb810d1bf62cc421f87091daa16bc7748f7916de172c2e88f131d32051c592817317da01241ee858f02e2000c4d08dbd0afe374422985d7021a37ec598843f1daa3ba47bc8b6f1e263a647428a5b00b20dcc3bb8d8702b203ec0b089130aae063c03785f5134a2cec0a1872b0e6e3bf477f88d1029227040c680d880b33a140b9858f02e2146c6de857f1ba2114c2eb8b6b0d2a33b40868dfb166210fc76a80031dd23de45b785cb0ba22fb47898e9900b213e41b2843716ce340c09a83c715b6209c6c3812f04d60a2c0c28ac9022620040c78349020a2bec2948557134a276c4fc856f028501662eb8dfb02e61a54676810d166236f42bf8dd108a610fc7bc8058828f2db47b185c9164a3a1452d80fd0726211c3cb826d04e609ac1458b770aae263c39881490b7e2a144d287cb1dfa3bfc46888d30eca1d520a0ce85000605cc6de8b671a0601dc4a883010cd62cc421f813d01fa05ac33c8aed05b210dc6b981f910a103765b68c2311ca22bc55985df05de18f40a780dd175104f67748e990926063c2ab814a81fb3a1477481731b7a3a646c382a9028e05ac77e8eff0fd6124c400818f1382155c1bc8a3b02810166742851b02e62fb4024858f0006268476a85d71bf6172c2e88f131b7a3a64601806b039228fc2e183c702da288c6b98037110206741c5866f08fa11cc09e82951eca3e3402c804501fa0a020bdcafb02ef0f441ea840508720e1455840b7967602da0b9c00d16e501ce4008afb1de2225c3958b3b00e61cdc24a8603029105ae6e883b882d30eb457d4167885a239a05ac0b5013105865b48d7306060aa43448d870bb6086c162415f96ce340c413853082af2da4167815f11fd054e074800282832bec007413b96de16ac22a835480bb16bc4aa8789082e06e40be805d0d8d03a65b2894913e625ea016c02d083a28445b2402d93e600b45088b65059e01f403f81e9129203a425189c881d314940d48203122a078c21b816716820e32016c02d14222d94074813b0282147c14a84a30659054613582e48297263c0a5414d8e6205320a5c731029505363038148829718ac0a4411382260652096c12d0739052609683fc820b041428541438e56074a01dc03b16d104fe1a98b70826f05fc0f5413588922f3a047c08f068d045e08b8b64826717ec5b54025804a0d1a084c5cb0211011e17d8046814736f405141319ae602a2097cd87113a04d2096c377060d0456314814b147d043638481ab0cd607fc180802d1b7903be02b881481431ddc427408b96ce0254214810d0ba6146c2ea854b117e0b9c17d8661030a022c08a87e3181a) (ReplayFast.packedGroup 6 0xd2443e89d9000900ce3448ac91b0e05cc6de8e99063200cc1e68d7305c1016e7bc801f02ba017c7b182a9107203f40b584e9092607d42ab87cb131e269403a402996e201a401c8dfb001200043b88b6702a625240f486951d0a33b403b83e305421d9c3a78a1d086e00a422a805b00162b243008529000900a676a815300ee007c0ae801f02e636f468189510602054c413819711062cc40558f1302d6017c6c3868916c200a2002c5d10072054c0b98c030692275c00380050d72036c03e4075803e082406c406996e22d9c5b68449132e1a540a98c030692276401bc17316da163c224841f17421cbc03583dd0ba2007c094811711860f1c1298503039100265b88b7302e636f40ad817506fe33b4384830116ce2d944138d03032e220c2238b5b1d0a0a6c789857f1ba21ecc5e0843f001200dc0348b670f5205cc5b38b730b5a27dc22a803716da17247b1829b02b605d41bf8b5b12ae02646fd8e991d0a2d9467688271a06374400488010afe36f43848301032e220c3d98bc114b6111c21f8f1310d2002c48980050c4228fc148898f00c101a600f805f1b0e1a245b08ed50051017e39f85e500e900de5b3829b02b605d41bf8b5b12ae300c5b980991bf63a647428b6519da209c6818dd10012200478981730b1e26840ae85d1003e110c27d806b147e021c0448785000e140c1298436800f16b42c789a10a36107c0e483c70b8622fc0b6847d094e017c1c58655021e01a401b80f7079207141e58335038e2df43db822505ce0b2c11080068113107c17b844d04b6223a043c1731b7a1c241808447032e220c2bf87b3178210fc74c8a5b07de0a447b2898f00c2244c434862f010e35ca030ce9915be151c08d89a50a0205242df80610a6900260b98dbd032e1ecc2bf8a3d16aa37ec0048868810b3d8c7898e991002296c148898f02e63ba409e818f1ef22694280803b018e015203acb8d0cc5016e5b884550a7e139c0394039816a054a016c78907ba01dc02d402989263d8c74c8b9302e615fc0328dbd10020a446e8898f160a03644d2804b016a2b42005c17307c236f46c3834b001601940fe846516da3b540148689005a35cc18182a9110601d434a8ced0bb6028c21f808500ca05cc0fe8b6d00522d9c1f0869519da00b46b986891b0e057c01c812300b102160af8084807305cc0fe8f6300ea3c4c6de8d8700160d2c5b6802900ca00b46b983030552220c34485db014610fc76a84931d0a3a6452d88010522263c2d6858316ce17242fa805502360cb44d288f10a02066c01d89a3012a00e456f83d1070902167898e851d32296c5b380651b0e3dec00780b507da0b8c3e7806280eb2584232402d82e616b42c1859307c20b3c46f869516ce01d40f488e501c227644578a99085a215403b809508ba04842f885bd005901d61f0846516ce1a5446f8075118602bc51c80c5010901d646f85ad0b0616342328ae300ea0f7c21b4075808214941678c310336141c29d8c15039e192c429823317222432014cb7100ca2d9c1f08b690d2a237c16785ad0b0616345718077012a106422e8039036a02c401a80f3133a23c40148075023e1a1c04e40758b8a046417381250a1901465b382f702ce014403b80950bca0172004c2f316cd00165b680750b5a09bc15185d7004601cc5b58b67011222fc0048ac90f0a0cf40c28a09063212043f18529000a22b453a893d0fde2c4a03ece990bae008c1998e8502e6012440080731b0e35cc2ed86891bf636f4384830111062cc452d80ab003e2d9c3398f6316da16b478989f7081228fc310804b00c615a456f89a51ef6263c2a385c90a02018401d40639d3220047b18b6d0c42012c14889a5131e2a1439b81490b7e177447d87d9080a2b7c0314073803e1ea45b340638a8e018676a89a28097046c76a812680472d9c2eb801f0046012c0b9857f009237ec6de87090602220c59880ab00aa244c6e887a902b101666c382e2801f3a644008f6316da04f40b4800e80ab3c4c76a84931d32063c4d28f631dd2155c4c78b6d0bea3bc40078f7b0b9214040c8803a801f124c74c818f134a3d8c7748557131e2db409e8055001e3e347c78179054613440fa8a3f004d012e74289d9069101266b9819d1bf605cc6de816a80773d8c29a85bf0259008e34a8b65059e007c46f809500ee16b42e585d117da27dc02c8f631e2605cc6de85d70d2a1c241808dfb17da17442e5801f16ca008c0ff80ab1dd23b544418b3102d6124c2ab898f059e02542d6801d081e0cdc01d804913b2283c08f831d0b7a0a940308561017a10340aa804a80c3025419b803b06b62d9401182cf11be01dc2d68891054a00d40da80b1081a03dc06b851716fa02942ad84b715920df40c2806105e211d4330880880c32b2404a8b6516d60fdc03087850fc21984573406183b208b460180ea80b310d4030811f0a4a010421b805914460a242c98015064628b451c81070c260fda030cb65086a025403b8891006a02c46018852805b00b414a405996ca0b3c00881b501622f24600404b81020932024c4391dd23c4c74280268077108c20382a4804702542d6818309b6008c17b804b00c209ac14a833704760d6c07c8423187500ce0da8525086e202451086610e8d00b65b384350512230c01980ed0675007e76a85d700760ccc7428e991bf6))) (q (q (ReplayFast.packedGroup 6 0x3c4c5b3803116d2010c48985b7009e00a44c780d9134a1f2c77f834912de0372018c339027d00be001807716cd009608e847705b100865b8802116d2237c0128b6700060ce45ff402596e200845b488df00060b3c5f685d713b2001445785af0022008c472884712c2136456382db16ce164c216831d00ee03045f4889111860cec01a895d0dc603cc36f898080432dc45f685af0022000c0028785156600845b389611485008601188e51116211c4b0895309b20bbc16d8b670b260a84216831d00ee03040fb889116ae02c4455833a802300445b3400986be146c006858f1342001400c864f007a0f042f084790011004600889d916e211242c784d90691004e19084bd0915004676a8013001a000c03b8b71086e3a1410f8dfb1a0600bc598805f006200947bc8f7b0b5601e4564807b0512230c39f803700220114010808b000101165b88003001a017c10f8dfb1a0600bc59880131d0a00c40128f7b159201dc7bc807905121cfc03d88c3006e282418c81f5026633b46c38437000a16d42c78ee91b7a3c4c6b980830432016422887cb1de226941ed8897073605242df85130df21bd4022842900a615e44d083e4808b1a240068e99019100de17880d1000100c600181a507b2003403b8b71043e37ec2248ee91b7a2ee42ab8efd1dfe1fac10c89c114762ddc52d8e9906d20d7435d8082805f00346de89510602220a012c0131d0a00340018d03104e2dc410f8dfb089200142da858f1dd236f47898dd10afe26843048ba1144633b439f812f10d20864489845100623bf43f5840f07ce0cea008c0110eee028422b88230fe21984326401396e20574001841f0892265c60185d1001a163c0b285c303920aac2818967003d00165b88b6700262db4224858f068e182400284d903ca00da009cb6716da00bc2e8851b001a0d1c20f84490026163c03b802508520d844a08165118e0af404782650b8602041918321021610d414a806d01fe02fc4868b7d065613ac20589d9132e2622017c15d16d900165b6815d000a007a00bcf131daa268a009c34705862dac5b8801706be004c06780d3001a2db4224858f011e146c1678b6905a600bc022802f16e22db4224858f0ad62e82022c30f12b201ac1f2832b072a0c8414a89d916ce272c3c2806d11ea23cc0dd402f96da2dc4224872e802f2db45b88449002e1cbc00f8b70802f2db427d8347001a0b3c6b9801301aa06746de82c31bf60c0c18080ab1d32220c59880cf01a62dc4224858f011e146c7b28f13002e05745da83df12c201ac76a8e85147e00bc0068b6d068e2dc4224801302ba163c5da806b0a3611a42d5806905960b541e784bb150202c45b3402f8ed610dc281816515b629bc0b78f7b0089005e5b6834716e201a400980cf01a6146c224800d05960b542c7894913e60ccc0ae85ab176a27241f6806b11e211a41c683cf07a612ec5888b7d044e126a009cb6d16e21124009858f002e00445114013868e00345b68b710b1e2e745b38085002600bc01284290512059404385c2805f2dc45b6802f003e0572043c64f0ba502165b38b6d068e2dc428d84490642121426980f909ae0b2c16a815d0ba2039a017cb6d16e200bc034c5d10b4a0db2017c34716da0b540428069027200bc5b68069068e10745b8851b001a11242c784730b86021c429803d035d00be044834716e22db428d82bd083a00bc1b28268805f0d1c0068b7116da163c17f8227005e146c002838a81130d1c5b88b6d0a360af416a808500d204e420e8b9d01e209a2043cb710892265c34a406996da2dc4224858f04ca05940344085868e0b2c16a8b6d16e2163c28d8b1102ca01a65b38b7116da01a40128268810704c45b4407d8a36020a02fc09f0f0a26d202dc05b08c20d8c5b48949074e214202dc05b00be015c512405f80b611844388b6880b701cc23080c30b5e0d5202acee915721f2a028c21902c500ce21c8405156100a62ab8a1902c5002606980cc800f277c4ee865a800b2db44b0852c800301a4004800107c60012000c0050b5e2d9c04a817302a601dc00480010ee22dc401c8a8305260b6c14c842d0bca00a444880330412265c1ab813504a617446018503000d00ce0a98077012a10b414c889111be00cc0a9805100e500ce019888b1d0900ce6fd81731b7a340c4a883011ae6220c59880ab015229e402c8054805305cc6de80010012340c4a88301088e2dc45b3815300ee0a4c14c85e51daa16bc01c8dfb0b923c4c7bc801f02ba0f847b18b25028100160b98dbd1a06254418084470cd62dc403480391bf62cc421f80291daa16bc5b3815300ee3ba400480010ee217247898767143a016c0348a1d0e9e2dc422a80051d0a22bc1ab8b2506a21362002c1731b7a340c4a88301088e19ac5b88069007237ec598843f00523ba476a8b670f520aa40b584930aae1d9c564852908aa002c2e885af012a0024000877102a6107c7898e99031e2694395800519da182441282b1062a09ac145887d0ade009a002cf1302e636f468189510602111c3358b7100d200e46fd8b31087e00a47748ed516ce1ea4154816b0926155c74c818f134a1cac3b38ac90a5211540058d870b5e27dc00480010ee228740a98077054210dc3a78dd10b9215fc413886916c2244c042806f00f209a44cb839b118605242df85130066) (ReplayFast.packedGroup 6 0x11444d18dd106dd004e00e80191d0a046c76a845080230dbc2aa400b80323a1400e827d0d12209c0068dbd1e263de46e8857f00960dbc4d283db0a8e005c007400780323a140d2800d1b7a361c1a5888316620f6400e8b7100063c4c76a86730432058c003840500223a644008afb023626941ed80130046003400c8ed5003a3a146de8d870696220c5988219034a0f64001867302c63c4c003840516e2002c0088e9910022bec08d89a507b600142e48c3f00820b3c01088df0812009c0308f63012e1dfc03d84370029004e2d780748017001c2028c3f0046003400c8ed5003a3a146de8d870696220c5988219034a0f64001867302c600847898f7b00223a644008afb023626941ed800f1346102456f40078afe003400c8b71004a055c6ba80231daa00747428dbd1b0e0d2c4418b31034a0f64001894900820b3c29289f305d2107c7898011001611542d68007001a0b3c2c7816d00260fea003cf63000e008c00680191daa00747428dbd1b0e0d2c6818883166208640d283d9000619cc0b18f13131e004400585ad16e23a644008ced104e107c00285c9003e16246e880c110d2244c03080290ba20452014cb7108aa055c016401f800a172400e80191d0a004474c8801001a00846768d031b7a3c4c01980611226374408040079ef601dc01684370ba2001c031895f04260234460858904e2132424d400780fe001c4e7400b80322dc46ba801d1d0a08640d283d90016007c0ae4025804a003400c8ed5003a3a146de8d870696220c5988219034a0f64001867302c63c4c228811b134a0f6c5b8802701b2163c2248011003e2552013cb7108aa003400c8ed5003a3a146de8d870696220c5988219034a0f64001867302c63c4c228811b134a0f6c15b80110b5a237c74c802d108e17440008f7b001e268c0bb8ade804b003434480231b7a361c010840880472844001401d803a37ec0068dbd0046000c4a489dd0691008e5b28ced01ea05aa010c4f516c900765b885d71a062d9c001800d13e603a45398d7305b236f46e8857f01c61ecc05d40198666000a005c0291e263d8c4c780d900162692008cb7116ce0044001894906910046023835f001a277c4ec89dd0e7a04245438b6507760efc06f828500820b3c2c48ae1000e0ef403f82e716460a52007cb3b0e6e024c0a4400b96de2dc4001800d001e0c0c6c38b710006004400580191d09002e00e800d1b7a3a640058dfb02d607fa00eca5b16ee007400d8dfa801f046c010800f1d3201941998ac9118a107c00f8e850b5e02544008afb07a20f5421c84050862174c2ea88bf05ce0bec0c28629070a2b8c60682a30055003e010811b000600346de867515f6008c6fd800f0006252434a400f96ca33b46e8857f001e244c0eb8d02801f003c13e4023800603a45b885d700ee04442f2841b07ba17ba010c01b001a36f46fd816b03fd00760068dbd0872104c3338675051a296c6e8816b01f61fdc37d401b80ca01dc04c400b8bae054c03b811115ca16bc0e0800a80330ccc00140118432003e1998e848007000c5b580388017105c367400396e2002c0018057028a2da2001c00b001e2dc4001800d1b7a2d9c03b83390bde37ec0ff816a801f002c2d78847001e0094013854b00462dc40058025001e16bc001801112b20c3c117822901de2d9c214804d00da2b9c17887df0fe200fa008c0210006008c01e801b00322dc400580110d2a300c0598a870bc214545b8800304d600f40178b7116d2015c00e801b00060f741928329044a088c0368b66805f16bc18782330452196c5b3402396e200340058025001e211c010835f00063a140d28ed50b5e15fc6e880111ec63ba40028dbd1e26009c2a5826f0ba609b401188fb081e25641ef83dd18060f0c0868b69129a015c3d9815917820f6410c805100aa263c4d280d90a0200ec22a853d112e18547788dfb0121009e5b8835f0f0a06cc3c9879116d20bbc292802717ba019a013c07117ed009648b892105b5008e2d788e1061e0d7c001826b0ba6230406585150159003e48c892305b5002e00180211d0a06945b8800d083e3b542d78dd100223d8c77480051b7a3c4c74c80b5108e37ec00585d117da1c24011801f09b20c042c4866b16620f640078b710016007c384814305521ea45b3400f8f6605ac30f8029031e263c4d2800f1ef617240008501029216fc29a806f004a35d45b8800d1b7a30fc11c84091b0e2d0a012c02504da061a012ced50b5e3ba47898ab9004e04545b3400b800602d46fd8b71001a36f4005800116de04ec1ef8709004a05ac02481370551009600180211d0a069405a8dfb001600040868b3107b22dbc7bd8ed500223c4c007400b800a000c05a8dfb00423a140d28b71001a00447b18dbd1e262da46ba852506060c043358b3107b200940b5820b16e23b540028f130b9204f47bc84550afa002a012c2d91a0500865b885af0022000c00288af13b20084472884712c20d2456a82db16ce119c3c48783085a01dc5b7844f08c6118406e83f90bca230c5b48341036a20241678a2b119e23e4523402196e2008400f802516e2008400f8b6712c20ebc450402586be340c5b88021003e2fb41b48b710bae37ec0068dbd0e120c043358b311ba215fc22983990042007c012816b0e3200bc5b78bed13b23b540088f631dd2)) (q (ReplayFast.packedGroup 3 0x2dc4001873f00ee055c02d82888003054c0008dfb0035000600c8e85003a008c0038b690d1200346c38d7312be09f46de834b1a06220c59882e90ac606941ec829119da209c789800f16e20ae46c38d03004633b40038b691ae61a24006895f00323a1400e827d1b7a0d2c4418b3105d2158c0d283d90522002c4138f130afe012c4d283db1ba20044006857f000a17243448d03104e00647428dbd1e2637441b780130b5a00345b880050b92000c33980191e26163c2218017073600040a4835f00fa16fc28986f91daa1bd442483ed00121f3c60640139ec6140401d8ed51345003e7bd8013134a0f6c007857f1daa) (ReplayFast.packedGroup 1 0x2dcc5b38b710006000400280e90e7e0bcc03b8b6b0bca015c17b809500e60172002c1530002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040400082080000040800044000000000000000490200000a4000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040400082080000040800044000000000000000490200000a4000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040400082080000040800044000000000000000490200000a4000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 55, 77, 84, 87, 90, 154, 158, 175, 182, 207, 213, 219, 234, 242, 250] 0x4040400082080000040800044000000000000000490200000a4000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j3.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j16.mp hpred)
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
