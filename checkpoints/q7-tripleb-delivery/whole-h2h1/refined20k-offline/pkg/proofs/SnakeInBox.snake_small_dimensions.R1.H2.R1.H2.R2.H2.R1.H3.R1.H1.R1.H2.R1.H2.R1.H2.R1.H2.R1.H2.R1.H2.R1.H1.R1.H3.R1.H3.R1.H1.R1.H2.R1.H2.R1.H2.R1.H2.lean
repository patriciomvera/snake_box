import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd219c32849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xea1541a815)) (.fork (leaf 0x1662ac51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xcbd9031e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x102139) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1288a0)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b435865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19a2744680d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12589a)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12c828)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10e1d9)) (.fork (leaf 0x1d21a432849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720d419825) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x123816)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11a804)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6785f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17a2d44e895)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdfdb836e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc4581300)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xfadee25c)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23646b899)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1422741081d)) (.fork (leaf 0x16a29451825) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122814)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1de3ac738e3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc8250)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc0d7a2f2)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x73066)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d8aa)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3ac738af)) (.fork (leaf 0x15a2744688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x124818)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d439865) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb7d68236)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22e44c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xeedd63aa)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d639c728e3)) (.fork (leaf 0x10416f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc558a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16625449883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x102a03) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x760d419813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043c861) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcdd94242)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xd219c32863)) (.fork (leaf 0x1d22e454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x103153) (leaf 0xdc5b124a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11d88a)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x6704e)) (.fork (leaf 0x17a2844e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf4de2258)) (leaf 0x1151d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec3686b) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd55a3246)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb5d64234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xed5d3254)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba372)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239464869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc658523e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e899) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfbdf03de)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1b235464859)) (.fork (leaf 0xe21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239471865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe95cb252)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdedb624c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23a473869)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf8dea25a)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd8daa248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d432835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb9d6c236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x85)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf0dda256)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac568ab)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc037e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d85d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc9d8c240)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfedf63ea)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043f879) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x121892)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x108139) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac3282d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb024a)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x5b036)) (.fork (leaf 0x1422744d895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc3686b) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd45a1246)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea394628a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb4d62234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12a8a4)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b9370)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11f80e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd0d9a244)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x129822)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12681c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1dc33837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2744681d) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf7de825a)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc3582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee1cc1b833)) (.fork (leaf 0x10d1a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd7da8248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ea1d439835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12b8a6)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce394718c3)) (.fork (leaf 0x108a0f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de39c578a7)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac718ab)) (.fork (leaf 0x104a07) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x120810)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfe5f525e)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x20220438841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xced96242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x6b056)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf5de4258)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61b43582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc53827) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4346)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x139842))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb6d66234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x10ea1b)) (.fork (leaf 0x1722844c889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023846f8d1)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xf61cc3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc758723e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xfcdf225c)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b23544c859)) (.fork (leaf 0xf21a432849) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd259d338)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xea5cd252)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdf5b736c)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x10a177) (leaf 0x12be50278))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12e82c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1d432855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbbd702de)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf1ddc256)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61d439853) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c1380)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcad8e240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xff5f73ec)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x107147) (leaf 0x121812)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61dc39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0x104139) (leaf 0x1ba354668c5)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x14585a))) (.fork (.fork (leaf 0x109159) (leaf 0xe5dc4250)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2b44680d) (leaf 0x142854))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdb5af24a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1942a835) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x5702e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12c8a8)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720d419815) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x123896)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb4561234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a824)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe05b924c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e42c839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12620c09803)) (.fork (leaf 0x13e26c4781f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122894)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1378be))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3cc738e3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe7dc838e)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdd5b3364)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc157b2f4)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x79072)) (.fork (leaf 0x17a2744d81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf75e725a)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2744688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x124898)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc2a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb8569236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12b826)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e639c728e3)) (.fork (leaf 0x10716f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13625c49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe35bf24e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de3b47586b)) (.fork (leaf 0x10317b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc8589310)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12f8ae)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043c841) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xce595242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d639c71863)) (.fork (leaf 0xf61cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d239c728e3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2744a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xea1cc32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x108153) (leaf 0xdc5b1360)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbf57723a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x6a054)) (.fork (leaf 0x1422744d81d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf55e3258)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61b43584b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd5da4246)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb6565234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeddd4254)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x116a2b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13583a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12789e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc6d8623e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e891) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfc5f13e0)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21c434865) (leaf 0x131832))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2b452825) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe9dcc252)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1de1bc35867) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdf5b724c)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf95eb25a)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d42a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba56d236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7)) (.fork (leaf 0x1b62744d893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf15db256)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3ac578ab)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c124e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xca58d240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f725e)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433849) (leaf 0x1308b0))) (.fork (.fork (leaf 0x760d419823) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043e879) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcd593242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10a139) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x20238440861)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1161ef)) (.fork (leaf 0x10f18d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xdbdb035e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d80a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x5d03a)) (.fork (leaf 0x1422744d88d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf45e1258)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61b435863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39462865)) (.fork (leaf 0xf21d439865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb5563234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422644a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe0dba24c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfbdf025c)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd159b244)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1298a2)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12689c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf85e925a)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61cc1d833)) (.fork (leaf 0x15229c52889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15a2744888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd85a9248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c71867)) (.fork (leaf 0xf21d432855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb956b236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5)) (.fork (leaf 0x13e2744d88b) (leaf 0x149862))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xf05d9256)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce39471863)) (.fork (leaf 0x1021c437831) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622bc568ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x10817b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x120890)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227448821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf625e)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcf597242)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ea3cc728e3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe75c738c)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4748d1)) (.fork (leaf 0x15e27c4788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc05792f0)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x72064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d82a)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc35863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd65a5348)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc32835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11b806)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x110a1f)) (.fork (leaf 0x1b22844c889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee5d53a8)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x202384688a1)) (.fork (leaf 0x10116f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13625449883) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe24e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1161e9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc758730c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1d21e434865) (leaf 0x105603262))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xd2d9e33a)) (leaf 0x37c3f8600bf1742b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb355f2bc)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xeadce252)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdfdb824c)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e43b839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12e8ac)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 9 7 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xde19c27847)) (.fork (leaf 0x1622a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x15a2744680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12581a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1d432835) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbc5712e0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x4e01c)) (.fork (leaf 0x1b62744d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf25dd256)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639471863)) (.fork (leaf 0x1e61ec3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x128820)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xcb58f240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629c51883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xffdf825e)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6223bc7fb15121fe2239c973124a26c2238c08305560362237c88d111e08aa236c7b10f560932235c53b0f621e1a234c84d10ae277a233c80308cd07e60fc87df08cf201c126445f938a1344046825488b71a3c53a868888b30374223c103020a08b221cc98b12f61282218c7a3139107e64e587db03f21f7a1b2c345068608a21abc25106ca0d5c038442f9cc639ca172c2e5197110ae1728cb6884b0b9465a441f85ca32ca20dc2e519610a3e1478bcc87f70a3c5e543e9851e2f221f3c28f178d0f8e1478bc4855b0ab45df43e1855a2ef21efc2ad17750f761568bb887b70ab45db42b985722e821d5c2b9173d0ea615c8b9c873f0ae45cd439385722e621c6c00b17210d4e16e8b3a869f0b7459c431785ba2cda18ac2dd16690c4e0c58b1885af0b5c584431185ae2c1a16cc2d915f50b7e16c8af8856f2bac16f82b715b90c3e16f8ad8861b26f43ad415b9376056a0a0c9b7028102464dd8090807b26dc01e430b93a2265c3aa88c28613215441143078d1e297c34643058c421a32181c6910c2619aa180c5ef0be2277a176c9cf0e76234445642e999963334173c75913990b966568001195d0b8e37086e30dca1b9c12687bb0f7e277a16dc9c505a218ac36b403181ea00c407d42d59122224c11542c98cd6296433442b9972a095c5cb42ad97662ed40acc62d0c5e27140ac89d085472e8c50c8ba485232f3c5e88652851f2f0412e8bc2817f02fc4e340ef97022dfc5088b5681c7038c5b5400b80162dec5b5828f00160af416e8b7b01de2cac59d8b4d00160b740c58b7b01de2df45b18b6516ae2d2459c82e316510a3e59f8a0f168103be5b58b21140a2c8a005c2e501de0b7459e82bd165e0b6c58f82d7161e0a8c14882ad05720b24147800b1ce239bc54f400b80162ab2147c28f15750b261648ac485730ae456942ad855a2b8a148c29115e50a8e16a8b0081df0b7415e818b05ae0b645a88b53167e2d0459d8b2b165a2c8458d8b0915f603bc15b82a315b62b7456b8acb032e2b22077caeb01de2b92172c2dd057a062c5b38b6916ae0b845a68b3b165a0b8e58c8b1113fe2c4a170cb57167e282c5a042df85be2b1c1278ac885bf0a8c56542dd9662096c59942bd83160b6c58e418b85ba0b7c15e82b705462bb45778ae715b62b7456b8acb03162b2216fc2d915f90b7616b8b0a85b70b6c16c82d515fd0b6e16b8b0c85b32bd40018af685af2c0c1288b0485ab0a4415e8af085230ab41488ae0855b0ae41568ad085730b2415c8ac285930b2416a8e6f1cda2a7216ac00b15550b261478ab8857b0a4415b8ade85230ab41488ace855b0ae41568ac085730ae415e8e6d1cd62a6a15ec00b15510ae61478ab6856f0a441518acc85230ab41488abe855b0ab415b8e6b1cd22a6215bc00b154d0ab61478ab485470a4455e82a3055a399c7328a94855b002c55142a3851e2ac2148c291054639a47338a968547002c552429195660a3e4dd8aae801726dc55040098012295c005428b8012295400542898012294c00542838012294400542638012291c0054007801228ec0054005800a27bc003425d800a27b4003425b800a27ac0034003800a27a400340018002279c00142578002279400142518002278c001424f80022784001424d937a26e44ed422d937626dc4ec422b937226f44eb4229936e26ec4ea42278ee6001a112c771000d08663b7800684031db400341f98ed6001a0fac769000d07ce3b2800683e31d8c00341eb8ec2001a0f4c72d0005079e395800283bb1ca400141db8c92001a0ecc645000d075e321800683ab18fc00341d38c7a001a0e7c63b000d073631c80068397181400141c98c06000a0e3c5ff000507162fe8002838716c400341c18b56001a0dfc5a5000d06f62d180068377167c00341b98aea000a0d9c573000506c62b88002835f15bc00141ad8ad6001a0d5c569000d06a62b28006834f158400341a18abe001a0cec55d000d066e2968002833314ac00141978a52000a0c5c527000506160038525000905fe0038523000905ee0038521000905e6003851f000905ce003851d000905c6003851b000905be0018519000105b60018517000105ae0018515000105a600185130001059e001851100010596004850d0015058e281800882c31404004415789fe00220aac4f9001105362718008828f137c00441438726002209ec317000904ae18a800482530c4c002412786220012092c30f0009045e1868004822b0c2c002411386120012088c30700090436182800482030ba400040cf85ca0002054c2e30001029e1708000814b0b7c00040a385b20022050c2d50011027e0b98004813b05b4002409b82d6001204cc1670009025e0b28004812b058c002408782560002037c0a9000901b6053800480d70294002406981460012033c0a10009019604f800480c7026c00240618132001202fc09700090176035800480b701a4002405980ca001202ac0630009011e03080048077017c002403180b60012017c059000900b60188000805700bc000402980560002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1fe44e6469b8fea2732343c95f13a5002600489b28cef256c4e946739152273a330c96513a5197e4b089d28caf25744e9449b8936274a2bbc29b138d0a7614e89c688f711ec4e3447788ee2732206c2510aed101e203840d13b90ea6328891b0cd10c5e34b891f0cd10b664e78923096a1692059c3a901662e245c08b7f021502ce32b831701660b645ae8b43062a17f4301831105be186c1878ad513e62b5a32bc31716ae2d6c16c80b3967e02cc5a0465583fe0b1c15046499ade15e46b8464786360c741144645980a1a6460343a5874a08a2182c6910609190e40b881b13bd186e30d8ae8896312c471b4641896238d218bc31716e9180e3018b148bfb17f4592463b9c22384c31d846513a118fe11a8a1b047118f6230845113b918ee70889331c2518e662a86e918ad18de6b788091ae118d641f882483ef1a8c0fb824d000a08b2319cc9305a23242318cc6318ca315462b8c4914723102317cd1d0f66347a316c6d51389034e06a8a0701a5189e0a983f68bcb271412c825507ee018c2db452f88da179412643f392e625b44ef438d900a20044ef434f8a6a1e0a196c6550cae08aa168c2d1138d0c4e4e382af052d0b8610f821d04510b763158684857b060c14b42b9827e1672156c37b1012272a151c32d13910a3e1f989d08317093c29740e38cb6196411540e192261e2a060cd1d0682347a005c2a30c4e0a3c15682d717620ae41a783130016062c15e82dd17222dfc5c98b3f05c2038459f8b7f16220302070cb19165a038c59f8b7f01c22c82071cb3b16522ce45a78b6301c62dda189c31316920e340778b5e869f0e34077834f16c62de40058b928c4f0a445ed42a397de2fb43138bdd0545189e16b8bad07c20fec1d5c29117b10b5e1d58627062e2de416b834f16c9189e5c7831716e62dac5c68b8114262dfa18bc2d716c22d7c17082d9856e2d1216bc2b706262d2a15bc3170c4e18b416b82d90c360ada316c603162d189e2fe8b268c372b9402b8ae68c2f327c0038ca08c2333640028cda8af736842bd8d9e8a37381c48e8e08896312c471984b51c6112c64e7851b1c6612c4718451b8a36274a302ce53051639521a9ce5b001239721a7c313169e0d4c2fe82bd16550c4e1a786050c060c4a302c5fd1651180e588808516250ba64e68603199a332c17482ff13a1180e4e48ccb0eae333212ac255138918064e78397097d09f662a827d18ad17fe4e9809312b517f6590808f164517ee4b289d28bf314f441f87828bef096c11645f5907e14f43c145f393a625dc35d89628bdf1cf43f145e98c421a2a2f2c7390f15178e6f3840b1bd1178634481cd035a09320e6c685039a1a222efc95b13a517764808a7b121112c625885db896a273a24fc49f13a5176643d887d045512d64bc84b513a5173e3aa87fc8b9b280411b45c984be04d411c45c7840601c22e2c9cf088a0e8c1e745bf939e0e6c1e885b78802100c11645b5816a02dc11445b187760ee411445af93920cb44fb83308b5b1ee43e1824c8b57272c39f883512ea169a2d4c9cb0fbe2a143f045a78fb6272a2d2c8ab139d0986130822c8b47020c06a45a19bce23546f4459f922624022cec23313f608da27ec13709f9165e4e78403026e0f522c8c9c70596162e0bb847a8aaf0fe450f83f280af015c2ab89c884db31541368c568b131ac435689de8b0716ec412451b9c6238cc28d897d139515ee42d89cc8af32054407824c8aeb2244480457391ae236c4ef45718fee27322b7c889110e08aa195c32b139115ae6058c208ad331541328c568acf1ce412645658fc6272a2b1c7fd14ce1fea2b0c57909e50a5e14b89c68abf386c1418e1c8a0b20fc282455d94660a5a2adc2c701fd15664e382c50a1515566f38de911c2238c1264551849a1ce43f1454f940603e22a5c6511209151e69f8d548a8b194449c89028a8336ac1318dac8a5738f4295453f859603e229cca45094114de36f89c48a5b272422e832a85130a24723452b851239121b8c371139513d61cc84f48533271c14c8a3105290bd617a8743139d075633381d50cc914a64e888c515262322287c50f1389149e4e4845d065914962598205093d13d64e984d109e9057e23a815e86e30dbc51e83708a471a4c34645218ca224e4481451f8d261a5c4ef451d85061472202cde7080a37a228ec44107fa113423c451b9c62131471945198f4e297c3d245179022277a144ce410512390a28ac62b1185144e22b89d08a2311bc4ad450f933218ac36a450d938a2734255899b09721b6c0e7824c81271b0c360822a80330064049450b938e085c14a45098ca2242a283c9c50dbe2a0436b45058b72217c41345038d0a29dc34345018f5a1ebc4ef42e785ce274227fc66514ee198a27ec3d3147a0f5227ac9d3040a13d2133cc5504ce315a27cc299138d07e60fc89ca89ef1cd43c144f5895e128214ac295138d13ce36185bb0aed13be42a882c89c7246c32884e19272240a197c32f139104fe09f861b139d023e04789c50b3a273214fc9c705960a7a26fc29f138d134e24e89d289831ccc3c14091938a27342ce8090897f273c1e783d7013a100411644b98fea07cc3fc44ab938a266c36a44a782a60fba249c97b12b912364e382ab04160a6a242c2570c161954303448183fe0a7a23ec9cd0ea61fd223dc29f146e) (ReplayFast.packedGroup 6 0x12cc24d46f18a7a248c3c145db938e0a9c15f847a898f131c2ed450188da1bc428047ef927a0b72299c53303151fb629a818a873b0e741cd82288fc700dc2d143b7912a274c1db888b13a11f864e5858113121f7e4e5873f08e51f7639a870e896b12d4256865e8fb72344469824c874f0e9c1cb83ad139e1f664bb8656874b12cc25a865687470e8c1d245a3856a168a3eac06304591f264e984b30422127a292c52513a50ed617882ea83c70ed41d9822883c307840f1822c8aaf12b425244c58aae274225ac4b5098a273a3e3c9d312ea21e432b47c58712211c4e547c394b6150c420883501aa020c4e547bb9102220c11545018a021bac23647b991021d3c3874473939620d42d3428b907a0a2c38384728f5b03744fe80d68ea301fc06c45fd9bd617f2396cdc71bb1107e6dd8d97083d1cae6b98d848e5335246b247279a92357a392cd231a6d1c8e67b8d0c8c2f33dc68946118c2e184234fcc5b18e118ce62d8c768c370f8c6224605985e31122c6cc2f18950f6e1ed8c2083ef07dc5fe456197c62ff220dc1f717ed0f765f18bf6862b0ba43968d2485d30ba43198d0e85d30ba418a83dd0836330a174c2e919f10c562b083150e5632222b0c55f0e5231ca2afc51b0e4e317228dc3e30e4a311a1f1c3e30e4630c21f1c3db0c36308a1edc29107c63032148c1f707b62fe20fbc39305222f92038c251016a01e410a807083df1a7c0f781f689e309442c6856088eb1c1c1458843124a261c4d84391935a20821c1c391070501061c8804083fb11d40fe414588ea051201fc475007d0a062788280856f0adc3a8430f856e2dbc1878605170d0e4e15b83930abe2dc2258c51b09611cf639e84b08e8b146c3a247a78e7a1d123d2cde31bed1e8e6f28df48f43378c6fa479f9b82374a3bfcdc11ba11dee6c7842a8eeb35ac6c047739ada35fa3b8cd6b1afd1dbe69f8d568edb3464697476b9a3634ba3b4cd1b1a611d9e1f48d0285cb31f4172476598fe0b923b1cc5318cd1d866288c668ebf314c634475b985230ea005c00b18311d660058c168ea32dbc1c942b78ea20adc5a3475196862d721a9ce4b06a50fee724835287c3392c72743ab9c92393a059c0b318010c460598bfe801702cc0058c0285af0c445f340b38ea20eac1fd83e101660b5c5d7475186222faa3a3c31117d10d4e7268352851338fc14444b19c5e12c23a2ce2d0961190671586408e8738a4320451b9c0a146a39ece030a35180e70086028e5f37fc30145fd9bfa17f22bdcdfb0bf910ae6ce842a884b366c21245419b3215042bd8da48a8315046d8472d9a1618ce1748cf487d333241f443e7998e0f9a1efccc507bd184666083dc85d3106c3198611197e0ba466746118c223372319cce719d10b9664782e4876332341d8439f99160e7a30bcc870629106e395841b0c2e32143198c948c2f185c651472b98de1ca662c872798861c966168723983e186e60483e397ea0f6e1488be087272e1418742918c0a0a441f183db174e2e0c1c9429185222f4a302cb6d0abf2d0c5ac42df95ae0b7a217cad505bd0d4e21783530c0a39621a9c3531cc110be217855f0c0a395a2afc3531cbd146e2af8e190a36383a2afc55f1c45180e3018e170a363832301c55f1c4117f62fe8e150a36382a2fec55f1c3d10ae215857b1b5110ae2a08db4884b10942bd8da6884b15046d9441f883e15ec6d1441f8a8236ba1f4c3e9083e0ba466b441f8c2233921f4cce719e10f9e1f383e905d233521f4c61119c50f9e6738cee87bf0f7c1f382e919a50f9e3088ce087bf339c67643dd87ba0f7c1748cd087bf184466f43dd99ce33aa172c2e507ba18cc64e43dd8c2e32aa1d8c42b076218cc64d43b18c2e32a21cfc425073e18cc64c439f8c2e329a18ac41f062a18cc64b43158c2e3292188c31107d202cc5d583de86230a445eb430f861e0f9c1ee839f17510c3e1488bd485bf0c542fe860306220b7c187861a874f0ec44e883a710ee273a1c7c38f1392219c4e645c784a202342e345e9855204ec11b4257938e060c18941318d2217a2096c257073a04c409645cd84a202b404680708b93097c09a85cd0b9113f64e7840309f91c8612b8189029e04b2279c25109e50b6e16382da8e3f271c15584808e3b0804112878689472094535882c8537271c14b8a27053512764e984a3146e12722a7c54f01f912e625c89cc8a3314644e440ab84b602aa250c4a113a5126624c89d28e2b128c4e943ef87de274236ec6dd13891b6636c89c48db71b6c4e246d78dae2712388c0070e4d0dae1b589ca8e1f0004397470d918a2742380c8cd13a11be646389d08def00143ba46ef91862742376c79f139113ee14584fa8b67096c2d946df8fc2272a36ac7fb13991b363fe89cc8d6b1f744e5415b82b2056a175c00105d51ace3ef89ca8adb000c2b646b18f4e27221e7c7a113910e561e789ce86d30da44e5436d86da272a1b7c36f13950dce1b989ca84c7098c1ca464b84ba192a23cc25100e100ce12780328633001418c43d787ae273a1e6c3cd139d0f4e1e989ce87a30f444e743d587aa273a1f8c3f113a10fe61fc89d087ef0fdc4e843f587ea2742141c28308f1181e12b860684b309644e2432986522722357c8ad139d1aae45789ce8d4b22c44e746a1851626c2198c33113910c9e19389c88d3b))) (q (ReplayFast.packedGroup 6 0x149e0298526935721cc4cb896680c303e403080f4843303ec2a7808b009216da0d4c78b03520864126494793a622a432f4827933219da3e4c83f104d026e118809b04691d5e083810913b91c560358065045d14464e989990a210eee4e9871507761d5c2d8471593a612cc2508715041e0d923abc3650f910e261c4882c85ff1d5c17f89c89157257c1c9489f89660daa42fc841071e20b204ac9d107de0fe404a885e8ef71eec3ee473d9396251c35a463b8c761cf23a3c89f0ef5107e4d5889f083d17f631d85fc8af718ec2bd4541913e1502308c8ab0e8d157e44a861087bf22541ef42df91560b7c2af8c7687cf22541f34767912a1d9a188c8ab06210b5e45582d683ef0b7c45581f6816722ac05942e99156225416f82e88c3722ac16f861a8a3722ac16f851a862b0b7c4558895062a34da20dc2df1156106a502c2df1156157c63843db91560b7c1ed429191560b7c148439391560b7c1c940ef91560b7c07743e391560b7c1f18c4a8eb7002c3ad47a78c761e9a258c63b09611d1631d87448c0718ec301472f8c761cba3cfc9ab0f3d1dfe4d5877e884b227c212442b913e36442154a03935636f2424c9ab1b7d1d0642486a085eb1d0417a89ca93ff041401c80dc93f7271c163871e93f3170441149f5939e08b42db82f307a127ce0c4818d045122a645489cc93e3054c12c49ef8326065411446fd8ad2318a37dc6fd0df609324f6c0db13e203624f5c6b515061aca343c9750d0d27a6092822c93cf19b4537866693cb315413d8c5693c724c44e849e19396020c261836893b7164c2b849d9938e0aac14d45ed970217b45bf49d7827e186411c49d58e0a19924e1cde711d237a24e0c9c7058e02c42bb49bf85be22ac148856b0c8926f643c86609377215441745a7810602142d349b9906a209206bc0d713f6036a473c4c311cd26de6888cf319f5267614487430a5626724dac4af041616724d9c6d714fa18b24d8c91b10d9163e372858f0db126be46a841513a1265648989088eb31cdc2d2400b91561d644d78bf1135a265400549af8622002a4d6c1e517b926ae6db83b71b7122ae5d1813f174918ee31d89c91c2624e244ac8951156272a4cece5106a5265616b80b28fef1fdc4e545958b82165420648ad938e02c416588ac932702c40c0894a887f060c22b843e931f02dc157803701a90d6e1ad835501a9011602280350065262e6848d1091d323ac474824c92fb0e141c389dc92f3063c0c8890092cb2104251484f938e02c442749638fc622ba4b0c999110a259a4afcb8102162dfa4aec7350b49256e0d78197045502e605c882492a317042e1822a911f223c4e5486b8d2a19444354485845615bc3148484916320d445840c3819a030c1b54817902e27124a5c04f1295253e43c8966929b266c4d4871486cf08640f886cc86c30d841b380d8929700dc019494993a6266c32f494794c615924a2c91b0a1124fe4e3818f05960a6249ac9230c3213fa499c2f1125107d63c281f50f05187632883028c1308ac071861d0c1124a617e82ea924f08640f88570924b04f41bf822c9233271c157818309f12446348861f0d1d21be236886f04990c1e348861f060d2236236888c8d0f21cc343412382461e2a482c337045901c6046807086071a44309830314ba19b247dc0790b9923d622089dc91df1a4412648ed939a266c2cd869a91cf020c462430f9bb637b215bcc550de6315a077c2b701de0c3a217c5430a7a035216fc42f0a860b7a471ccfb1a21236e6f388eb1bd1235e06c804701a9079660281e5180d182616a8608851f27441478a3f07ed23466e48dda919b1bd412648cb80fa09c431f48c990d219a2351cc050d46301a463cc2b1865231609d823091870b2c27c48b5912222d245fcc550dea315a45ec13b07a9073e36d81cf0c5922e62b281c10b4d22d6399870e91670b04167885a91631d040d442b385660abc48d8302842b084c10a8228915f081c1048228915b271c157817709f1151648d8544915732ec17a8cbc9153265c26b89d08d4b1a944e6489f9b261f146ca489599761d0465e485b87fe216a153c2b1054e277216ec54301ad0686315893105ba068434648838dc2220a447c7390f1608642b2488d849a14bc39c812394ba1e22070c73f01c104765c08b7f023a048c116488b8c0e08aa304c22b0c12181a444c2cb01e9220e37389de90ff359c6bd41ad835a069c347487782f205c40d385e08cc721a433189c68d4b1a94233869c8a170b1c28546b1939211b4126874b0d611a964e68a670b261a92437c73b0f0d21b6196890088d7248c235443188622722435c3a910d329b4333486792620b72432cdcd1bbe37c2430c2ad0459217e203822c909f213c4e3485b87fa2772427c2af0b21212e372824c88a7114c4e84847923619444988902906f1934327822a903730cc62446638cc619a4159865308f510c640d8a87086120c629d8820886327242a689390861208648d881d8f0a2a0c3c3481b9392153449c83ce8eef1ddc28c48198b0e1f92229c3fd08a60fda40bc6e50b261b6a352c9cd08ce09343a586cc83af16940eb86a4902314ec3c281ad0ccd20064e2861f0dc61b723fec1db03a61b723fdc9130ff31cfc0d4c78303521e2a2a8c9cb03f2119c2c385508fef119c12687390dbd1fd64e9820b0fe7) (q (ReplayFast.packedGroup 6 0x1b0c4ac8093032e06644ec848d05a220d441689b1071e219c4e8845707de0fe42d783271222246c0ac8099025601242fb41d9817e12440ec82d109190766575896113a21224054810103b205642be83ee839b27344e4885512720f3c0e688770d49073e00089cd13362bac1a189cb0922125c32880bf15ce122405481010126259c4b082d513a216644ec848d05a207640e7815907de11942be89c910aa1a9443b84308bef17dc52548f18b7a0b520ecc001139a266c57589670686272c24884970ca202fc57384ab0dba29342c982d5032e06644ec8ad50d1e23c40ec883514952bae24489cd0686272c05480cf0202254c4b589710ca220d448d84ef105a242c4e4838f08ca0c9c02b805312620fbc495815908d21c4c349868e95d31aec4b04ae395c62742573c491138e0aac3e04ae58b862ada571c463094d2b864e9887910d92b7e37386d89093320c15d8c80816721240598a2d17f502ce0598c12945b30146038a2d17e1222e3dd888a95bb273c30c873f15b719cc54585a495b3131c4ba836e866f1ecc19b89c8945f28bc11747c38f0e1f0c3c543a5874a130c43c89ce946b20d44208a35024a0daa253c9d109a2129a4a5c8711262244c48547f393a60d943f94187830e252a055ca9300d2017c0554a79921229e447f4ad79be2267e6b38ddf1af62ae446a455d938e157427c485d8e3221744cf80088a17142c4e346fb8e661c3a170c00102da0b8410a89d30df6271256ac0e30d092b4e16882c50db52b462a08acf9aee35e431b8d5b0e4d202e4e382ab0b6a0a5a28bc80b0a2d140e4988502959b1a4430a866a85cf0b9c4e64a01810608c211cc9cd08ce09343a686cc846f08dc5008238810302041164ab790b2208a559cc5504ee315a540c9310a1128e64e38297141a0a72436c9750f3d1d8e48a886c8ebf1d8c3af8c5518ae31346208a39187d26a615587c2912b0aac10582a08f83085c4e0479f93a6195c54086608eff34743e08d1e8bcb17944e8442b88561e7a1efc42b0efd0e7e1cf83de86230c446094849816630523cfc8490f3d0fa64248dce87cf0f9c44a83e91a09250e1f38d008a270f9c67f44259b1a1092232c46513a224c226bc9cd1352135c4e2446588ca27244a141dd83ba144a535c5d9156d0f0e00a8ab282c305b40b043c187820f0c535477b82da1dea413c9d3041a209a565c9c7055622bc2bb494789a2251a4dec9bd13a5163e2c789c4929702bc4a546878d0e274a499c39b1265189e4e884d10c4d0ebe18d83ae890b05bc2424295852a271a4f5c9eb1395158630885608aff0b4423d44f38afe16642794ac9820611c2563c8390b7220a207dc08b01f52b1616882c7136726cc4e24ac3932e198207bc0fd141a03da53dc2cb14f52b0648d81f4957f274c276849a957b16c41754abb92ea274a2b1c56313990ebe1d789289573362c212405180a200ca55bc22b01c6189435b8606956b0b5433b4ab383c624a2557caaf13a52ac648d853d0f052abe4bd8aad8d762522555c9cd13361a72307c39d126608a2303c60f0c0d2aa644289d2954f1a543454aa193462a844e84aa585aa27f2551c20b154527f64bd89fc95470aac11a49fd8d7627f2550c9a9133612741cc89d2890b05ac0b386b7090902f605d80bd04511bc639f86f0953f17642ee47478e8e1dfa54ec54301b92a6e2d089d0953329f454189dc952f20d44e54a85950a273431b89ca952b03ec4fb80fe80bf017c0318234940735dc2a0ca031b0e15020f6cc0503da301a29fc0530a7d01a6034806f04692a4e032806b046923be34a88ee95130e3c02688590a7d2a166b7837f1ae1043e5c0810f16fd2a0e68e833f1a3d1cde684879b1a0d05862ec87370e1d055e0b0815701f529f668f8d1d0676290e31789c88e5734745218d1e867f1ecc19f89c8883f1cac20f4a7b80a603da53bc839105d29d64e285930dea29c636d8a730db115f6232845712361944481414b93a2100c0a5828e881b16ec2be86b9081904860be81810451046e42d811b024216da537c129045929ae2db8a698462019c11b4a639ade24946b84a61938a30fc31c8a5f9892317a4eac53d13a9296e2618083047522ae5ab88aa90cb1cbc424886494b30c2453484ee94af20b4534882284db21544e4426784da099c4ee426184be098252ac0b108e104561f7811507ed294e4e786150b492946348861f0d1929364e285990d8612aa206c599081918064e784c305e61802203c1070212101c22348f5888623d2318cc650c6230fc6244a4b8f0a07d40d6824c941320d44124295853a282414a4a4790b2208a298c5530c9e14c40c542b7856e22fc1264a459072209237dc6bb0a210bfe62a86fb18ad0b9e17f82e6815b02b4057822891ab21246e645ab810616aa209c41311aa274251fc9cb05e60dca51ec3670a3128ee041808508e5281e07a8a0701ed28d6420883506dd28ce09f86729463215434d49fd9336259a1b9c9cb06e627f41b6452d80a614b2380c84110491be64e8870114ea1be2512c0490a9d288e47480030459287e02480fc910304cc11847538ea61c3a289c7b90ea6144c4e447dd91021f72097c12f143b0ad4118433d867a277250cc9311289284e15d8230861724f418545cf90aa173a508c049065525764e7822b0f762572507c841106a0daa505c2d10db9) (ReplayFast.packedGroup 6 0xbdc17545c780f6171a039c08900e5157e502855e884310846f3425984aa018c12c47418e822bda1cfcd591ac50b7e16f839e96df20d4414c85910512db62638a1696d316ec5b3c5bd04552cc642a8a56853b271c154820b05392cbe42c8b2e84a7094c59848c5895e23125b2c56b0b192d8641a882c964327144d1859b0e2e18ac4d949179a522c823a0cb6118bd1c2648b87090e81285e4e783d7142e0f422a6c54d0ad92d8e12e80c096c318e4620469f8d3e157a5afc121052d03d616980f48fa31f444e24b5d87d2377a34fc77f0d3d2d6e1c8875c89030b1c2404b59963615a462f4b55906a209208fc11f02352d4e48e83d296a309741164b4f85aa038c47f4b4d8582137a5a5cc790761104e6f384131bd12d2642080d2968f303c3774b4592062a3447f46a38d460ada0a8c17d02a121b64e9887910d92d0e4e78399062907be0f78c068b2b16042ca4afd9a4e2c8250ac20f042208a235cc5430f05165635c859493f7271c05889fa884310846f442338466285411a47bd8ad630d23bfc56b0c09190668e8d1f0efe1ef44ef457b8af614ae320852a8e4b2bf43924b4199fa344259fc6050df12cf66b18b3b9a4e2c846a64b3991be001415b4b1b986a2c6a37bc8d51c4e1bda58dcc3f14c2312458d4b379ac6280a4cecc75073d26562b58c35189101ce03984788def377c6f8872f1339108e438899488431084211822c8d63272423386b1049a11b454387390ded2cd639f8975117123a66f388e91bd12cce34886150cd10b0e16180f895d325ec5744b318eae2a5232ac0b105561952597c835105d261e4c3898113bd2cb667982e8862b0c544e74b2b8e461c92594c7330ea52c9e38386a0964b1adc35c822a9647201c4f5426b98aa09ac62b4827841607fc41389c483ab14f448d81d487a70f4c4e749db939a201c4ed4b0b85a20a52470c8e10ded2b1e5f88ac68cb3083414b82a9138d181e32c86250c0d2b1e20d8ac6836306c41154af98c062672563c56b0c8922a645484d10cc1237e62a8b0718ad010e01a80428a67196c29948d991b2237c4ef456f93a215bc11547438e8614aa415c5b910b220aa50dc859158d26fe50d8af9137d1c96699872485bf2be450d82de8edf34cc3b745479a66151a0fbcaf903ed186e57c8a1b0c35146e57c8a1b0a35106e57c841a940b2be450d8a0487b72be450d83da85232be414840ef95f203ba2b5ca1b0ad50f8e50d8af907c51d6e50d875a8017286c0058c2918790a2658582888a572c2c2954b219a6634ea58fca1b184d1bbe50d8c248c5334cc69e456f8ade18a43774043808600ca425c6e310950c5609d84af07290ba650d8d3315f20ba4392872b06292676585874513392c762b48c3e91d3104c12d88e8800f001c4ee4b1b98c230ac3024b1992ea020c4e54b1784e62772319c633073d2c5648e8900826704cc4fb4b13922621e44804a6f827a027c116406d80da016c5374b118a760932587c73f15e92c3609d89f68e57341c3958d089617273458589d11c72269471d4b0b9c72135c71d4631989e18c2584c2e703d20c32460c15909ae2304147452d8a5a2722135c6e904d62712583c27b04ee08b250dcc1b041a307237ec9c51882313437e420d841a271a1e9c3d714360f4a582c2610c7d2c0e6b18aef9bb635dc57748659af62192580c8d51bbd152e48d854a95ff19444834afd8e461be634f855e8a6316f4298422583e2089437c426998aa09a462b4227858e060c15780b109da0a820f9c1f3044e1be257dcaf916d6257c14848ab8e1e08aa1c9caf9072622aa57ccb3f017e2d0257bcc3518921f42100c1eb04021be245ec5131a29219655c88648bdb273c22288bc87270e4c07785ed16d52bd64e588350ac91c860f187208aa7271c15489c704160af2299c5530a6512fe4e7822d05e612fa579c105151514ce2de853295e30e7c62f8c74892f125c24882968dd71bac3254aef8a823722240c9c705521202575caeb0ced212606b80dd1082169a0a8c15102590e7e424839e8abf21242af43b190920ec23b2c8490ec90b9642482e485d32124174431590920c52576c9cf098604ec1e68a4907292bae53f866095cf131c33048f1907e160c4788824954f271c10582ab14712a2e01c87ac8927124c4e9488980a6222252ec13b055222bc03d82308c0f21f43034a23939e04e420183d4941718dc6ad48c798c618c431c88c68abb13e42ae8a0a8a5f11b4297853b103927de2618230935f131c4bb82308827104c4d7822c92c3153455347d18ad2317a23bc9af08ed1f3e3e887cf0ce51c364e886ef15161c324a9c9cd100e06ec34e487790b221da445c951148d030668e8d1f0182241243bc951105519b63368a5d0cd511ce4a984728fef05e40bf87f68c1b153434a86888bef1a4c34b84688b5f001412644778826288a11cc9cd08ce08e42c984768b5b059c0b5864d0c1a1894445457d855229a2045c08b1529122641a84a28863272419889f70545026604c89c509220d0c4e589b9017e271c163848c879f1af435f822a81330d0c4e580991371076668e85ad1a3d073e30986e30d22192a0e6c9c908c6014c193410185a2123204cc9cd1336125c2488343139602fc32881cf0332276424682d1039a026441a84ee813302fc00083431396124424b8651091202a4067810103b2)))) (q (q (ReplayFast.packedGroup 6 0x1a86490896f0d412f7e4398ac28e17097432442d98e7e0b62350c70b0d4106c60e581b08b8b273c26189cf05e21712307c88505aa21e44e8824f0c1e273a57ccded1c4a2be2510c9d107f228841fa475182321d42196c32d1236182a5edc2f3142d28be09d84c3145e2c321ecc397045a16dc17983d890c335c45428860823f23bc334411b9bbe1e9208cc11b023e04642db475195161d442db41eb83d607c43c3460b8c1627525ecc2f107a129e64428a788f6b1ed44814bd78f76274a55ecabd0451086e03c821a94f324bc53c45c983fe0aa42e44bd5871e295a5e9c9130bb92f4607f80f9139a023c1c7899b0d35280615584b304162802383cd711ade1bfc3838876979f082c259809a90ef203440989de82cf05a40b388768ea71cd43a94bb3888e101c5d94bcd89da271a4a2c931110a25125e5c9c908ae0bf41934bc98c6e35125dac9d1176a08b22fec72d0bf91d063a0899c94a7272c41a89cf12ea248c587885d14a52f1e4e688550ac51dde42a84ef0e9e1ddc3874bc588620cac024804f045a0bdc11445cf8b9e27325e1c85908f92f06042809a977f01fc4f643398c8e0ce22e2c9cf02761712269c4d313a52a4639f8a5d92261e0a3dbc9030f6b2a4448042e38f6e1ed4171458b938e0abc2c548c798661bf462788c68e1b271c1578a5c80df274449e870c80cf01bc033836c905316e441447ed845625443f642a7854e1eb25dec4ed0cbd1d061c9861117f62d1c61a83e30e820b7a0dfc915120106ee0dd81bf13d5236646c8de681eb023407a4b1f80ee287258ecb6b12be106a520c9c906522904197407b801a0d9403d84788d3b273442c869c9383271c10489d88c67274c27687f48ad7271c15581ff1381146e5ab8b6b12be157a16fc3930c222fec5a383dd0ad62c7c615851b05be2c74319465593de19525acc603061e2d646f74bbb8a76279a56ecadd139d1ede44187b705c52ee64918b82976f040c223890505f60ca2269c4d109a52ed62db8bb385f60fe25d8c13908060f425d7c07701b902ae12f80aa943b04ec50e4bad8a7a199a5d5cb17066609ca056c0f9015a111a482c34112092ea641a84a28a5b023c54a441d882e10743ab4111888e08b40448a9480e701cc11440ad822214b2039ca15015a01ca5d3c13904ee08ba5d2c32b0223044419347978972212a057c2e70f2e0c9a019c0af00652e8e2a38770867b07840ef4339830e08a2139cc5518ae09f446f827306720cf20edc1db0a6e1ff24bfc34f045520164bf8805161d2e8634a866896ff25ec2a84a538e7e25d45c181a90a6a1eec52946f1908a1bc259ec9cd1346276a56ec989139e248c56e40ab84c202ac116445f908a14f43c1441193a625d45bf440b939e245443c85a4867f104420589dc8677150459e8d76813b027411740cd819a026a187c9d11bae101418742798aa2119c22f427584f209d411642c380a60cfc19d82c2973f05241fa4b9d8292077a01ec5430079262e03e80dc864b0d3c2ec432186420c9468e898a815701f40554255938a13440a9825493e3271426889f094bf30cc52f899c973715845a38644912b13b405888948b3b273c09c859d013e0f52045c10301152e4e5c989d09733043408b832897270524201828e84bf097c5c94b97821a045c2184b958a7a246c3c14b938272167244ac18f0596225207dc10301f52e4662f83b08b5f1bcc2d78b06971f0edc47f4b8587262e1236dc59b0db52e365ab8afa971734ac3144b898abe186c31c86f8970f1cfc18a4b858ac22d1a140c28104fd2e0e39f87828f1b1cfc3c6489b91361e0a4d0c8bf13ca07ba3b7c0c104b6076238cc4af0416126a34ec59b0d3916162c2876e8013215c4d087190011242648489030cb60b525c0c8af10150f66222813b09860f625bfc7bb0f3d0d4e15b800311bd0a2614483528f1306743c44b238b0e2c8a5b1c8b903521592533c9431a2928365b181d88b9b000c233421b8436173240cc9c50c3e1b8c5bf4553900e206229bca670a6d0a764e381830aa6283414e43fb898e25d424d43ab87560fea386c9d10c561c325bfc53714ce2002530ca6113392a1e54389da96fb161c2c985b296f7293c24d4b7981de0f725bbcd2b12812dd66ac872696e7023423c4a1b96d6286c5ab4b718966020c11a4b599b861cb2568c72915a11c364e889a30eaa1c3259ac5a704612c7e6158c330b1a2d6257acd691af5262e4c58afc8abf30ac28d86f9163a157a169c21b05a5299641a8af508bf299436f42d3938a0b4c22f4b1798aa315c13e8b1683df07bc6024a5d824211ea23bcde708ee37a24a7c99b129d1dbe12684670b651c8610e80130e411d9600a800d14b916b60b786c10b590f9e3b283e685cb0b941f347678eca1d9a1f0c2e50ecd0a2614483e087570a241d546298c521dba58dc6291aa525063148d5086230c4458f40b381662c7a1d8cc7b07611bbe60886ee8c132dc44e942e182d20b821e7c3cf0c11217659a89ca844f085c11347f7830a1fda3e0c7c1138d05860b48160878700441e1477b92822172300c023003e180235bc1690ef5181e35b8606828304fc0a0430d85ce0c323a0c741163529be0378a6e96e312cc1b2849c90cb359c43242c38eae0b0c4ee4a25820a2892363c6c90d8e27aa57bc0770b99236646c8de8940b35ec6ac8d6685d7) (q (ReplayFast.packedGroup 6 0x5ba0e9c1d313890f8e5b5895f07c510e621c8550982b23bc309866e978f1d7c5e34c1396960b925e3cbc705c930463288c0f92362402606c9c5188215a43b04bd981de184250ac9c5188215a45d84953938a30fc31c8bb08f8b27441cb8bbe829f023c538412d829e04b21d7c7c501b101ee009807a84bf254c36f420f81320eba097c20504bd033604184b3041e04ba062c447018a033207ac05301e9283e00a800d142a2c7a3c3c7870f0a0bd45074acf8e522b3a2fecbd9139d14ae2fe852a9817049c1ca4c098dfe1c42603c02300360aac130807d03fe18fa045c0b1058e022a3fac9d306ca1fd2602c0b114492e6e0778bdd1735300e333813f123a0e52600c59b10b21a6a5ffc9c50de6244430f80570dae023c2cd80fc97fb14ec3334a5b8272098452d4a8d9a8a1ca454645b3938e02c449f45878b0e1b9440385b297f30b4429b4bf7841a07fc4a489c483af075c5b149f7810627da5fac9d3095e0e6410284d28ab702c4223855a97e712cc48bcbcd075a1292391cafd122e1cac3914bef8a76198a571c9d105fa2b8a437c92310dd2496539800312492fb609f83d094e715e44e649619336024c33b460d8c1a29cc4b04b73857615da2e3c0bb0b8d1bce37982651389085610a8b7297d721143a44be98ed233cc2894be7939a16e442c87c897cb0bd43c146db93361b6a5f1c177053d209e442882697b72fc4322883a978f231c5a54bc592261cd43c14b5f85522d7a22ac44d08aa27725e1c83f0b052b1e56386048e171c2c4304811902235ba518c9cd0eaa28c25dfc9d105f6100451049ed871e217c52b89ec8ed712bc1cc84a08ed31da43b5872b1a290f761c983dc95cf0bd41ca41c3838606a23e8c7d113392b6e10589c690772fec5a345298b722d5a23cc083046a2dc457343698986097a122c9cb0aca20ec294411780f211e2036c06d088e045c1b4423f8046009400f89cf095a269a0efc245047e077a2d5c0850b552b0656d89ce8a0b2dac2828b568e9314f456047318e921cc44554bb792722d125d8cc4d18c52eb648d8bac839f187c0e74b87938e02c259fcac7167d2df642a86a496f7274c10b8b288d5f1abc4e74a33898e2c641b548779226242a357c13f14662a3c35745018a02274a003cd6f1ae20ddc0038876839b272417e81cc8973166c42c84b896eb01241944b2993a6134424c4b159ade0ddc6b84427876e109c58a4a7b80be2a4c53d4b23898e29a2588c9c91a1203043b648bf92261ed23bdc77b13a5204643b8d70877b0ef41df82308ce725b44c6865e89832114260440f90220932175c2ef05d5102626b899b0941101e49186728563101c204840f0ead0a8615882a084d309a437c426b9082128a134c26b04d113f627e873d004622fa14ec9c709da0a720dec6dd037a18b2345c24d11de069c3454b0b849e22ba49ac53517710bfe29e893484d318e417f89c5000609a41164aff96222322561cb0b136529fe425846716fa0932443c887165127e64e6859b13462f0a267c9d3099e274c2748217094124be48088dd93f20b5227dc2b109f51dee43c877a9193194447788c8919f192400188608fff21545b044f985a213e23f7c9cd08ce1d2c5e347af89ae266c24c47a981062f3a3bdc9770cad01d603a808908f11cf627e88e68ddb0b544e946b5906a2e0a33ec2f3055a0da233cc9d3095a0e6426945298d6a1cf404280d48a2f2744268839902950c1649883048627271c0908312892b083424a4501932e2b0c53f86768957271c15588af09bd04c6497885515fe2c8c4e289c70eaa265c5ba8ae5061220b40cc883d106620d43d486ed139612ac3d7875510aa063c3f781310ef61ffa255cb7b0012271431584ab138a1d544e380b10596014c5e88103020a215433e87af0eaa265c33c871313be145c236850104ba237432588cf0a5204fc1db887313ea130c4e74b7b90aa1d543d487ab0f5e20b441e89970fde1dec31587130d16145c47744ab938a271c058899705560a7c10686dd0956164c28047ff8e2611b428bc5930a2e1ffa5bac8550336208a57fc885104624bc57f4b2390aa24bc515888510462bfe0cd88fe95571504546cb751af1125624a8676950f02fc26f4a2b938e15ac51489fa93c727342c9880713362a1c55545f393a621e42f9449f93a62dec24f49a7939e0e6447349a59046295c41680bf108222fa473c9cf045a16dc5ed456785ea2e1a0ddc9cb0aca06ec2b348bf888e2efc1164875856a239a26bc4d713a226944e647418ad222fc4e245e9895e082c2f4458582fe05c40bd858486230c4460280b305ae2f745158c0683f71a640fd44db938a27344e9899b09b513664e889c5134e13622a5cbc513910f6e5db89c884f309e44e5432d87b61d02192ca8d064905be0b7832c84230e841db839913c6152a03dc21100f51d4e49c8afe83b721d43a941d383a6076a587cbb1139d2bde59189ca8a732c3c4e5449993a614e424c4a7194e2271210dc345043514de4e285370db9201640289ca815f0e3c05745af8dea16ba101c20315ed061e18e81868e1325cc3844721801e1c82430c8611add2b0e56189d297c3150c06a4a65898e25dc58c812e92df29944e5492192361944481433190f22f4a01dc33100760c9a2ffc9d3133217fa288c9d301261442212c4251aee35e431b8d450e4d) (ReplayFast.packedGroup 6 0x272c4e389d1073212b46ac8c951b0613942748a37080a375c6fc8d4516d62f644278bdd01de30043af895f18da06240c68cf306ca246c1f08bf50cf212744bc8b4b138a1324289854709c634245b38b570ac2298460d8cfb0eea203c4e88463059602c46888afd1a3a347c638878905860c8418f83b513e601d408885b7173d203e6a68d630dee32246e28ab9113210ac3d08c8305122fdc3978df116ba280c6b78d71101e20540e78afe96cf05ac41f840d172a20940f38b66992f27242714c95938e02c4165848c991f246c4644b9d9b8a273c4e88dd7080a323a53fc25d14fd23060108023134907860f08b9d0459205e29b8817080623025a3c487168d324e4d6883a99232fdc14446f78eea358c3a38c890ded07de07789ad03ed1bde3d08ab90ded05261fa814919210dc64e5807f06fe0dc2648c22d06f628fa646cc831be232341d54c8f8f461bda646c72f17ed2196432874299171e943d184051ba9319e6e48c8a98cb341c4e4862f0ed926fe4a08c6691ab1dd46b18747137e1e8455c87a716020a246f8872f0e851a9e32486a718c91cb63968dee87d30fa46f047a391aa1e8a645c8d51bc132266b48d7c8eeb359c3ba49bf9ace35f23b0c9bf0ec1002e00587608eb71d6c3b0475f937e1d7a643c00b0ebd32163ad875e8f4f38943d347459c4a1d123a1ce250e85320e71387a6988b389c3a24bf79c4e1d0a52dc01d14b5253e0c28bf6913f1aec4a74515913e272a10ac51513a102ee05d82148887139c2214bb3863a3112311c6150c4516362b0858c8fdf05e43f74561872615825c9c4bd096e1d5c1b040fb871e03ea22cc54308b12d1e4e88463172507de0fb8b4695c7274415884631766052414746a98a8e1dca1d9c9d107662b8a353c6490d4e1aa256fc543131502b61c78855015926464e2899115bd0b4e4e2815305a532064e881e315c608a263fc1730e1530861db8bbe825b087409644fb938a30fc31c8c208887110c25e838709f531f617a83d0981b002c6064c7b96ae2c72628cc510df1319e6338a6098f3273c3f089cb0e7e262441a89130bb2075a375cb571711188e31186ea8b3f21ec2cf4c779226309a3c0cd071392299c3c04c75939e12bc5114c738f1223a262bcc570de63152638c025004603020b9c17102e607620bfc17f030a07623c4c01b003a03023c0c62f16ed069e0d38788833b069c0ce878082370fa408d4bfb8836318a518c649140512664d1859914610cf61db88790931096612c833c96cb2d94630491f8e463532479cbfb11e5199e48f866698c7310463189c49847308c31c8b9098471ef46114c6f9a8a2dda635cafd16352e4e5c98bb497eb2fd456746a98d5219224a7c977129d31a6533894086fb35bc1be8d70986b0b9c61a4c1b99f6306a633c6450f79318e3de8c62989f1ef45b246a98d52204260dcc1b189d3196309866c843f087c10e86468a9f21044164047805e011c2a74a5f923a11142ee46ef939e16dc377469f938a31042b4869e928326dc4a0492d8ad2297a346c92d0d19318e6248c618ad22bc262fc13f0cd9245e6158c3c8a83245c2a0486b8a7621aa1c4c85507112eee26684c913b92b364918acd11de2eec12647c593a2115c3e24c5d885a2e0a4c5c1031315306631b8d5b1ac52e0e51184be913f020c44f4b7f96fe272a593c0dd075e150c5c14acf92a630ac463440f97d6103a546ccfb1831101e20389ce949f16e452342a189ca0a824ddc83f1375185e67e861693330b4462c45159332145248bcacf151912a64e883f1149e0fd204fc4c90952245a04ec09f013926164918985107a2c9a461c9c70162230a62dcb2b102a28323ecc7d913a531664e384df145215da521c75701620a9a3dcc7350f7103060608a42989b2e2c626862898a719145bc877e98a319143bf4c4f96ee2504626c72b1a21312e0df89ce988f13041154c45832a0112621c83f10552ebe5a588bc945b0aac5d746ef939e0e5c1e9439387262d1c3778a2d07b930f65b28af1133a30ee2b488d2987315044678d7695d70b5c5ee82b515d523ce5a389ad01dd21464288833105d14be3bf89ad0c090fb6297888d11e61832193c3ed064d30de5a58be88c87190c4774c35939a119c2b84c3198021bf2617c9d309da2dea5f9c4d1040a2fca17fc70505fd30b61ee877e985321544e64c278e7e20d43c5464b8de6192a469cc3f0efd1bae46986a70dd5309629e883f0f09308e4e28c410ad230866248b9081df03bc5a386ef145a2de260fcbd917b52e165ee8645170930763de8644978f1d6c5e34c13937e30043af895318252ece5d989d083ef2f640fb49419a5a250258dcd2d163518a66968628928734ac58d476992861da260dc9431a2d144e28987689833144c68b43b198c20ec24cecc611339305e6268c6486230c4461b4c15862230e2005c311001502ce0598c36980302cc61c49bf8166002a2c6c9bf0b1918164df86048ac326fc61a439387261582308c3930c2103be07785608eef1ddc4e44bf782f63052398c731045525864b089d2842b003410a4b5f96be271a33ec67d13952f8e60089cc97bf082c5fb4aeb97c6271a543cbdf13a51dae3b589d2897312e44e64a3392ea28ca3f7c1850fdd0c2e18589d082eb0834543412d82ea04b22c3caeb13a512562c9858682df0edc24a416b82d6))) (q (ReplayFast.packedGroup 6 0x2cc45ab83931802215441184ef138e02c414989d1080a375c6c18c6d138a304c4a98aaf133617cc12c8b4b1a8a161c6e28c650a8e2244449895116d6257c2b08a6119e6246c1318df911fa0b364d486cb0d921992131cd071ab2098c4e642bf96d6257c2c6429393a62214280426399f61e04688877511aa1d1c6a687a115fa1e9c3c4817305121c2c43241539236271c0c8818f008a274c3da89d11206119458989cf181e224c2ba89cd04c60a4c5578835138a02e40a982bf01162d841c78a2501ea16dc16689f2852701144e989cd1ab2246c4e38191031e1ed44e88b13139e10146eb89031b8a303c4498575051637e45ee82d718da35141498d091b0623c414f8b5716d62bec1c9895f0c8a30042b0875f0c622d2c1f38be90a8e0c844e380450322063c48d8903139a096433d86cb0d9219aa190cc6318d21dd43a387a10f4e0a243a1892b126e1cbc12a8ad6859b0bf41fa42bf92a22cba14fc951156d0a4e4e3818f0a89098e4e3818f1392151212ccaad13a5095638388110d4e1ab45fe41e98e860a220efcdf919190626058829e825b324c1c941119bf21cba03acdf10c0501164e38111058a01d44e68859008a246c0618823017e1c7a088c045138a12144e6807510b227e44a888228187063c0c887b480ab16e43e4404580ea273442c80c3138e13b402289cf122a015432840db8ede2cea02ec5c31045015641189010b82170c2ec4045938e030c51b8075139a21641c589d108c60e6408889c5058a054c2688bbf0bca012c5b0804502ee0962022c075139a216402280bf104501164e5838b138e04444e282c5018628dc4e88463073213440a985e50096095404784e509d2189c08c83ff094e0b9c22989f109da01d44e688590d361b5409681df0bb6137c328869900ba015442d897d05760ddc1318323008a295c33680db027e01e43908c80825b272c2568399032206240c6836509a6246c4ab8900822301d44e6885916c2271c1c589d1022204b406189cb055e05dc25684e509d201d44e6885908c6208c6218965017e162c2bf82c50ea207a45508365006e168a0f4c9cd0b362f8c4d982e702b305642544111822202fc4e6807510b2208a088c9c702220b2c4e380c3146e0aac26f4111939612b44e88399138e030c2768a3700ea273442c838b03220624513818d05260d94550891b081625e448184d3139a166c42c88230d3a12e45f1882d0b82170c0f48799161220cc41e8b2504561d740e38391132226cc36c858f103e1c6c37181108543138c68441498292273a061c0c300ea273415080bf16dd0a8623e89d8829321ec3ac40c388fa0e2c4e380c308fa271c4e58149068a0d0c4f989c705960a52061c9c5058a0ecc06185b513b105260a489cf08fa27344e589d1113e12cc24f4149938e11f41508295057e0b3416289cd00ea166c4e58859071627442318399095a155c3d7849b09922b0c35d88ed02b20c841738003095205241fe897c8543273403a89cb08fa274415089cf113e12cc24f42a1938e063c0c681890322272c42c82a115ca246c46e890088fb082c4e3437192a2208a0a4c9cb13a227341cc84ad129a2f8c34e82e706e216dc0a4440b95ca24ba1dacdc311a10e2e4e489c7071613b4271438b938e02c41c582ab05350e2e10589c6867f35c443f43218f2e2b4a169cae505a908761db83991895030e4e38189043a0a5203ac9c7059602c403a82ab08f501d64e380c309da01d40c8891b0f6d030e4e382cb0162123203ac0c3138e0b2c05889d1055611ec0c4818d05a6123427284e9112a37e46c1846300a601d45b58bd9109e2f740778c010ebe257c63689cd1ab218dc679891b106a1ffc5b083e112f234241c783b716ce222429f806116ae023c08582b115c6158424a83210c4e135c3188a0d14c213ec3b68cfb14ce3134688877115fa250c43f8ab908562e743fd8c27124e29fc1ed42d393a227141698c808643014c2438ae3098a0b9c5e842a1895a0d9424f40c380ea27243ff89cc80eb01d444a89c680eb271c16580b100ea273c30c8915064225dc43c840b0d560bd4061889f1399030e4e28217093a176c23d8559054213a42478487092211fc061833f14f227244e6853f152a26ac4cb838f011e1afc23e8762867f27144e88153063e2724147853f07160cfa190c32113f601d44e783b5138e064445f449d90f224544bc89c6876b0c844fd832113a213444e5821b138e06240c681e30c110c864e382cb01620c84155847a86430c8403a89cf138e064445f4321938e0b2c05883b508f606340c481911ab20c846c184e509d2375c4e88c6d16d62f644278bdd01de30044a98b4b182601d44e789150c32370c6fc8d451396257c48189d512f22d5c1db856114c21da42a38609010613246798c1b093a31b44278bdd12be2dac30c8915138e0b2c058847b032227545ab856114c233cc67d831f1a12344457e8a7d150619ec52185430cc512766a686f71bce37a415888970f5a0ebc2a18782876b0aac4e34321938e02c4165848c863f19445db4075938e0b2c0588075055611ea161c37506f22772088c81314e620342c48bee80eb271c03a891b03221ed203ac9cd192a01d424389c709ca13a44e88399139602c40888ae30a7e0e3c52b854f14a904464e4854480eb271c16580b100ea0aac23d4075992e) (q (ReplayFast.packedGroup 6 0x37cc62241119be60442301cdf30c051b966f88c44896337c425840419be2044201ec041007900fe01f803c8db7372c6ed457b9bf215ea36ccdf919051b566fc87a68c7737e431d46bd97161dd2314c6290ee9151e2a387748d672e2c3b846ad8c521dc2318c6290ee515862b086308d571ef431846a78e462c6a34ec7231a9d13ee57e8d4e87e3131c4538c7c83a30b440e883f088fb279c27d43098d3a0c221bec47d13a5001e1be800683cb1a740f2458f8b1e274a326c64d139d14be0128a5a854b0a944e3449d888a127210ec3ad04390f8e2978ac684270f8c5b5895f0ac105461098150893312644e640bb802a02ea34ec1f71839171e4788c10817b064c4f780bd00f5002649b80088b1712cc5af8345093d0a961528b4c821f30ac08789e5167d1206489858a83c720fc412417d83c612040be836483c712cc26985c703c51a5e259820509a62fcc10e46858f361a122d0cb550b422f4a349c9d312d22634330468f921a24ac48546738ce6274a0bbc9d312f61aec0bb433f8fd2356419f46438d261a5c32141f783ee0782299c2f516d914664e4893910aa14cc4dd85bb12120b545a7874f0a321c3a336ca851405199e29e8705123619444a74663939e1cf42db891d17ca285a21fc445072e10fa131c26313a10ed643c8bd283cb245c0f2829086ff0dfc1da423793a608dc33b45ff93a621e433b45f593a621cc2ff451192461cd42fa4237951e197a119c78902e623a2040cc710f122a6428884bb046e08cc09a80808caf31c428845198ef21462327c9d305aa054a326c9d11bae10143d082628c4f280c5e485888be7272c1c685f28873272c1cc84d10871182e0b986488c1327142c986e514e1123e29e8c47091e182a2f9c9870d6505ae0b5853d1236311a2f2c53d0e92323a2edc0e3129516862de85bb0bb1162e41f858b1049163e0f18b288b1b0dfc6e1458b8b762a7a2c4c72915550e7e1cf8c888aff1bcc46645058a0a27322afcbdd165a19122accbdd0c8a157a288c78904ea2a6220cc9cd093214421eac6db1389049e4e78449072a0f5409384190459155e29e88208a13246c612450593361a72148cc2b17ba0e4c6198291185630f4322440f8f1231fa0eac91b03aa103a0f6cc2b01de30cc148858d187a2bc40f68b168a030b542de8a4487e3015c34743ef87e229241f7422585f60c62100c5bd0c6907ce0f98201044913ee601866c891f14f4327848e87d7147c33389de844b27443a6822511c10c9e1f5832689eb342445e44c989ea274a262c8ef07510ba66158b2b18e21e2406088df05d112a632887030d262eb2253cb77128231c43c488df15e112465f8849085d3043c174449d923a177224ac8b504550ec65c88c3b076112465ee86451859085655e82e70429120624089c6891f193462344539b96114a131c9cf1b8a1014131447f86860d144f7447d85aa258222fc73f1246117a191cdf10645114e6eb87a51bb637cc3a2828916b21d0a205cc2b0c8a270c3bf87410df10fa66e583e887ff24e443c83fd922a1422184c30916ca19121d9c9150ca2241a1c8c7a30f4a16846eb438b9142226a1bbc5ad06ed0dfe2028a9a857b271c15482bc842b274449e821486ef13c4115430d8b3229c2184cc3f1892271457889a1187907863088bda82ef274c4cd865e815b305437e4045938e02b40bb8045058a02c438f404583c2011414989cc83c301144e281e1155e27320f0c37713960c2402289d3138a1aec05689c7139a266c1c5889111260784010802300fe25244b6839104b6272c34e8be312a212e41bf830d10a22d6c40f439181620b2c029844713da01820f0c04513a60e2c1db8309015a272c4e286bb139a1dec4e7899b13a2271c15781e1096a239c47880b115e50786231801d004a014c0bb82cb03c10e2e02289c502a627321bbc04513a627141bb89cf113e27321bbc309015a272c4e88463008a274c4e286bb138e0abc0bb89cd0ef6266c0a98855076e02c425a88f10596014c57988c103c2009447343098612011414989cc86471e8c57c432181de14141c94309808a27141848aaf13990c2602289d3138a1aec184877b139d0c2618489cc861f0ebc35c4309939202b44e589c5008a274c4e886bb138e0abc3bd84ef061229644cd830f108202fc25a8af309fa06dc2d1416987ba14145bc40ad815a011414989cc815b0c8c19089cf122a02b41db89c712f20b1402289d312ee195c10686bf06ee0a540b48437153d0dde1db820d0d7e0a5421b876286470c8402289d3139e25dc05683b7138a1aec32b432193a202b41cb83b718210c3e4e983b71336161a056c0ad008a274c4e789770c3221e448a87d90d7e1af432885090cf619a429a895c859b21e40df42639b9237c418787450c061d0c144415393a6266c2c340ad82a627ec02289cd052627441318463080a375c4e98d831ab22f7416b8c6d138e271461f86390d762abc4cd85f304b21d844e58d450b0e12d46e28891112633cc5b3891b07c22d5c14f839316d630044af80b10596014c2b0895314c22d2c3b48cfb1836151c19088fd127e0b3421d8429105a288c05643218eea1d1c3d08df911aa1e9c6a682890e861cbc6f88b01157221fc6b78d71150a20545068afd1a22138c684426382a6271c0588263058a1c7a131cbdd05ae273402289d31392) (ReplayFast.packedGroup 6 0x20543228b6b12be0bfa21fc8e31b061a9c43f837f1406358c34e849b165635142a981d888472e1c00389d313a20e6423f421f89da10fc10f82568723192412a88e5039d001e4e78007067b252c32843179262108a187c871143105f642a88351059001e00389c9170e27444e984e3075a11fa003cc6d170e0c3c00389d113a6085c163821b0e1a00440be4007939e27444068bd310fa21ec4e6881513a2203402284e31a1233cc32289cd139e2f4c43e887b10262d5c0f08bf10ee62f741ee86ab169622f43bd83e10a26244c3288985168a24dc495825510d6274c10b84d1067a13942748dd71b86360c5b5808b0426257c19688e31ab2099c3a380071a8a154c4e184ba800f375c6e189cf183621fc0038ab90f122c0447483910e0d0c3e4e789cd138a0c5c5e9860710f60c3c42c895110450c3e63689c5187e0c5c0228bf1139a273c3038bd310f6204c5ab877303c22b3c5a58631055e33cc31c800b07c2144c4898b871bae370c6c18b1d15e61fa45788a8d1ab20c3c6a288350e7e1fec2a987ff0d7223a468487ad11c6040c25d430f93a627344e88045170e30fc4e28639062e273c3038bd310f6204c5ab8cf318da2fc400583e10ee607845678b4b0a2618c458e87e915e22a346ac847709ca13a451b82af18360c3c4718d0909c50c3e4e984b30106273c3038bd310f6204c48980091b86360c4c28651168a24ac0038c71026a05ec12e81cf141a111c44b830f131512ee506866c800f151c6eb89d10a4a19b459d837f0bc6358c0038a02826b1dbc25d813504de08ea23bc9d30416127c1a1858a82e3370c3a389cf073e11dc6b1837f02f605c4518463199e601145f8863900160f8428989cf17a621ec3038913139a00245ee886b130a19442718b451a1224ac45e8255102a33cc02284e31a1218e432289cd139e181c5e9887b10262d5c0f086eb132a2bc44718dd717e22dac4af861b04d218c46ac8632902b21644a888228c67370c6c18747139e21fc55c837f1602280c1c88d630db212641448d4517ee154c4e18040862f274c27689d1075a0c5a23fc9d309da0aac319820b08fd204e5b481e2901f0aac3e0480d93a60eb4617480196d6307c5f88b1d0fd319144ca47d993de0a5a3dec8010556266225dc76f0cae2a6409a84bb04751bae5f883dd16f22d5c6218b6a893f274c259820b093d06a64e5883510ba26240d4455d938a187c058855c8d1731b434542ff987e27145f88bdd05fe1baa382c9230e7e1602181c22706051b9e10582568dc71f8452946e18a762e822c0c83508ce16044bf41a9939614e441a873f0351160641a85810fc91a2e5788adb04ae1eda2a9c989106a1cfc2a945f19bda3564581430381620b1c10b850b16e6194c181426998d609a435345338dbe14cc4f545e596f2286c1ee459583c20fac60f45238c56246c41a85950e72148a2cac24d0d1620c2291c1a912dd05ae389852282cf33cc5ee82d717e2191441d8c01159e2d2c45e89c50c7230fc41a8c1b15e226fc3db83dd16d62d5c2ca816702d515b659d8173138a05fc4258cf3093601145f88bdd16422dac058895f1346191461f8c6d17122d5c382848d154e0b6c32985930606076218bc31713a501ee1b2807b017a191c17883c28abb1b8c155855c89332cec134849a88ff11fc14b43eb96ae310c5b543d5907e179218bcaa7041606540c987f286172fc45ee864502d21dfa180c9c50d76273430487170b3621641ea84b90a1a1b8437382e311de152429d856d0be20c041f58a6d062d04c631589cd093204c418547b7983e2fc45ee864516f22652237caf518323222098c13108dd18d65b486348833274c09884188f5f0cd418c47a796ee306c45e8af11a120c8440d4363906a13ba05dc35506c602ea154c9c70552060c51c479b8eba31423cccb3b0f2f1d7437c47818c8a1d8a0d0c651034116362c68dc48ef71dcc64347798622321a3bacc15190d1dce0968c148ee31c0c60a4763989e3184469899c8ebb31c43c488de8afb082c2be41df95722d740ef452590fe0e7c31b8524884b13ec1cf8d6308490dfe55c837e8e1f234455c8b5d0e8e1c3a3accc41138a15a43b0475190fe1d321bfc42b06fd0f2659d83c88e9f18440fb8c010d5626b42b0472f90fe358c55c8a030e5d1d163d08ab90e8907ce0f9824c8e9b1d1c55c81e88e8b2c0436c804117ee0a22133c6ad0d66238c53e8a8304ce2bc21d9c93110e20eca336cc6b0d7a163c3a38d450f4218dc33643c99572358c2158a0306ff0dfc1e489ce8937185c48f43c99b8a1d121dfc3bf0792126a314c631141618a20f4cb010f4607a23a2cc6719161b643a2828883d31b5402081e88e8b2fdc0208111080a3754468426998e205fc134473595721624397cb0111a21c3e6f687a502221cba0efc42b03bd163e6358b3b0e460e7c38745259a8a2cea102c20509a214941a2858e8e5f15ec31d8288837f06440df43ab8c7615ec1d547299bda180a391cd590c511c8662783b083bf1e940ef470f8e8e2ae4387437f96ba1e9436c828917ee01041bf81108e371e84336c87f0db22ae43368288861330ac18482908e1f2c043d187078dca0104648466d960201045fb44779ac6322455c8b0107221b641d58bf70082044423b866d11a104b6308812d03c11c0e60f8bd911e51bf66f987448def))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc0da8ae70d7105fe679804517e2273400385950eea0f8460a89d1076a273c2028dc51bae360c5ee86451242304414584e30ca2246c49589371122224c4788d0904aa222c5ab8b6b171a084c4af832d0d56308c54688e30a2608444e68007182223c444888931116138c058892113920edc23289d1076a273c2028dd702fe022c5df8517045a111c512885f08e105fe0228007182225644ab8cf317e227342ca877507c2191460a8bdd11e22244449888b171a1aac5ab82131846144c2718d0912be2dac19688e3151a02c448d8921126e1944145892b04aa27241da8dc51b06271461f860917121a9c39187470f420aac0bf869d073e2ae458080410c760a242f8857a842306ac6a281771882356430d86ad04d21d420e3c14b176906ae4e884051bae306c354874703d22ae46ac887e83470e7c3a6417f923633cc595817f141a2b7c464412795e6269208eca2b023a27144e689d1024e06ac523885900ba02fc2e081a30c9d06ae22282af139a27140048007113e110c4cd86bb096a0e9c05881a302a6096447b88f112e62bcc27e873d10820e1408184ef0f5a27242a186b90f0a0bd41718a1714e222cc2964127939a2714004800713360a2c3288301139a001c4e286bb1336246c32881ab1ab213b44e8811d000e27344e2889f0d76266c30483d5016212d41d381271a1221542a782ab01062a9c56488d718b9049e4e8811d080a375c00389cd138a227c6e28d830c7231b402286450b2a30fc5ee8bf10d76266c30483d516ae0f744ca8af119e62dac4af8b890c2e30545678b4b151a002c1f085130d4e1c8c3a387a10162246c43584b5074e049c3178363165610946a2869d1602162439388d11bda180c25882890a56107c324820b0f79049e4e889c908ae13b40588aa7091a06540c9843d085a0d944998a230c0201cc4f780bd088e08b451680f301e2049a0d5c2590d8a1b243658a710cca166429a864e834713b4373412780b20caa08ec9c5000e273444f89ce80ab18bc4e489c502e605fc3b781d91096205a003c0550162274c0038847042211fa02ac9d1024e20340e389d1024e274c00382170cf20d141a18b8700aa0b1c38640558346371400389d3024e145c02289cd13a220342688d59073210145c38dd718da33cc5f88bdd0c8a138c48d86511a12240c2328bbf0356238c08e885900aa25942238470823b2efc08e8b6b01160cb45da8b57144a0e3c52b41ab808a138c684864517ba33cc5f889cd0b2a1dd41f08c151b0606ac42c805509462d845ab8d4507ba1aac5a58513117a163c68f876f0efa184c34883a8835734243ba83e1182a2dac0458b7901822c4435581aa838f272427141ab975e19b20d1c9d313a2049c10b80070cf20d141a18b87058e1c3409389cd13a62744003880d008a2f4c43d887d026a022c5b5881316ae228444e89130a2e33cc6368bf10b2a1dd41f08c1507322dec27284ad099e13446ac8b871bae2f74435864509c619444c283dd1a122d143558465125624dc5a58bbf04aa144c45e811d0426111c1968267176a238c51281a310be0acc16e8b328347360c3b7858118d614946a283c8826b21641b84127824e272421184e2824f33cc636804517e2271431c8c3f00160f8400389d11ab2274c2028dd7095a27346c184230356371417f82af0346216402a8b6116ae35140f08773159e2d2c2898adb010604ec11d84e309ea274c4e88b8708ee1394274813b047e0abc6e28d59073210146eb84ad15e604d413a8b770a8e1d1c3d086d905122fdc0208b01157221fc5428b1510c2049c0e341e783c22fc420d87e8838f09bc4ee41a3808a27346368dd7000e27442028d59084606ac6e282ff055e271431c8c3f170e274c256891b0bba068c56d8af110022d5c041813b047620fc0f18ab10b7a1ba417a81e71686204c59281a5038e2fe423d41a398da01145f88b6b0ee2307c5678b4b19e6108c2718d09117a271431c8c3f00160f8428981ab13a2274c4e68dd7000e10146ac8dc505fe08fc6c188e30cda04d63c48a8314fa0abc5c389d113a612b4041820b027611dc11d84e909ca195c13a8135054a041c33381a3054d0bfe6798bf1138a18e461f800b07c2360c5ee864509c6246c16b883b1a1221ac60a8acf1696144c45e82ff10b201545b08b571a8a0f744ca8af111c6306c33687230f121d1c385871a85ff138c6848cf317e22f7416b8645107630545678b4b117a271431c8c3f00160f84289891b10d6360c5b5895f0f6e2de457888e30cda1e2438586ad0e8e1e8436c828917ee01045808ab910fe26fc3538d4517122d545ab85bd0b76123a0d5c423138a27345e9860710f606ac42c8951104506ae0228cf3139a31b46eb80071ab2108c5e9889905fe0abc4e28639187e181c43d881316ae228444e8b8713a612b44008af1087e28dc27484e517e227143038bd310f6204c5ab877303c22b3c5a58cf305fe18e461f800b07c2144c48980091b06138c3288985039e34245a288e3125606ac41a87fb0e0906ae6a28c1b0a8e020c3e1813505c62cec2928d6306fe280c32488110d2a06ac1c8443f93a22e1c23b43918e26302217fcbf1138a18e461f800b07c2181c5e9887b10262d5c3b981e1159e2d2c289891300122f74435864509c619444c281cf0dd634241c88995117a2bc447186ad087e) (q (ReplayFast.packedGroup 6 0x16645b08b5515aa1fc40cc856e80ab001c4e5817d1a12272431b8c6d1a8633cc6c1804517e227446eb805513a605dc4bd89c5181a2bdc1f08079000e272c02a8177138a274c02e82af0306001c4e5817d1392274422b897b16c212244dc80fb071e022c1cb8c05058e071c0ba894680bb001c4e5805502ee274c4e2817d139201743e28007139605dc4e289d302fa272441a8b610912246c1c7808b10d630145a88b7e80f30ed45b08489137203ec6e28595109a215c5b5808b080a02b44af8a0d16961db445e8b770d521d1c0f48ab915ea0cfc59d858711c623c40538b5703de2fea02ac9d1000e272c0be89c918da011402a812113a2001c4e5817d139201e405d80fa80f301e400389d100aa023402e412196c2122407d838f07320484268808b0a2e30145da8465124104866798bf1139616543ba83e1091230544e880fb080a0ed46e28dd70c6e350c6c189c5187e0844567863916ae2d2c400851315e2306c35487470f42272c0be8d0911c627144cd86bb16c2215c42683b51b8a25ec57b86371a86360c145865112362484495888314e216643f58aa51ab214d443f8ab91602010431d82890af637b44688a031ac62cec0ec86c7129d029e4498891139625ec57b88350516246c490886b111e24ac5bf88c90c3a256c37f85f280f327442768007139601540be89c9138a1aec4cd8079030602ec2ae89cf122606a203cc007139601544e289fd00f1025e29d869510d21b8203cc9c513361aec4e5897b15ee20d444888f7111e21ac4648aff109614d418683ce80bb1b8c4e7405593a2001c4e5817d139231b441a805d055e04745b080fb0172128c1c7839900aa13440458c05058e071c23d84650cba240c48d4055808a001c6798bf1139616543ba83e1182a2b3c5a5851302fa342445e89c50c7230fc41a84a312be2dac4e880fb080a0e645b08857109a2d5431b8d431b06194448d80a70bba240c6e2892b00aa06e40e5815116ae2004578814a80ab272c4e28639187e27442028dd70c6e350c0908b7718362bc40f3812702e627144e580550aa21c4c4c3405d93a2001c4e5817d139231b441a807916c2194448d821d09460e3c4818465012e054c268805c82a727440038097080a33cc0228bf117ba0b5c322883b0eea0f8460a89cb0bca1aac5a58513106a128c5b58dd70c6e350c6c189c5187e18e43db8af118361aa40538dc50e8e1e8436c828917ee01045808ab91ab221fa0a8c5bd0a7a311a0a5cdd718361aa43a387a10db20a245fb804116022ae46ac887e824f199c5ab41218d521d1c3d086d905122fdc0208b011572356443f411d800e272c0be89c9017603ee4e789cb106a2d5463c8197152102ee058821e80bb022c02e40a78ca2272c41a87e1126a167c5354097939620d44e7893518f101fe5bc876280f331b403f8007139605f44e88cf3008a2fc45ee82d70c8a20ec3ba83e1182a375c6848637106a350c6c189c5187e2b3c0b386391696144c3548097080a01e46e28747123617943d084a3132a2dac578895f00ea2d5c206848f0b7a2d5204bc9cb106a273c3f089890e7e186449185a5069e1762046c21709da001c4e58835123621ac181843880ff13b4407407599e6238c5ee861b09322bd455c8b010dca0a245fb80751bda23445018d591ac501e64e289cb106a1f844c4873f124615941a78a6b16c21f9c0b04071855607fc238852f088d017660281c6800f0174003894480bb31b44e68007023a0174636811d02fe0abc4e6800713a20ed44e7823f073212b403f8097148e293c42c80bf0b820b4c52f8597024d01760388a4710b201742e082d5182101c6003807111e23042038c213008a2d5c0bf82af01622bcc5b58bd919e627340038dd713a20ed44e7840501f60b1c2ca808b0b6e01c44e789d10d76266c0a984b5076e239c39e814b0892112c26a84cb04a501c66208c3110022d2c3e8807111c6342427140718356351441a897b1372086410686bf02ea19740c08071084e0e7403c80bb011a23ec06a835706b2067c1e64071855e02c457989cf13a206dc4e789d1055e02c457985b702a20b540cb8663096e12f41ac836100e2183c08481070242029c0d141b791fe22a40db421995e6273c4e88493128e0edc0e3814b11ce11842288b928357306c5468bf10b2a1dd41f0851313a20ed44e784051b8a375c6c1813702e61c2c0d542139392138a0dbc465038d068e31e8a2081f72fc42ca877507c230541da8dc51b06271461f8acf0c721aec4cd8009155e054c12c8b4b0ce618246a28891112623c44b9851311162d5c58e87e915e22a3460d81a301f604da0d1c8e31a12138a09bc7231676068a07dc9c503b219043898818812f0ed44e784ad073208fc15780b1058e086c3e0870d09d213941788a170232025c28c8bd50431025e2018af3024e03ec2db407f939a001c08e821118da271435d899b0c1205fc15789d1016201fc57983b5139e12b41cc823f10aa153c09384fd04ba100c48e846d142e0bd43e1407f9392001c08e83b518da05fc15780b115e6273c25689d10732246c03f89a70b6e1cf409b8449034a112c0db847b0f5a0b040848bbb051e025c041820b047508464e2800913361aec38488f103c6174c52b85cb0bba259c426890f07e6220c38987110a6e19d433888fe80ff01fc08180dd075e) (ReplayFast.packedGroup 6 0x7c40478599071e0f242d786dd0c4a246c1a78494811b1cfc2d58975106a02c400382ab179a1234378892302462c9c07480e70846082c5e68835177214ec44a8a2b138a09a4058848d05a20aac51c8653060e0232211c9c908ae0f6c12e87a916c510360038c070b6d023604689cc87ff316414a81930b690ff636886d30d350fce4e588030bdd0ab64f082ad0d990fb663683d58c8a2f7416b8bdb17e201fc3b18b6b0a520f721e7c8e304290e3640186430d1a0e321e4c105143d0f1e55a89d28783273c222813b181617b21d7c3ff13a5097e4e6846704be09321d3cb6b12be07da166c18f03220b320e0c4c709661f7c0e08538874b001c1ac8661098e28721cac359164619821c8c63f072208ba035c06b0e2a18fc1c8c4c7041a197a187c97112d611a45b042ff88ce20944ad85a881c320d4070830f0f220bfa1c5cdc513a6319c442864c867f0cfc4e9412595b20494519437784160ddc4e943898f7617ea1bbc20d03fe0cfc11b4371824a14521b1c0690a290d860e7838f10b2215453d89c881730aac48d88350f6a030c05c82cb067a11ec41389d286b3274c10681ff0bbe0cfe13489c4867b194c0c4430f906a20b2133c267061d0cb605a803e83130aac0c4430f8126197a16ec653052d085661582dc82d721642a4859b0bcd01be0068015170100fe01f82ff112a0aac10580b109da272414b848d1456065432982d1138a16c4183806f13920ffa037c9cb0556248c39f86b508d6150c4e6806f011a119c0b5403f85fe001c44a82ab041602c427689c90966020c50087a916e20c3c14b848d1456064c0ca865313de0b4416782c1138a0d942d887f500020c1c252814706ca271432981b50a8604fc49186690dc21e1c34c886f0f66096c19686f504fe0a140a2803f0282041446b83cb078e0f141d7897d05060e2c28e843304290c3e18789c907122732196c53106ed0c3e49180830556082c05882ff09da035422f85f905ea14541a187d88607215441643018a861ad217fc9c9063d0b8e4e689c910aa001c10582ab13961ea425982e31392215400389cb01060aac17a82ff0f9220fc2e88a5c85ff153c03442e38a9e1452034c36f11ae01a44f442e18a7a2a42097c4af16f230ac4e28c410d3e04bc17442dd96761e6c0bf426584ca15fc4e242d58fb623bc12686210c95067634a819d08b50b4e42283ae82c30c1c4f18160858f271430f86f30db90ace4e58a0d0182201c45c86df098e2f02122cc2b17e22f7416b864510760c444638c6d169505d6627821a82d7272c26b84090ed6131c4e7873f048900264e68a5108ce1d543158b3d0ac605ac004885310c605d2157c10110cd0a9e4e68939060e18345be42a1939a1eac3c8878f0f2a158c40385e0852727244828b7504590a3e4e586df0b52159c4e783c10a650a2e050814702c6277213cc04f174909de4e98a65150d09d6439893107f909ce4e380070556020c5e78269076a273c09c84c313ee08bc04e820d03fe09dc538867704de16644e6426f939e130c1db82d50bfa2c2a134c99b1399099e4cd89cc80b7016402d87ac84b322bc440822884af2eac19a827280ff03bc5f8864500fd095641f83ae804b008c012801f074a239a129c0b3118e191441d423b939e27445768227800e21d417888ae843f295c2a780d483af272c41a81d6843b315c3a08b3908da14ec34a854c8267081c099400b92461ec4005421b985619141d841d7939e1cfc0eb421998562f640598c1f118e2fc45ee864516f21c8210bc3931036073c61542138ec21d7c31c8c2b0165084603e810301b107be4af8afb16d6073c18441e785a231620ecc4af141d073e00389c683032c040c041cb800e271a0dccb410371071e634872b16ed06e667986a6836f26dc356409797e2025a0c0c6e511a206020d5c6e503031ca40c04087810e0d920d4c6271399068e5d18750833f1aa457a874715721e8458086d9008206065fb828882ff33cc24d417790b216e453b417593921ac4126888d108615ca0b9c71913a5059e2c982da82c320d41f6415390fe182c292414b8e8e1cba093cba318361d1c43f8126826f1d1c093cab9024327446eb840503d1047628088390b0503ee5bb8136817731ac39185250e9902b62e884fe814f266c4e4885513921d2c51e409797ba314a046c8550d49022e48d890280f3164c36b40559b061aa457a805480eb0b9402ecd830ed22e8c3a387a10db20a245fb804116022ae443f82a118d101563a38744808b375c468400b8a761e32004c79d0d09001e4e68055052601544238007044e002c003c0071396002402a8ae91389002600482270012002e00389cb00aa2b741d08475042e13b441a833d16c2194448d80b9012e0b1c181850b16e6154413c842d098e260417a83950bee317a004c4ed00aa001c4e5817d139201144e2862b134602c400482af023a060c0c3891904ae13e456282e112620172004c0071a86272c31b8cf318da01145f889c50c7230fc00583e100aa2c845b58771183e2b3c5a5851309da02c43458c1b0d5205f468488e312be360c2b68af5157210ac4e584750c8a33cc6a18bf116422dac3b88c1f159e2d2c60d89c50c5630fc0be8d090c6e360c4988485061e28645b08887001219446e2884d102605ac5ab88d90f4601d46ea88bb116e073c59e852280bb))) (q (ReplayFast.packedGroup 6 0x12bc0418aa3041621d448d8069017e026447888931122254404f8841014e019c060837310be153c4af8c6d16ae2dac1488d4517ba2e3461582d70166158415f821b19e6306c1c98bc70ed222144e8840510f237146eb8d830c8a0dec6148d591ae227246848ba310fe01ec471874717e22cec0558734808f08b4001802f008e099407b814e8157146c59540a781060bd41798783018a2a7204fc9cb01060d8a04cc01b182101a602489cb0396020c4e382ab02661ea410584af0e02209404c883f0b6a035446b80d9152608b4034849700520d9204cc9cb01320bc428a40498092271a047cc2b17b202cc38188c7169622f4635887f15722c0402083ab1bda23445018d63167613ec6a18b2b10ea1562024c049013e246a024c01b139a05f468489c90c6e35645b0838f137233cc6c181cb0556082c322848916d62f6461580b30ebe12bc4e88dd7080a01245ee80ef118e1d9c03d8bf104320fb41da85c70a2622f447181b71b8a2d5c3a387a118da146c353887f15722c04020863b051215ec6f688d11406358c48f869d1a862cac097827318e21e2417480ab187d01ee4e883990162072c155820b095e14fc53d810500f5012641a81cb041621d44e682ab118a02143fb85ab0bd204ec1cc817d13922d841c78489016212bc024801b03960aac10588c50b56021443a8399095e100448d8a170bba0bd42394049814e000c08280490792301413280f9011e271416882690a0e29c430f895503f1029e0e5857d106a082c116891b051e097458788b108cd027e00d88850bb901ee5a3829a80e70bd41e58b3480d30dc41b74059946a13bc5cc836d0252044c520401b8036271a01dc9cf08822e0a00dc895139a271c058803b139e271c25782ab0416001c1d08059138a2f340808297091a01a41288a4d13de18ac30f809913a2129400d809f099a272c3d4808308862dc417882c106da01ec28a814311e901a64e3820b179a0aac14b842d138e01a400d894513a101a601d89c7000e273c1d084af041616745e682ab052e064c0ca82dd091a01644e2810104d2272c2218b7106ca129403482f107ae0dcc28a807b027a031442f8bfe80d3271c02c89c500d21b044ac803b139e0e842578bcd04160aac14b8193032a272c1b284a5000e2dc4246859d0886020c16e810104d202f403980e501e603c45ff807b05ea095427781231392241452082e71156246c1a740698076273c1d089c7095e2f3410582ab052e064c0ca89cb06ca12940038b71088616742468059138a040413482c714ea01a403d82f10076271c02c800704162f344e783a1095e271408082ab13962dc413482c714ea0a5c0c9819506ca123405e8073011e03cc078850f13a22e0c001824d0a1a029c42a845711e210f402d832a80d3271c00389cb032606541b282ab04162dc44e7844301060e84257859d00d20bd417982f1088e02f4039808f045a000c126892704aa048a03dc14713960b3c4e784af07ae019c1b98515027a24940a1838111660e0c26e84d880d3273c25783d706e614545378143000622cc0f9403b939a271c5e6803b0162040201dcbcd0396082c155805900f6272c04184b3154609d44e88a01027e02c416e89c504d20af414b810d032a064c4ac8365058e29d403489230dc213bc12689c90e76115c1a787bb04a216644f786470a1a29c417e838f007616ba086c07b1396072c500813f041612cc04182ab013609d44e88aa3075a01644e28269179a0af414b848d032a064c0508365013e01a449186e1021a248c0e58a01027e082c25980830556026c55189c504d20bd41e585a50d5e25543fe8a75049a001438e84470119043628a837300ce0e1c1c28455021a248c02c89c50b5a029c39d820f069e08a41288730821b15fc13f8285050e05140af83830282056c45983f505ce044c35b83810af22ccc16385350125039e09f82ab01062f8423880d3088e06d4002811e811b150c29e87ac80d3272c041809b10820dac41f806880f7271c00d827513a1017e04d806880b301644e8894480b32f3402c89cb17e60d1404c8655138d01664e3801b939a20d42118895000e02341058bcd0552273c15584af0162123416882dd106a0eb422b801b00061a5402c853b0d2a082c534813f075101662db8367123a31d4377822d05ea043409181a7035a116c0ac401b82c2115c2448895000e02341058bcd1456271413489cf055628e40ca84af032602c424682d105ba20d407389550d820c0c4168a09071e017c1c788350162006c00e801f020a01241e48bff011e119c2b882e7015e2904149864700b2048c516873316d1017e2d782db0332040c02f8bff08ce093439c807b0ac9066604689cf179a02c42468a2b05b6271413482d10b6e07c451589c5141220d4416895912aa2f34058848d05a20aac44a820b000e023416e89cf095e0eb436787eb0fe21bec04981990a6a244452581bb123a1ea425f41f18a0e07c430f8c3483e3271413482d103e1058622b808d139e0aac5e6820b1472064c51589c5016212341688895000e0b7441a83ad0c7e26d403e8077027227bc323809905d60f0c17e8161123608b417a843106821e2a211c4ef13910d9e37088b117d90b6e4e2826905a2096c4ed85930b6e0b9c0f8c2db02b2141a073c9c504d220d453a82c7049a1ce4091892706ce) (q (ReplayFast.packedGroup 6 0x2fa44e689cb138e0c0c09f82ab0c8a009448a8bdd05ae356418f8d09019a33cc41d88bd01b60f745bc8b5716d620a42ea85d709fd036e6e189cd1396271c155823f04162dc46158d830c8a31b46a28c4f0ec6129c47180410a8e05c41198b3a819b271c1058bf1170e0a6a020cd4511c604dc0358c710f121e6c1308c3e804b00940e589cb138e082c43a89cf00820ad45e9887b10fa2e1c4098af280cb0edc4388064816b271c4e88b8704fd010602080250396272c4e3820b10ea273c0418c6d056a03345e98b8710f621f44098b57034e2104412895116d6257c2c8828e808333cc0208d0901f5010605a80250396272c4e3820b10ea370c4e7827518da0ad404180cd1856360c6a288e317a60c5c5c3887b10fa375c17589cd1ab2204c43081a7108220944a88b6b0b22307c46382db16962e8c60d874710fe2ae413c8b01140601046b188db01b503ee01281cb1396271c1058875139e244c15a8083019a2f4c2708b8710f607244e6881310aa153c0d340b5804a072c4e589c7041621d44e7803f068a02d407d41a78416272c259898f06ca017a0acc58904f104de6a2849b0c2e0e7c3918ab90511019e4cf804080cb05644e840379b8a273c6a2817f026d00964e38025139e07ca012c9cb0656272c003813b09860094032808306da0ad412c822706e628bc4e28269006e08bc03380b1000208b40828a8b178626c404c8812806f21d409e812702de17f2012c9c7139602dc0d389cb03e6020c15a89cf000e28bc4e2826910ea083409d84c3045e246c05b8037049e17741db80991552039437689d10c6a209401280dd036604145838a70834f21040eb406580ca069a0ebc83f0fc5049e43a8083056a0834517833f046d01964e389cf1396001c43a81ff138a09a410684c301060aac1ca81d70cee05bc4e88143004a019401b898f0f5a0d44587844680cb273c4e5800710ea07fc61f89c504d2083433b814316ae1844109816f19e6039404c839503ae27440328c6d07c230ac059895116d6257c0fb88c71696144c01282ab15e6237c40d8af11b06130c09d8dc51a8a089c58783d11ab2298c0934065939e001c43a81ff138a09a4261813b01060aac412870104aa1f8c4b188d700ca089c2df43958162271a195c32b04e62712144c3df05110e264818b45171e2d4a17cc465184104de391839f026d0b7e5b5895f05bd03c64e8839b05f2288448d8465120502f605e80f10cbd036626188d701b21c540474359938e153c23842058c6e27320d5c6db035608142c6872d0c05039e05880e680bf017c1b542e3800e0e520ebc20b03ad01be009806f138d0a1e105835884eb0aac00387a8847f271c0034205850e09d437e40bb850e081436a401b8176006c33640fb85c6271a035c0fb0036163a012c23f004a274a032c06500d5097e12f89ca83db073c0f64047808e271a0b5c71702d50e1e134838913a50e0e1ff89c687032aa45404259800e09621bfc9c7003611fa0a7cb81138d04960a7812513a50b8641c82e083cb079414741898312271a139c27313a504ce003813282e7006c0b943718036127a1b7c52513990db6003876486c7001c55143418416006c55f4331800e301a195c0070b910c2600385e88607001c500421384261d62075c0eb16d50bae4e38007185602cc1888aeb17e10a863c982a0801304040044175985605d216dc8c7178e30da166c49b00590b1e4e8840d14410af630a88eb080d0a4e5ee807e851f2fc420d830885132c04020c7a1040a0104143c2890e86006c5fb4285859a274a0c0c01b0301099e13389d284df09bc4e9426984d2274a0cfc01b033d06ae00d81aa80ab006c02a4171803605c203ac01b00e9017600d805c84ff006c23b41318262274a0efc01b03bd09e600d837e84eb006c37b421b80360efa107c01b0d2d081600d86d883f3006c10241f3876a274a0f8c50513a5075e41389d2837f006c26441bb8f72274a0dac94513a506b600d876a834f0cc44e9416f82de274a0ccc6a113a505865e889d282bf0cc44e941598036134a0a7cb1913a5053600d87f2829716b44e9414391e2274a097c4f313a5048e3ee89d2823f29344e9410d80360eea07cc57513a5024e04989d281e7006c25040f1931a274a072c89113a502f64b589d2815725c44e940a78d82274a051c6c313a5027e43c89d28133224c4e9402d805a2732047c4c313e901a66eb806880f7272c6a1862908de2b443874069939a356443086bd029501264e7891303ad011e0df8188805b356431b8b368037006c01689cf076900b60e5801b095e01244e58083138e082c1558133123601a405f809911e2011c1b28497005a00a432980d501ba240c290885f018a119413c89c8808f072c02489c70556272c3d4808300d20264449889112a223c44ab8959017e082c48d84af1546027c420885f014e019c023801b0396271c155804913961ea425780831546082c43a891b00d202fc04c88f1112622444a8809f1082029c03380c106e6053442f854f070a0e1c6798bdd171a2d5c61582d70166257c5b58561057e086c6368393178e0a443b4888513a2101443c8dc51bae0edc6c18d45020a028c0628a6f185227340898d59139234244308ba30c7a01ec471874707f22fc43d08487011d011e06e854303ea011c00d81cb138e0aac02489cb0f52) (ReplayFast.packedGroup 6 0x2e6a02ec025109e00940508d091b8a12bc2028bdd139a01746eb81cb18560b5c0598c85000633cc4e38c6d0556082c1f08513019a0d845b0405d800602e44e3402599e6000c4e6817d1a12072c6158bf1062216544638c6d169622f416d89c704160aac41a84a312be2dac41287750ece371431b8d591b06101448d88470bba375c01284e509d20174328891b18da271c0e58c2b000600dc1f6828f06122d5c05f853d17d6174c2e581c50cde23bc37a85930b0902fe2dd815080bb238c02e80cd1a86232c5b88657003500964238dd70ca2072c6158bf1062227340018595118e31b45a58645106a209405f84a316d605f46848cf30eea1d9c6e286371ab2360c1cc8405037e029461f8bdd07da025c012851b0df2174c3a081d4819b22f400189cd0c6e35646c188e300ba350c13a80c1003502964e382ab04160a5c0b981d9062606940528314815b000c4e4817d13990286001817d139900962898a8d11c61a9c356802480ff210441c80d280f71a7403d40758fae197a038c8e30035019e6b181a8809731ac1b740478d661af431b8c6e808335146ac8546806f2714620892c806b2f741c983dd0f01000e00189c909c500963a380668007000c012820b138d009601289cb1236000c3288903006e19ec020804b004a272c050891b000601fc3288903006e19ec01a89cf0986020c00f80710576284c09f83a90a86011c05f88d7018a0372038c0250ca2246c4e5866b027e0c0c4e3404b809600945ee89cb0142211c4e8891b00fe2d5c61f8217138a35644e682d7185602cc1c988c70ca200d44e784051bae321426180831b8a351415d8a13013604fc43086e116722e446368af100e9012e335813f0606271a023cb491049010601289cb1236000c3288903006e19ec01a89cf008204fc18189c68083211c050891b0bba0edc4e68651120611945df80830cd60ea415d8543160a2e1c023821e8007009448d8651120600dc33f86810cf611942ee83b7108e00d44e789cb0142130c04180f90132271c1558071004a246c2ee89c70556026432880f9120600dc33f86810d0619ec1db884713a200d44e789cb0142130c041820d03fe27141348273037a18b436e8003138e0aac1db86511236020c4e7824f016e1bb45e181b30e02039c06c4003915e010411785fd04f610044fa8003009615fc056811f139902b637687ed0a6a062c0f580bf0596111c0b0407193ee026c09f82c9015a2efc58289cd111602c4602838f10be20b40388a96815b04fc1d48535138a09a404981bd0c5a01064e38651123604fc16483a90a6a1bb40d9870101cd00de4e3802517ba0b5c0508c2b01662f6c4638c850c8a2fc44e5884713a200dc03f8b5707ba05d41f384e317d2360c0568dd71a12273442c804107da208a020c035139e272c04184c306c610146158dc51a8a31a45338c6d19e60102056cb57004a2f7416b80a1185602cc5ed88c717e234243228c851a8a2dac10c83e717d20b7c6348a67004a02845ee8b5705be2dac5bc8035139e27442028dd71396130c0418c2b1b8a271c636836319e6010203fc91b03c6017c4e3813f060500de0128bdd05ae028461580b317b6231c5f8891b0ca2211c2718d090bba19146a280f9013231b416d8b4b1b0600dc48d85dd0132194407c829f139900de5b5807f18d2299c01b88130a3500de01a8b41006d028600389c680d70aac09940658ede233c19d4035806a07ca02fc5d30159011e1c78859144900d65c389cb00d600d411f84b30106271c155820b122a011c02f8915067a240c39b854e80bf145402f82f50bf1011e012804717ba0e4c0778b5717ce2daa023cbdd05ae08fc61580b318da0b6c4e5806b006a0ecc6eb802517ba0b5c11f8c2b016612cc0418d83138e09d4155820b0c8a31b46a289cd008e21ec43e80651026356461f8b5700be085c1c98841182e20946798b4b12a222f45c684a70ec61dfc2a388e3042a0e7c6b182791406162454288cf0182315c392406b806a0ecc6eb89d1004a2f7416b89cb047e30ac05989c704ea0aac105864518da2f6c328831f170e342416d8bd30b3e083c43e8d59187e30ac0128bdd05ae2f6c40d80b3118e2d2c5f889cb0966020c6c18d4510262d5c02f849107ba21044ce882519e631a447189510a8e08545b5851b073e0ba40ac4035876602844e584b30106271c18182ab122a0d0c1a2848b0906273401f806b1b8604cc1e282590b6a194412789d1047e020c4e382ab04162dc413a848117a6167c481887d08ca04d41fc82fb088e00d41c78358806b0aac027844701ba03dc01a87d480d7271c4e583450686082c03589f3031101ae67989c7139627341d98dd7004a2f7416b823f185602cc181813f1b06191463689151a8a2fc45ed8651063e2f4c37088c70b3e342416d887d1696204c45e813516ae0afc28d82df094e04dc6398d59139a0ecc6eb89cb1b06271c13a8d45117a2ddc2a388e300d62cec1b788db1ac630e413c40a1804a2f7416b823f185602cc3228c6d0142271c15580cc814320ec4638b4b0142375c1d940a19396009406d823f0966020c4e382ab04162dc4181827502660f2c1de83c504360d940798343068a093c05b8147101600fc2bb80290142058c1d9848113a21eb406a8447069a25f417d87ae81b708fc6158bdd05ae02cc6428c6d05ca)))) (q (q (ReplayFast.packedGroup 6 0xd6c1b840138012002c001873f106a248c4e389c9007e1d4c1288324801700244e382ab041627342768013138e13b4155820b139a002405a82dd18b20a5c1688193032a021c4e5873f00f227441d68457014a002c0df84d1047a03cc1fb8115098e0af413085cd0a71002e4e689c709da0aac056820b016a0b7462c82d1052e064c0ca8087139618dc6a18bdd05ae27645ed807913a20eb46eb883517e227140058d09094630fc6368cf3039630ac5ee82d701661d7c1f088c71696144c6ac8ba30c8a360c5b5895f02e62de460d80d9157210ac07d80a9005a046a054cbdd16f230fc6ac8cf30c8a00240e58d8301f600b45ae81ab0de2107c5ab81530e4d004e4e4803f065a003400982dd18b20b44043817d139502964e689c709da0aac056820b016a0b7462c82d1052e064c0ca80871396072c4ec807913a20eb422b8009106a248c05289c709da15aa052c9c5014a131c1fd83630572021403e80770dc216a44f7864708ce02a412e86910c3e0c1c0e88c27120a0a8a052c00913961cfc0568923106a0d3c4e689c70556082c0e583f30a721f7c2d388b906c6275c31f80db05b21f3c12681d3029206c203cc9c709da02d42b589c70556082c62c82d1039613b44ec80ad05ba002449182970326065404389cb106a1cfc0ce89cd100a27144d180790c56002449189cb106a1cfc0ce89cd010a169c2d4898308ce2944311893b071901e605280bf08ce14e426389830462026c11c813f0bee0b2403c8669000a116205fc17b0269021e00480ad1246271c155820b03960c0c5b8810d029a0d9409f8087043601e41db82ec816b02c44e340ad938e082c05684ed055102b64e382ab041600240e58003108e01cc489830113a202c406384b3016a09d427484e5015a16842d187ad06be0d7408180c5056202fa063c0030012038400180090b42000c0048913060201765ab8d091392350c42389d1004a370c4e3820b139a000c41a80b105d6002448986b50ff2375c31b82ab19e631b40e58c2b1b062f4c251887b10fa2dac1d381791316017446382db02f6236c50680c682f30bfc4e5400b860e00244e5873f106a21543f7800b049a097c0e08408814b00240e582350c7e029203cc9cd138a268c315800912461b8416a826500f1021e4e3820b13a22e1c1b88087052d04360e589c70556082c5b881f913a2211c0868241052a0e0c0c983b9029905d61b7840f10fd019e34e806682e32e8c2a3886118362acc5784163894e151a08fcbdb05ae0aa45ee40ad938e00244e48913007e2edc128865b153d029626389d71581012e615876311c606e43cb804a801305c46a189cb02c6072c4e784af1b8a30ac6c18cf302f2271c6368645041605d41d084ed139a03cc052863709ae2f740bf82d7138a30fc059821307c206145f88bdb0302271c10589cf02ea0e8425784ed01e6047c6ea83e502fe271426b80a502e2272c0b1891b0ca224c40588367052e04041578009087a0c1402b8239071e02b20c0c8c713a2375c5a584050a26306c06980d90ca217943a38ab901621e840808181054e00b468480fa830b271c058829a823f360c4e789c702ea05c44e581791a8633cc63681cb185627341d084ed014a2f7416b80b317b6231c5a58c1b01b22ae46e2863702fe30fc10983e10a26034c3a389c50c5612bc10580f309ae35640b18b01191602c455382dd02020a9c0d08503086a10b421e83051392342411c80570b3a02bc4718b3d0aaa047a0bfc175145505e60bc89cd10b205c45b089ca814b273c0e589c7016202920bccb6b02ea05ce0e58c2b02e505d64e7802513a2211a0b9c9c718da0a7444a829282e3273c0b8802513a2211a0b8c9cf0106271c03584af07420d041bf83430b69058e15589c682a730fc2ac815282b330ac3c083ce82a733cc6158b2b0eba157a08fcd8302a6047a0a8cc2b18d61e6c3534137871e284206cc0d9139900d60e78c2b0069044661583e303ca238c3cc817e817723443d28111017504d60c2861505a9047e55c80650301046661f89c517e22b3c5d886a3107503ee6158763079d03e61f789d081ef000c4e68d590c6e068a063cb4b018d039e2a1853d1315036e0bc86e1159a0aec4eb407194ce01c206cc6371409034e60d86a8808f27346ac8046819b31ac31440c791c62cec634819e815b0c9c0d640a18a8e282c354407398ee000a02ec95f18da0a3c4278290804b271c0018835004a2a442a18913184e273405681cb095e0aac10580b1104a17440cb805d09ca13a44c580030e7e244c41a8bd3153e22740d78a3b109201cc3f2809b0232111c40480be80bb000c4e6802518da072c61588350162082c175817d09462dac54888250ba22d5c4af81f705b6017468486371ab233cc4638b4b151a06dc47182ab0a8602b42578d83073210140b980a1062e375a05fc90504490286001873f1226273431b8d5906b6350c0e3887f03be00b459d82b300fa2a4c593405d80060094636883500ba128c5b5405d839601745ab80a104160aac001873f0396231451d889d17a502864af829080bb000c1704025800620d405681cb095e009423180a1017e01744e38c6d0556082c05884a316c22dac1c7895f0b22014c29f829116ae155c063809b07b502fe0018835039630ac4e38c6d0556082c0588b4b05d6231c2518b6b0b22) (q (ReplayFast.packedGroup 6 0x33cc6a280b1000e30ac61f8bdd05ae02cc01d89cb05e62734011801f138e020c00182ab138a13bc0988855030a210422b821f176a278401e8379015900ee684803b10fe2ddc45e8b4b1762046412b8526807735646a2801f139a21844e38007185633cc0118bdd18da30fc16b821307c202945d18d83157210ac4e582f3138e02c401d82cb0396025400f80030b66008c21486ee812b06c44e8403b803e273443089c70032016411482f70006191c1d180231396110c26181c91ab2020c05882ab0076006402c82290002007c4e68005138e001c4e5808301620aac4e2819906ee05d40e5892313ee18fc03c813f106e1b840a385af02ce274201dc09108ae16dc01d809502520de4218875704aa13ba04ac9c713960bcc00184431b0631c46798d4513c20c64420833704ae13bc684816f0a122d5a036c9c909de21544208255043e19f44f08109020e01b42e7811306f20b0c4e8851d07b20e5c2268095007a02b2071c9cf06ee05d40e5829700f2034407081db0bb503864e489c70006139c1bb89cb0556001c4e2819913a20bec22b843b086e01cc218847902560ccc19a828b07f103464e689c5033205d403c814901c503264e380071856191416b883b18da2ddc60d88bd0f0205a468440b58006272c4e38007024e1712056c4dd0245029616b80b318da144c5888b4b0642231a048c1b113a101664e582f3138e001c2618019139a000c058801504122c7c03784ab0312009c02c8651028d0166011801f08521bba013c1b113a100664e689cb0106000c02c8011049e00344e689c71396020c00182ab138a0664097834b028a02940068011003e2734430812f069607f44e38003039231b46c18d5918e2008c6798d45139602c40038c2b187e110c17980ad13960bcc00189c70886008c0068011003e04bc1a4801901220d2c0fe81c9000e020c05889c502520d341bd837506f204f40af802702ca11040ad82cb01fe21d40fd851d038e0a0a056c9e110820e1427789c91a12061c18e804f17ba00cc16b80d10192084c0598b5707c20e4c5888acf17462d2c45e8b7710fe2ae4215815d162e05bc544854e814b273c1bb817500f2024c0d480a501c21ddc0c3814080b3074c12789cb0106000c4e2819902ea01e404981a9014a02d426381250eee02b442f804f00b1074e4e784c305e628fc51a836b0252044c27789c9063a013c42f832e82df31b44e38bdd187e085c57888e31676358c501800718560b5c0598393159e2d2c45e8b7710fe2ae424886f916561c9c20f81b102dd057600f89c7016205942208335082e113c0ad8283059607ea07fc9c7138a06641bb80fe82b7271c15589c5033231640e580ff82860f4a013c0b1055627743ab82c101be009c07f41478006115c17d8923138e0b040028023003e001c4e58083055627144fb863f077a16dc09f86e10b5e059c1fa8bb502b6051c140815c82cf271c4e2819902ce0b520e7c023003e272c4e28199139e371421082f3055a1e8c63387550012098a0e3c44f038d072e4e382ab06ee137a0e4c0b109d60b3c14c400b98da271c0038c2b138a0a4c578803507aa2dac59c800b16ad071e09889c881c701cc071893910ed07164e3800718560b5c0598c3f1762315411081888383011c0d3416f87d205ba022c045029506fe50185411ade316c6b841bd82a61a720ddcc6b003503de00480f680eb002403a40bd801202f204cc009013106d60048aa881cb002407241b1801206d2093c009024d06be00482e2835b002414241ab80120e92092c009024906a60048386834f00241c541a58012099a0d1c0090701068600483c6833f002413b419d80120e420ccc00904d1062e00483ae823b002408e89d2824300240904131801204c44e84185801210644e64181801207a20bfc0090d2505e600481f282eb002411b4173801217d20b7c00908a505ae004864c82c300242ff415f801207c20a6c00906f9052e0048322829300240dd4143801205ba09ac009033104be00483468247002426d411b8012058208ac00902bd043600484108203002443640f380121f1a070c009135e274a06dc0090295031e0048ae0818b00240a140bf80121e7a05dc009025d02d60048122815b00240ee89d2815700244de40a980121a1a053c0090cbd02960048bd68147002427889d281270024049409f801202aa043c009014d01e600480a280e7002404f406780122aea02ec0090ced0156004865e8097238c45e8d5900960092023cb2b00cd01062898a8d008d00fe4e58d4318360362012cd5902e9006e314804080270e7c55c400b8bd605aa004c01318da33cc0e58c2b015a2f7416b80b30ebe0f84004800b00060b845ab8b85118e2d2c289884713a200946e189230d6a150c4e689c7106a02c46eb82ab0416360c27484e509c6128c02e8d0903de2dc43d688bd11c6356407381070cae0414209801a802715ac61f89c5002631b467981cb185602b45ee82d701661d7c1f080090016000c1708b57170a231c5a5851312461ad42a189cd138e20d405888471bae27443fc86370556082c32289d917e2179401a803f138e002c00180b10202082c4ec80130ca200241508072807f342402a803f1a8501560128dc30012072c6c180d318361d1c07d8055073e379c6f488db08162ae420a876f16562c042a080ba807f) (ReplayFast.packedGroup 6 0x5c4e7841d003203ec27d8d4302a62cac17980eb0df2056c13e88f4804b0a6414b80e901d608345d2855902a6115c34e89d1015200666c18dc50e8e0e7c55c802d00d9002e00589cc802f019c4e2810d02da0692005c9c7000e30ac00b8bf100320c744c98bdd05ae2f6c61f881b032a013c019854301622ecc127800f138a002c012803b01762d5c24880f3063a271c4c98bdd16ae0f74679800718560c445678c6d16962a343bc87670a26360c31b895f0c8a37140138d0911c6012c6ac86ad15720f7c0368489005a2dac28d81bc8077271c0078195063a013c0198543049e271401289c503320682013c83509dd009641a80930e66246c3c14019801e05f44e44017938e003c0588a8916c100464e2819917c6046a007c9c701620aac4e58083001e111c12a89cd09de34244e48d8318da3564007844719e635144e380b1000e30ac3228c3f104a20b4251838f16d614fc5ec8c1f17e202cc129881b05b62d2c45e816300222f7406883d516f2238c0ac804b1ac62ae4215801918da273427789c9001e111c4e380b1105a0e3c251853f17e2001c6158c3f16d62f641298b4b183e33cc00880d1104a0f54684864517ba2de402580b305b6356440d8d45117a058c6c18ab908560aac4e58017138a06640ba892300f207d40648353033608045998b57119e1dbc0b7401980da01945018c57150a1be40df4011939a13bc4e4800f088e271c058882d071e128c29f8d0919e6000c0c3803b139e004400c88e28023273461f89c7000e30ac00884ef1392003c22380b1105a0e3c251853f16d6307c40d8d451a1231b46798bf117b2094c5a588bd094e009405982db1ab2058c6c18ab90856000c0c382ab1396209400b84e7145213ac4e28199085206c411d802702ea2f1443080870c6a2bca013c9c701620aac00389c50332375c11d8377024e02ac52e82a50102370c4518b3b160237a4013403b938e272c04182ab098602d41b68258804f358c577814a802300ec6ac89cd001e33cc0018d45138e02c415585b3015a009c0068011032a010c14b88df10c2083401e833909de272201ecc6d138e001c6158bf1062230fc5d88b4b0b2a206c5788c1b10fe1de41f085131746360c55c842b138a0664068891b0df2126c6b18a0302c201aa013cc6d138e001c61580030b662fc4188800f088e272c05882ab187e034c4e389cd001e111c4e580b105562714000808d007a009c05180a4804f271c058803b04b6000c00789cd045a005422389cb0556295402d809509de009c42f84570a9500f64e680e118da33cc4e380071856000c2d98bf10ef20f8461f800f016200ec0228bdd05ae094c5a58513002a360c6ac84471a8a272c328803d0006272c0f18001002a27142e985bb16d220dc06d89cf0b8a130c1d182f108fa1d24477403d96ae295401a84911836151c01e89c7016201144918058807b273c6e283a30e8e00f424d8d63073e2ae403682f11b06280c6b7834d12520242070c4ef1391034e457814f0552194c046811f10362b3c5a580e1138e000c15580b11396003c329803b139a096c11680e317ba33cc61f8c6d138e001c6158d4504b603043a087a71ab227340bd88cf10fe000c2d98bf10ef20f842898af101a6360c55c842b10562dac04b86f90c2e0254032891b018a12a40358135105a1a3c0bf846881c7016c04a84ef086a04dc41640e181c2248c02c40e1938e001c00182a9055602c44e5800f088e02344e789f7123604fc0fa84c481a3271c0038c2b187e025c1f584908193036c49184f7045502b6155820703260a5a052c9c50402053204ac9cd09de2722036c91b00d500f663689c7000e19144e281990df200f428d406b9b8a319c0d1816a80b327140cc878303ea23bc33488a50155011600189cb138e27140cc81830b8a19640ba403b800610ec4e389cd09de2724001831b063a272c01d89cf0556020c099843d029d00f625c83528077000c4e380b1055627140cc843b087a0a5c106816080332fc44e2819902ea021c63689c7000e30ac322859509461d8c63d85110c69005e2a185d10f59003e638801f19e6271c00389cb0106000c6a280b118560aac4e28199187e27346ac88611b0631b400c800f002e081c0c9806b09560bac14b8189139e370c6428bf102ea0f8403c859510362b3c5a5851302e21d1c06889c91a1222f45bb887f157203840cf81db02e6002c29a8837124600ec4718b3300c9006600f89cd10c231b46c18d5918e200140118cf3138e001c4e58083000635140588c2b055630fc4e28019031e060c5f88bdd0ef20c4416b83e102322f6c0528b4b10362e8c064800b10fe2ae4215803d09de2154185884104aa042c10e86f90936358c50181cf031500f60d8801f139a218400189c70032060c0c78d831ab235146798c7117ba2fc46368005000e30ac18882d702322d2c064887f1572008c3bc83e1014a2e8c2158c3f17b6206c0058d0911c62cec6b18a03004e00ec2db89cb05e6272432980b10556375c5ae842d02d603fc0a38c588077008c00f89cf1b86104c63381b1008900664e689c701620aac4e2819901c600644e38003003e27340e480231396020c05882ab138a0664261844305e601b400c8059045202d400c805904520bdc00080030c8e0e8c4e389cb0886007c4e68861039231b46ac8c71000a))) (q (q (ReplayFast.packedGroup 6 0x3408089cf138e001c09d8c2b17e20c444238dc5001634244e480b10556066461f8d8318da005400c8b5703c2206c56782db1696006c4e3800718562fc41888c6d0016003c002801500322d5c0f082db138a04044e7813b108e2744684895f0332008c0098d4310ea050c0474013840a31c463689c7000e30ac5f8831116ae07845678b4b1b06271408089cf108e27442028dd71b8a30fc6798027091222f43a38b6b18f62ddc0c081110025006e11688df00fa0844578819d02aa09ac6798a6711c609c40318b6b004a06e422389d1080a375c0038a9502ae0a3432b8b2b10ea01ea00cc9c50202273c4e3813b108e27441558199107204740d780bf093a16dc26383cd05ea2ac200ac005001e00e400a80831a86006408e85dd12350066082878918da360c00289c5001e04044e7884713a210146eb89c7000e30ac5f883111b8a002c68480b112be30fc5ab8cf301ae18440f0826b04a60b6c5b58c7b16960a3c08888bd11c6306c1cf80cd07be2ae40c04015938a003c08089cf138e02c41558199035604744ff400d801a246a008c38f16c1003600888ad001a020c03e8d43002900364e380b10022002c4e48053001a001400782ab138a066400c800b1392004402989c70596003c05882ab138a040c073829b05a627343c18bdf0f9a057c01980608033005414d88c31a8608340c889f3014e240c42388350fae11944e887c30f060bf4482842f10be0ca200acbdd0022271c05882ab18da0a6c461800f138a0664002820d014e019c6e28011138e064400689f30002002c61f82d7042633cc1f08b11002a257c0038c2b0c8a2404061809913a2375c2028d83091218d45b58b8d16ae03bc0f2874f189e0ec460d80f68023271c0038c2b17e20c44002884719e6002c684800f12be27146368d830912031c5b585dd0022047456782db16ae31ec5a5828f117a238c6e2801519e6001400789c7000e30fc0a8801b0e8e048406c8ab8802f33cc4e38007051e238c4238bf1187e15640a981510d3a006c00b4015801e271406389ce801b271c0038077041200540068cf3001634244e48005001e02c461589c51b0612245b080c7108e2dac1c78c6d138201bc56582eb139e371460f865d159e0b6c5a588bd0032238c01a8c7101821dbc22380890c3e03f434881d0803312245b58c1f138a031c4e78c6d138e001c615864500321d8a01acc6b00361d1c09080d9157100ce1c78b60802f0e7c3a38ab90241002e007817d139900160d88017138e2734002800f01620aac4e281e7115e000400580bb0149002e01989c70016271405882ab03ce1c5c5b5820d0e2631b4679800718562fc43bc83e1062227342ca8acf1696144c6c1800f12be30fc5ab8ac7051e00d46e289cd0c6e35646368cf30106088c6a1803f18aa2e8c55c83df0df20b340364035923600d44e689c5033214ec40e87bf00aa002418789d2806b31b44e380071856002c5f88311139a16545678b4b19e6271438b8b6b12be2d5c1478a8d187e2b1c63d80331b8a001405882ab03ce22bc10682d10ef20f84289800f0c6e356441a8d830c8a066401a89d1139e271c0588103088e041417786ef085a10a414c403581ba150c3c181f5056e1be430b86a70d5a03643a38ab900da13bc01680751a12350c07d40178ca2002c0078005002e271c45789c70412081c10689d1139a20d44e2819909de20b41438055017a27241c7884d10ae027c28f86471796015c47c8688802f31b467989c7000e30ac0058bf10ef20f8418889cd0b2a2b3c5a58513187e206c00786371ab220d46c18645138a00d427784a31a1222f400b89cf1b8a21d46a18ba3094e1d1c06c8ab900da246c01680fb18f614f405d84c1014900d600789c5018e271c00589cd0b2a034405882ab18b20b3c160800f1b8a273c63689c7000e30ac5f88311159e2d2c6798c3f103626745468bdd0ef20f8428989cd0c6e35646c182ab0c8a27140cc848913720a9c48d85e51a12012c47181b715720f7c036802d01f6350c041844313ee18fc32b813f008e017c28d4033938a031c0074017926a005a013c83519e602845d18b771ab622f42778d0880332fc463689c7000e30ac4e28199091226e463d801907a900964e3800700fa27946368c2b138a066461f810f0df22d5c04b8019818a06aa008cc1f17522daa005c00f001605f44e6400b938e272422e80b1031e0b2c00284ab0636003c029800b000a271c0c780b1059612ac2d981cb139e139c0e48447083a0bbc214815a801700440578b60800b003c4e380b112be001c6158645138a066461f8195001604240818447020e03046798005059601346c18c6d03920a640c481cb050e050c273820d139e37145de841d098e0f045ee82d704260f8400c817d139900664e48d09063a11740288ba5172e032c076815b07a22d5c5c689cd1ab22dac47a81c5074e085c0f68605076209f402088e300961be43a38ab903810016005844719e6003c00281030182271c0ca824f000e30ac3228c3f17e21de41888019001e20d427789cc80332724684831d009e264c0198bdd01960b5c5ab8bdb0232085c1ee84910ece0ec458888bd1a12272467989c70162257c00382ab138a0664636803511c606ec63580251a1233cc61f8c6d006a238c4e381c917ba0f7408381090162257c003864509ce) (ReplayFast.packedGroup 5 0x6c44e88dd7080a003448d8651139a21645728003001224bc4e9400d800a33cc4e380070ad230ac620875b18da0f840ff80b105d628545a5851316d628ac0778545006e3424038400b800a28ac08a400394560012000c0050002273c515800a800300144e38007010607fc155863f048609240068003000202dc38f80290056005413580d502ee2732000c005138e07fc0038083055618fc00680030492091c125836909860cc40cc800f0ca2273400b8005138e07fc0038083055618fc1218249001e27340068003000200440af88590fa61f2c0d285c3105d004600289c7000e020c0ff800d0ca20da40088005138e0aac003808303fe0034328884110be13bc018891b181e022c4e48b050f6a0be2008c01113a2004c20080f0802f09641ab811706aa005c001815f0f96128a00bc0130022007c4e885b7071211941fb80f9076e0b9c17d805d04da0ff200ac9c70556281c03f838f1059004e00281ff0556001c582855b088e00bc06f4011836a303a007c0b1138d00360028a2a8017031c0014005800a271c00382ab138a066400589cb0106003404d809d041a0ddc02e89cf02722e9c007830d1399003e004826e801b27140cc84c7098602ac4e7400b836227444e280c7139e002c1db839712361772005cc6d138e001c0028ab3187e02c4005820d05d62ec45a58c2b0eb60f9c67985130912271406389cf02720aac4fb8d431bae007401084211b8a360c00684c7017e04745ab83a710362bc460d800f0596316407b400f9b0627140638dc518da271c0038005156630fc058800b041a0bac5d88b4b18561d6c1f38cf30a26273c09c82ab13ee350c24480bf023a2d5c1d3881b15e2306c050874716d6257c56386f909360e7c55c802d034d00364e38007000a002c1068835138a031c4e78139055627dc4e8825d01362c3c48d808505ea22c436f84671399002e00289c5018e273c4e8840302720664053805d098e0edc072809914460fc448e89b9106a1e0c0cb895b034206cc538825d138e001c1558ba70106070c36f4005938e02c40078005001627240068053002200540098447091214fa00ac00d000a003c4e380b88027271408089cf0046007c2108c7119e6371468489c9138e001c61582ab187e274423182fb12360ca419b8557103a20c45ab8535167218443ad80b317621d9c3b68d8309121f0c1d38c6d0e66206c5a581a515e222f43eb88e318d6350c59d8068801b00144e38007138a0034122800b1a1233cc45e8c6d18562fc43bc83110c8a2f7416b883b159e0f9c5f48651001e04044e78dc512be360c2448c0f16d604745bc8b57002d003600289c5001e)) (q (ReplayFast.packedGroup 3 0x211c4e88405000a2d5c0628c10800b00044e580030912257c5b5800502f237144e3800718562fc41888c6d00120b6c4638b4b108e375c6848d831a860a3c63480f68017273c03380730091002600089cb025a1c0c5ab8b6b0b722912002c005138e0b14004800b0e3e030c48d400b8162271a004c00113962d8400289d11392271c1c78009139a216405889fb01ea27cc06781cc80130e3c00488591399002600289d108c6271c60280b113f6080c004818d13e6273c1ce82fd058d002600289c7058a06b438f400394560012000c0051ab2273400089c7000e020c0ff82ab1b06002c4e78dc506622c341b480c117ba) (ReplayFast.packedGroup 0 0x11396000c0be89cc800700044e5800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000400a00000000000000000000440100000200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000400a00000000000000000000440100000200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000400a00000000000000000000440100000200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 76, 86, 90, 173, 175, 186, 202, 205, 210, 219, 235, 250] 0x4000800080424000400a00000000000000000000440100000200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
