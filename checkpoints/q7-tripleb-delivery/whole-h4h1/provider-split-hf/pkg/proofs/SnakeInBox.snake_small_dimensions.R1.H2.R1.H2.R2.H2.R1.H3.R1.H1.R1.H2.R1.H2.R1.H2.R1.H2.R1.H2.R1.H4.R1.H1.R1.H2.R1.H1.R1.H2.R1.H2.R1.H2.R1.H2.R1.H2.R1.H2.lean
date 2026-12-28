import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4b88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c436869) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1161a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2644a893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb355f2bc)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x103175) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x72064)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc3d802fe)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da374688cd)) (.fork (leaf 0xde1b43584b) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2d452825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239471865)) (.fork (leaf 0x14224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xcb58f240)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11b806)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822e45a839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c69857)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc758730c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3346284d)) (.fork (leaf 0xde1ac2582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2444688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1d239c64869)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc05792f0)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239452865)) (.fork (leaf 0x1a22c448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ea3cc728e3)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xcf597242)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 4 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c668cb)) (.fork (leaf 0xd219c32829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xba15426845)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e234467851)) (.fork (leaf 0xf61d439863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22a453889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb5563234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc54839) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc33857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45682d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11f88e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x11d80a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434839) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2544681d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xcd593242)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762bc568ab) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de37c678c7)) (.fork (leaf 0x10616d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x19e27c4780f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1da394668c5)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee35c69857)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xea15422815) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x120890)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12689c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x110619268))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11e88c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2bc53827) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x104a07) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x140850))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd159b244)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a433865) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234467851)) (.fork (leaf 0xf61dc3a873) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1101f7)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb4561234)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6394718c3)) (.fork (leaf 0x11218d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61b435863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b45588b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xbd5732e4)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10f1a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744681d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x121812)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c63867)) (.fork (leaf 0x16a2744a815) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb8569236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x14620c11803)) (.fork (leaf 0x15e29c4782f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc8589310)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc157b2f4)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344678cd)) (.fork (leaf 0xde19c2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12e25449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3585b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x15a29416825)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x122894)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e3346584b)) (.fork (leaf 0xe21a433849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2744c895) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb6565234)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43282d) (leaf 0x12781e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc4782f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61bc35863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846e8a1)) (.fork (leaf 0x15623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e29c4b837) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea35462855)) (.fork (leaf 0xf21d439855) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xbf57723a)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ca38c52865)) (.fork (leaf 0x16228448889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1d239c728e3)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xce595242)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x125643274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1161e3)) (.fork (leaf 0x11318f) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17626c4581b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xca58d240)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 48 1 4 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6a054)) (.fork (leaf 0x1622b45282d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239464869)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc357f23c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c437869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a626c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43d86d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c457831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4d88f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd1d9c336)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433865) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646a859)) (.fork (leaf 0x1021f43683d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2e45a895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234467891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a804)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14e29451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d639471863)) (.fork (leaf 0x10f18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235c63857)) (.fork (leaf 0xf21dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x79072)) (.fork (leaf 0x17a2b45282d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc4581300)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4e899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126645274))) (.fork (.fork (leaf 0xda19431845) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da39471865)) (.fork (leaf 0x16224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2844e895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xcbd9031e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb7d68236)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c6584f)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x10c145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744688b) (leaf 0x134838))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc32855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d239c54869)) (.fork (leaf 0x114197) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc0d7a2f2)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da39452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1de3ac738e3)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xda19416825)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x122814)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be27c4d897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845)) (.fork (leaf 0x17a2d452895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c48851)) (.fork (leaf 0xf61d439833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622a452889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c63867)) (.fork (leaf 0x16a25449815) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb5d64234)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e2744d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc658523e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8d9)) (.fork (leaf 0x13623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc53897) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11d88a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc568a9) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xcdd94242)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1d62bc568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x111195) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f22e45a839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc9d8c240)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744c821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45582d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22644b889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc2d7e23c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c43786d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a625c49883) (leaf 0x138840))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f43d875) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x1408d0))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd1d9c244)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c32849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132834))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1722d452895) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x112a23)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb4d62234)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac3282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e6394718a3)) (.fork (leaf 0x11318d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b44682d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11f80e)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4b837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023f460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xea19431825) (leaf 0xbdd742e6)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea39471865)) (.fork (leaf 0x14224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e434859) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x121892)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1141dd)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc31833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x110a1f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb8d6a236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e32c4784f)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1dc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120810)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec35863) (leaf 0x12681c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c48821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11e80c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13625449883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x102a03) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd0d9a244)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xde19c27847)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2744c895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b42682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c71863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xee1cc33857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d638c658ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758723e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846c8d1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x87)) (.fork (leaf 0x1762bc5582b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4b817) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xbfd782ee)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1da3ac728e3)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xced96242)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21e434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd219c32863)) (.fork (leaf 0x17e2e45b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235469895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d2394718a5)) (.fork (leaf 0x12223c46889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c63857)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744d895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x6d05a)) (.fork (leaf 0x17a2b45288d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239454869)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc357f2fc)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43a86d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b448831) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2844f89b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd259d338)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f8443644cd80fa165c55e44cb956a044c234817680f301dc03c8a4b1579131e08983f4896f12dc3d844bd861e0c2c14f417b82f62ad225bc74f096b1d34242449590d22d7c436448b92a2254c14d448590f221cc15144818a7621e4420447f86fe12a223ec38f08f7134424f447191ca11c223ccabf06a20cf2238c8e9054501e603c871088d71344269873688cb2ae426a808503a1117e26a849e88b7223c449829a88830d7421ec07701910ad61ae807d01910ace15982b5053d10ee7ac8f6886530ca46ca44318652364a215c3291b2110961948d8e88430ca46c642c7858e32aa20fc2c719510fce1638ca687e30b1c65243ef858e328a08bc11719390fb608b8c9a87d3045c64c43e7822e325a1f2c11719290b361668c7e87c70b3463e43df859a31ea1eac2cd18f10f4e1668c7687a3002c63743cf86d630721e6c36b18350f2e1b58c1887930dac60b43c585f22fea197c32f17d50efe1978be886630cc45ee437386622f6a16ccbcd06e60b645df43b386e62eea1d1caaf0cf90e2e555859886f32aac2a04089955a02221bbc34b06790dbe3198635159d0d4e3e889ab12f5023e0478298865336240008d8a82ef05dc55a42fb80ee01ca16ec95512ae0a6a169c595156d021e2d7808715710b3663982b718e9045e6488c93022b045433c81171571045608a8ab48593320457a8c82858f327c15d8ca0832f318462f8af11871002e0058c4d18b9002e1bb819706d6307c1ad8c1106a630041978bf1059a0b2416982dd05f60b1c0058f671eca2e02005c00b171d0b1e1638b9c85f70bec5d342dd85ba2ed2169c2d317890b261648bd4859b0ca45f1419786d60d6c17c832f066230cc61a8c23183a30346078c0517fa2fac5ee836f05b20b345de8bbf17722eb40cb8baa86df2f341b78bc886ef0dac1ad82f91892312c61c8375185e30746078bfb17e62ba45fa4375987230845778c2286e70dcc5d482a717550dce1668bac86df1824559436b98260ae460a435b85f20d4c5ff42f986b60dac17c82d9059a2f3c5e88bc9177a2efc5dc8bad03062eaa1b5c33117bd0d6e1978bec86a70d4c198832917c10d4e1978bee86632f5c0018bd8865f2f941578be686530b2417c8bd285930b4c1648bc285a70b741698bb285bb0bec16e8ba485f70bec1948f651ec62dfa194c00b17190bee1638b9a85f30b2416c8bc085930b4c1648bb085a70b741698ba285bb0b7417c8f631ec22df217cc00b17150b761638b9885b30b241668bae85930b4c1648ba085a70b4c16c8f611ebe2dea16cc00b17110b4e1638b96859b0b245cf82cd05a63d747ad8b7685a7002c5c242cd858e2e4a164c2c9059a3d7c7ae8b78859b002c5c342c9972a0b1e5568b9080172aa45c1400980122cb400542c380122cac00542c180122ca400542bf80122c9c00542bd80122c74005400780122c1c0054005800a2b7c00342bb800a2b7400342b9800a2b6c0034003800a2b64003400180022b5c00142b780022b5400142af80022b4c00142a780022b4400142a3955e2aac565429f955a2aa4564429b95562abc563429995522ab4562429780162a9c00442959542002a149ca9f00150a3e548800a851b2a2c00542859512002a133ca1f0015097e50e800a84bb24b4005425b9006001a12cc801000d095e3ff800684ab1ff400342538fee001a128c7f5000d093e3df8002849b1ef400142478f72000a11ac7b5000508ce34a800684631a3c003422f8d1a001a116c689000d089e343800684271a0c00342118c9a000a107c649000508362e280068413170c00342078b82001a102c5bf000d080e2de8006840316ec00341ff8b72001a0fec5b7000d07ee2da800683bf15f400141db8af6000a0e7c579000507162ba8002838315bc00341b78ad6001a0d8c569000d06a62b380068347159400341a18ac2001a0cec55f000d06662968002832f14a400141838a4e000a0bac0070a4a00120b8c0070a4600120b5c0070a4200120b4c0070a3e00120b1c0070a3a00120adc0070a3600120a1c0030a32000209fc0030a2e000209ec0030a260002093c50900110496283800882471404004412189fe002208fc4fd0011047627d80088237139c004411989c60022080c4e1001103fe240800881fb11fc00440f188f60022077c377001103b612e800481d7096c00240e984b20012073c2570009039612a800481a7094c00240c384a20012060c24f000902fe1268004817b084c00040bb8422000205cc209001102d6102800881570804004409f83fe002204ec1fd0011026e09380048133049400240978246001204ac1210009024e08f800481230474002408f81de0002046c0e9000101c6073800080df0394000406d813e0012035c09d000901a604d800480cb02640024063812e0012030c0950009017e049800480bb0244002405b811e001202cc08d0009015e038800080ab01bc000405380da0002028c06b0001013e0348000808f018c002403980c20012018c05d000900be02d8004805b0164002402b80ae0012014c0550009009e0298004804b00c40004023805a0002010c02b0001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801300050036000800f0005) (q (ReplayFast.packedGroup 6 0x1c3b884b6893f2b0c267849e81e70adc09b810d01e5160e1a786208aff0abc2c1857e8be7133c2f945638ac60d0234bc2b7070603dc0794587855e161a289c513158501ce157808500e5145e157807700e50026004851688fb11f4561469586022c44181469380ca016417f469180b601ac17f468f956e1c6459d871682530aec2048109030a03ec09444a389462b0a298c5311565028615c80a08d1b127c56144a7894e2b0a345c73915711a2638a8ab68d0f1c4c55b46858e6e2ae2341c0070f610b861708abc8d0300043e0467d85822a5233dc005100914161618504868b0d1455f467986862afa33bc341157d19ce3b48aba8b930ae42e4467191662af21d1c115074502260438088842b000410a466d916a2af2335c2b701e50b8e1718abc85cb0b9455e42e985d22af21bdc2bd06f50b9e1738abc8cd30aec34b4667855e01ca019c2a7006505f60be8ab489070aec09442bf857e120a0bcc1791569019e001806683ab075455c41d783ae2ae20e9c1d31571082e003820a83b3076455c466585862a72331ca391585195e0048aa48cab28cc56146538e222ada328ca371585193e51a8ac289431284561461b8c362aca326c2af0afd187e30f8ab28c2b1854559461d8c3a2aca30bc6171565186630c8ab28a1b0024286464b881a104c56643df95721d0427e43cb93f215d44bb433187be0f2c6348c6b032e31346298c3d066219266108c23014f029c55f43cb989a0f2a323cabb16a61da2322c4d902260d6a083cab5020e06140c04643897a0baa320c389053118fe47c8901159d179e2f38bca87970f2c62b45d78bae3cb231ec5d71e5517362e68bf68b87170c603463b957a1f5448788b08c6b2adc2c8862b956e1d0c38a4621957a0d5c3ea88b88c2334cc3a38d348c1b39244758e4a8c17001414f46079ade0f346b646039a82350c6998d351a4e2c1468f45fb9bf221ec6fd45f7810e02142fac73315710cee55f833b15da0d122f9c24907fd17c608983fc8ab3156455945ef890a16ec151417f82fe2ad22f6ca45147e2b3a2c5c5890b16161455e834f019117a61a08b13067515e6448847b88f62b0a237c4d903a10f46237812f087d0f3655d87a515650db61b68ab3078b16b430a4375806e053a1b5c6b50d6e0a6a1adc4750af10be635886a905350b3640489eb10890b2655b871916961c52163c9eb128615f208bc30d06122b32005c2c90bd20b1c08b832f191e0b341e683c500160be41ad836b18de31c41ba83d11842317c5f980a887a32fec60783d11846318460285fb15650f4660e8c0b183630c46228c4d18b10f161e28c2b07a2065c62043cd87a2065c1e68c4518b6002c63845e98b9632e2164cccb199217a41648cba8bd30cbc64583ed083e0f8e2e58cb6865f0f8c2f483cb18b60cbc1e68c468bd331b41e58c4d18ad0f2e1978c4318820dd4198c2d9184d0cbe16c83c518590b661e585e90bda0cbc19885e705b117b62e68bf88bd3170c60445e795662f1c2ac8bc88bcb35ec0038d7c8bc736d40028db68bc3370c4068dc48bbf2acc74289271d0d177677e89f31dfd175e79485751e4d17467a482c31e950f3e7a880091ea50f361e28c31079e170c1ad8c0c878b0f342e885cd078917462e18c0a8b9b2fcc55b8bf50999172e6568abb0d71171e6d4824b1b4d07460e88ab88b8b04240c2817e8b87300c0438c048b8337cc7038e091bf237ec6f68b191bc916fe55e821d05d116f65618a49147116ee3e788448b73242c4838ace8b6f15d451384a68b6b1d0c3a08484843f0004134821e8b6716242c58abd09660d3c11082e08b6321bc43482530b5f1534151421f843e08522d5c717156d161e44b85870afd167e76d84111db908065598201041a185a2ccc2cb0e9e13aa2cbc8af15790b2e3a9875709090b1616582c5053d1656041829e8b1f34cc69a875b156d15f65aa89e0894b1294561457b85fa030c180457984920fd22bbc93f12820a6a2baca5d156d15ce559861903fa15c631282a28adf1de43be8043019515b608881d08ad7204c40a829a8ad3101c204829e8acf0e7c1ce82988acb110c2248acc8ac7249c55941fd956618640fe86148ac322c455e455f89660e14254455d9db626bc76e455b91fe24141514555847e101c2a8c3ff15f20fe2085cab9021607940e941eb9a6607ac69a454f95761e6c3b4454b95ee05f22a4cce719f515062d087368a772ccc30f453791722af228dc37f0a3514d63f384e68a0729942814533956a060457c817a8a572234295453183f6080c30d452f9e220afc78944e9840213a2296ce490622392a295c629126514a63e788b8810f021c55945279c3638c2292ce93057a3a5228fcf330a3d148e1c7849e8a431cec55c45098a123cf228fc5091e75143e2878abc8a3b26a44d38ace8a3712cc25345198e821cea28bca6d0f462a9228ac5cb0afd144e25984a28a230cf455f450f85ca2c2c173450b9db6102c76e45099e6e0b0479c45078a0e2aca27fc89b09fd141e30a8b410c2d140e5388ace8a031a8c55d44ff91320a6a0c0c181156913f639d8ab889f7082411782a289ef0cec55f44eb90ea21dc567433f867e2afa274c25b0545078669981e11a69139e4338b6110c913963ea8a4712ed138e55d86a289c30fec58883fc89bb0b0427544d789462b0a269c2a3090a) (ReplayFast.packedGroup 6 0x1ede2d4864c8f6b162434343cb8faa197c1e547b3903e20a44bf42058ca608142d547b18e9e1d823b4c4950ed1064e0c98ab88f5f070c0e381768c772af452d863a8f5b135455c47ab904220644bf47a58146029414c47a180d2018c06741d793fe27944f041d583aa2bdc0eb479f8146029438b479d834e069438547998e6e05fa3cac65d137e25d23c8c66f0d1513f61fa82fd022a021c27e478d8496237c17e478b93fe279c4f04789807a037c0654787850a2b3a39cc4b30e711e160a88af302ad1e0655e822906160ba23bac0e301c22b32099c13305311dce04386148edf1f1c3ee86808edb0e0c1c08298873725641cd8ac28ed7043c335476982261364322886d10d2092c23b83f48ecf020c0ea4765857612f20ffc1ff0412186a28ccab90cde14623b1c2a3090a1f8c437476192fe25f43e8865d054509564be825512ed0e2e32e868680fb2af403e838a8eb724e449d829a8eaf1f2c34041938b421d0c2908b4f0d09063e0c7819309791d3e4d589ad054515fe2ce857e872b0e541c78a490c9d1cf655a873709951cee1e686728a972ad42a5817a8e7315d43274641870e190239bc1f703f22b3239ac21d04291cce01b80a5025a00ca397c2450429146e28d8ac28e5b03ec0aa472b811a01c43464727958613543468725834e069414c472384420852390c7970ee219ca38fc185031212f238ec1f50ce51c66086866a8e2f0e641cb8298829b053457e814e8e2b06140c4829e8e2712cc2544711808206240a9470f9586291c49e864e8e1b1764326436186c2243c55e470b84ee09e414c46d7928a251c14d46c3928a1b063f286808d7b395c72c852d1c7a387c714469995761a62264c40509920ffa068c0d115ce032a35dc0d900f6033235ccedf0b991ac675b8ed08d573adc765442b9d4e39ec21546a99c9e3992353ce251c7d1a967128e388d4337fc709469f879237a234ecdd51bd117966ea8dee8bc317942f0469b9a72353233fcd391aa5181e2a38d228bc7343469145df9a1a34a21f7c3ef19f5177665f8cd887a70f4c66945d7997e334a2e3c5c71dc21b0c76445c78b8e1b0c76645c78bae171c3608ea88baf177c75c45c78b8e10ac35e8e7c8b8f171c35d8e668b8f171c35c8e508b8f171c3588e3a8b8f171c3558e268b8f10843548e1488430fa43038e0087d30f242f18dea8793171c1e483e90842367a2e3c5c71bad0f262e883c90d4e35922e8c5cb0d4a353a2e5c59b0d4234ea2cdc5470d3e34922a3c5470d3a343a2a3c3ef0d3633f21f7c3e50b9633a21f2c3d307de335217dc2af05f50f4e1f283d3198114ae48482bd0a55145644d8585055e16a428a44f99436151a26fca870b350dc654b867e81170dc404541ad89be06b20f7c4f903dd0b6616c86d687670b6462983b30bba319a1f2c2d907ca174462a452f8a5e175a368c52f0da11b2636486d08e133b6477647079db23baa382ced71dd51c0e7578ec48dff3abc76146fd9ce2170a37dce471cb91be67228e5c8def391c72d46f59c8a396a379ce1b1c651bc66fa8e0a8ddf37dc70546ed9bea3832375cdf71c191ba62128de08653356419446e79ab60ca2372cd311a891b8e6978d448dc334c46a346df9a063462005c00b19e91b660058cf28daf314c1f242d98dae0b6461446d7984a30fa1e7cf41079d107e79f83ce87db3d047a243e39e7e3d12197c32f19b90efe1978cda80170cbc0058cde86630efc661432f8dae0f8c20f83ed06620cbc64646d7877e331a369c3bf19890f3e7a183ce8a133cd428445d79e4a175a368cf230bad18f6790863c8d973c7c31e452f9df614ba364cef90a5d179e77b85e68d8f3bd42f345cd9de61732362cef10b991b0e75a85df8d823a922e1ce830b8510c674084308a4b39fc29285df1d1914962928e9a8d831af43608e790bbe3a22360c5251d2d1af673186bb9c9a1ae671b86b19c461aae70886a99bfa181e6f385e38b8e374a212cda508490fce6d183f287e336841f845e19b3a0fa22e3c4210bc2178c6cd85c71b55178e2f18db88bc317846e343299ad60ca21f3cd6907cd0f566b383d48bcb358c1e444218d4e10842f28d610c0e35c22f2c5e51afd1a9e6a586a59a6e1a86690869f9a161a7667c869b99ca172e66883ef87a632f21f2cc6507650f4e2ee85cb07de0f946428c6307a5172e2e58cb08bbb31442e8cc2518750dce5dc837288772edc1b943cf88760f3c2e88f4e879f0f3c7ab443b887617742e88f4c8bbb0f3c7aa452f8a5e3c3c2ee8f048a5f14bc78c45e78bce3c342ee8f028bcf14bc78b45cd8b9a3c2c2ee8f008b9b14bc78a45c38b86177c74845c38a4a3a7a218c4310bbe3a3a218c5251d3910ae21585df1d1510ae2928e98884b109421585c71b6510ae2f18dc0884b17846e743f387e610942e38db0884b178c6df43f38bc237321f8c3f107e6171c6d743f38bc636f21f8c5e11b950fa61f483f10b8e36b21f8c5e31b750fa62f08dc886530ca41f486071af10fa62f28d8687cf10c41f386071aed0f9e2f28d8487ab10ac1ea86071ae90f562f28d82879310941e486071ae50f262f28d80877f0efc1f9833119120fa21dfc5cb19690ece1d983f107ce0f5464343b38b9632ca1b9c3c90b8617341df83730766179a330c661156d18864938ab28b771cfc3a187450e820a8c2dc85ba896f))) (q (ReplayFast.packedGroup 6 0x282e001831b053d281e021814e940b043c1fa4a01949228ea067c9fb040900fe01f835d019d23ce4f588f2806300c4013817c91ef0a6c36b88f6813b027408b49e9926e27a2323c6470ce60f340c040f9956e03e4500477d8efa00f40654a018ca629224fec66102a527ee3bb877d02a127b607d840907ad27a653984ff147527962fd8e0284af21140db82570545278e0648061019515c631185708127053c049815093bf2acc30c8b3d0c391cd6122873493bb03b414f49db810a145a4eccc4d032d275e55a8109030a05f24e8c2bb0545272e55f8343162e0d024e2c6d70ead1fc63f98ed50e12252c3f847f78fe6208c4958e091c32380c3fb43319252333c55a8cbb113e0cc466b8cea90531fcc41449bf8fe61fc237ec8230df910ae495882308551ae63f986b88d8b1fcc362452590461492369c9290da5178641385e0879324a44138373079237ba1f8c82707e1172e49483730b96354a1f9c82707e51ba641386e8877f24a41df49b392520cc2197c929065d0fa6494882706e60fa234fc3731252209c34f460792520dcc303459b92520dcc2cd442186e624a441384211c250f4e1b9892907a5174649483730ba126c61b989290b9635321f7c92906e60fba1f2c92906e60f920cbc92906e6065a2a3c92906e6151c69446df80161b7a364c7f30d9114be3f9852e8da31fcc36845e78fe6179a363c7f30d8d1c0e49587028dff24ac37f4431904610c22e1c8231ce6170a4d0c92b1d5517564958eac8ba7174c2ea829a933b24443324999822219aa4cbc24505f9265655d86ac93272af4115834b05c1264608981d8931f2af414d895d0f9215824c6c6031a0e34424c1c9e513d22b3a4b9c7590eaa0a8a4b4cab70e860b22066c0cf15c203324b1c7e7107519b63388b570cd9257644a889705350396072829e863b2af425e850e862b0c5418e8acc92b7133455b495984d209bc14c4957958629dc32a4341957e0d3c1a04953957a0d3c28745e98bd22afa2a0cabd1c4214b42a0494f9572136408981d2929b24dc3a7897c92973b9c774855d1d8e3b3a4a3cedb12063b724a2c11302fd0d0e55f834f0685250e28486cb0a3e249a49dcabf0c42158c1a2893381461c2a405c80710160a6a498cabf068a1f6c13887a4925f2afc1368351067924b61b382fc8db327ac4f0400b92521b64005889f1999002e1df800a92573a841cd8ea2925332043308c828fe73c243f988da924f3d1c1e7491f88ce0fd248ccabd0b2224142cb491383be076c30a49099586133c28d4903937e26f4151472d830a1cb2480c8a30f020a7a47ec0870b5a0bfa47dca75129228ea23bc47708d2278247cc65d11ef1f2c4bb48f584920d9c18245a58b4a2ae23fcc7f9157d068630d81a10c2923ce15187610fa2096442248f1958629dc32842d385a6164c17348ef956e1974343823312f123ae53b84db06091f4e55c85a10fa5239e3138629159d239616985930a1d15ce55982a30a9a15ca01acab30c46168430d4033806a012401948e386ce1884242881d0ec5238655b816302d619743b082330b552376234843e91b7284455a438b956e1d041c548d5956e1d0432e85aa91a7088446648d19422155c43248cf8ca608bc34448cd84860852111c22313d625da465c03b006502062b484e080eb020403a462f8c5e18b456748c9957e09cc463c367067523161fa83fd047e026414f48c3822a05f23fbce171c5e39043fb48c1957229d43c848bf89a212a203fc07f00e922e63f783fc916f292c34442ef85de0bb42a841fb840607ec30b48b59d9e3b8a3a4cd330e9234d2459c7ef097213721d9cab70e8616441d948b1897614122a0ce291c7a394a1d9cab70d0e2d1c34442d9957212142da8540832f0b640cb83b2915f0ef41fe48ad87620ff221dc07b0e290dce21d804506e5229676d89bf1db900be066802f0191228e55e807b061e143a44fcce1031a338a446ce490642392a444c29f0e2a00f43c243f987f22c3c1fe4887810e17d2442c4db099e1942441cd091a2121fe4aa883a8e9734cc3a58d348ab739242ad8e4a90fb1a1411385f490e314dc103856090cf24f43ea89eb0f85211e12283f490771f24340483988ee2ad241bc27504e20a6241ac9690ca520c64348b5d10d520be2a688689057388471448299d8e142c3828ed31dce1fc2413cd970fb23662412c56907f5208e73a83611ced1fbe20287ee904334cc3aa8d3489cb24f44f5865d09c9207631084950a9a2aca3fbc6fb0d7a1bf473686ff08621fda3a2c73f0e8914a647f85288f232ae43a0879090371f5416648198b120a6a40bcc6118be036406f829e902b09142a84805846216aa401c195057d1d163a28ace9003390472b407580ea199a3ffc04d0e651ff60d4819d0c2d1fee03d85688fc3121415187e110dd1fe61a785108fef1c1475687f11d7e1fd67698ee68fe73c1c23b8f088fe31b2436385090d960f8c28f841e8fdf100c56647ed8fca1f2c49f86808fd31d0c15147db957e19dc58a85108faf20fc5ab88408fa71d0c34247cf890a0a8c3e882cc8427084c34747c7880611841fe45a58e86169434247c59566248455985ad0aae18523e1c977046225fa3e0c233045a1a2a3dfc7d5036f20f40db88448f7b27ac49a87b08b472acc31185a30c351eee22383d08f732af43ea8a5b0ac1) (q (ReplayFast.packedGroup 6 0x1fa63a087e8928703dc33544219566173c49085a30ae50fa667b8e0f16120fa43508b2108411b4658f86d112852ce656b82b9120525e6330897916de288a59bcad707ed2cd626c8aca9663196437f467f8cfe0f52594c04316512cb62d3852096572b0c524864e965303dc593c453029d026e076809b053d00e601480390a6503a6035804701d12c8e4dd8ace8133026404a8156820b041407a866a96431aa46f24b1f9e5e136c79846039a5a180a4a4c3cd0ce5064656189490cc5063e0c78191022d20161198804963b1d1c0f48ab88d671acc0988ab489f7194c27d8688963703dc38c498d9572347c695898c96332b0c25984a0962b2b0c26a8af795862bdc346413580720a7a099c13502651a6e34d85e095d71a94215430386062bac182476789aa1d9a589cd3303ca34d2588c07b06ba0332587cabf0cf22c5c33b4b0d94ce205c38a80fb02a527664ec8b099842029c6114ad59a26349c56a4b07934237c2408cabd121a164c2cb480f901e204414d4b0585322c0604282fc95f727ac4bf4af79642129254bc7750c312a4e38b82491409193618d88ff0c99210e022804310851a5e1ea8d3d1aa10b166fc82c51bf5025e04b829e8c5718ac549456185c2019417443e7957a164c2b0411182221a5a1eac70307a90ca638186e11a5a0ca46a086e91aaa1bc41f3852713421bd46f88a791c0e1c1470c8a97137d178638185e095eb1c0c1f346e78e061b9a579c70306510fa638183e88d3f1c0c34f44218e0610822b0cabd14961582578c2fd05fe0da408b4aef957a0a7c25e822505cd2ba632e857095cf13644e8c08305fd19364e8829e846f256c3264215846e0852572c30105fe1884125886e88770ba4172822508752b8e25684b11535024612485f301220fd256fc4b10a09034601e80d095bb2a7c12a823305452b6e0e681cb02ed014e029805703a12b660898400924f0c1402f82fc9157133c26d8662915338a472186fb14f21c143648509124e147c36586c71dce3b4c5198a831cae1af43068e349107350430186111105081e10388ab1152095a56bc41908360a7a4b9c973156d20864108ab6911737e44458dfa95ab34fc68385e2923f3ac475d47c58836247a3d3c7c50f4e2aca50bc95b0d0d247e20c8a1688cf247c2338ad381220ffa324c6490bad2b460fa86529597044c5134ac9907228245504ac788ea2a82562c5750966198a381cd5f03ea3572197c703065e2b0466b432f865e33ba560cce119c6333c5808ccc956313d43fc4aaf92ea2db44bb4aad8c6218dc1514aab8b9e2aca243c575090e198a554c02b004e055a553c5ad0341030e05f80c305cd2a9607680e705cd10f614c87a5087908e611c8214954701ec063806b05cd2a8626884c6953f25e45ac897c953b17642ed829a9537062c0c38acc95330d6c23a8249163e0fda54bce2d1dce39047698e57150628ca54accbb0bba33ac676889f199a175a549c8cf05450be655a82f88f0f1e6c2e7861a8ecb394c72a860d1c6a1a92372c95d14b9065677185e6832306440ca84bc8dc31b943708d331a6a34ac68f8b051a391bfe5248976852b0a543c346fd8bb2176c16e4649989a19240cb43538f621d3c2ba8b4b14b625ec1a987d905461d94174430d956a0c34184871f0f31175637e85d48b87170c2ea43f18b861bfa1eac3d507e10efe1df8cee8e070cbc67845d58baa1c0a292c5d51d8110962928e4f1cd50fce1f98827084a378a50cc3f31bbd26861f98ddc8a4b14944d044319cde10c241cca191071297609f8a5c938b04fc4e248d384e2234a540c89115011df63bc877c92c7201c4b14a91957e0d9c131867890ff203c43f481d86ce2072111c22104451fb640787ec8f2f1ab455d46278b9e1e5c31386188f1b136c3c647218e422aea361c8990d851c362c4870c94730e0412287228be313442f844bf8aea12fa10ec397043909ae13583910e690b1644082c511162742336cedb1dba167c51c459d8cda2af210fc381048a087a075c0c101d60fda2c0c59d0b021c322eec6d30bb92a3e5258650951b29dc3284a8b87220e4c14c4a89842a0a62543c53910852a163ea8a5b11752a0e736843091e32b0c4488a4b11e1296652c86649503292c5104a7b8aee15f253cc6fd0dfd0f961f283ef0a92227c66646b19d621ac477486d10a12249c28f86cb0bce3b8c772855d1d8e1aaa539ce5314df26847348524936f26dc76e41d583aa2ae2533c01d0036205a4a5ceb11d763b5438486c90a12249c28f86cb12961b1a531c79b1565297e6fc887b1bf529762bb87cd0d011aa66fc8b191bf510ae354842a94a720244f989e0949f055c571815481bb1fbc06b80dd0ad103a6074829e949b2ae468e86111a4e34f2520c46907f62c4451245c58b8a2ad251fca4912fd078e0f1829e83c307ac0f08acc84c30fd406983fc843b087413088cc8c07350c3018d1d1a4d28f626a855e87b70f6c1ee82fc8e970e4439747498e921d2c1514a39882e2b320cfcd3312e634d20cdc19b033e2b3251bce57146b3b9c7368ed3086228ce2ea8ebe94631dec4fb866494532c241724a2788d20fd2512c46907f908a655e82291439288e3308974944329dc51d4a1f86022c3417f4a1d957a0ba457382e294371e6c2fa4a078896281a50bc90300060a7a50aca4b1475283e4bc8b4912fd) (ReplayFast.packedGroup 6 0x2b840a942f986622d22153ca95169105867028b4e82372aec55f85af156627ac5d28be7099e2adc41c880916c6278449f896d054e20e44f5880913c225b449f8b63156e296c5f384cf024a13b44ca85050d660dac55a8ab9096a0abc2c4870d0b02118423a8af90aaa194c343808703ea046c24282bb0eaa22240e9816103ee1e1418a803717d60bfa153c4a7078e0edc1e082a710722adc5e08ba0854f2ae443485890aee0a9c393881505f121a62678be7174a1a3455c81a7034a129c41c8809156e296c329868703ea2f145d08a5b10721c3443480870eaa1ab43598ab502aa05844a745af95662aec5d28abf17ce133c5f688090b5e20e44f589e1127e2d8c3ea8ab714b6133c09284ed132a1acc1b58ab50b121c342c0846108ea021c08d8be9090916be59e883913d6278449f87d5156e296c4ca836b156a1624386858108ea021c5f485ae97db2adc41c8ab917822e825f5c245053121a63868581010e16be24284c315ca092c16a82fd0b3a188447f85af10d12fa632e897504661a1a08dcab509862b94125855105fa046c076862106c62e8c43487370ab214ca5d0c9eb0d6a1adc4078ba097cf20e41cd89eb101227825f2c5cf0f362e525f1c263118d2f860f88acc96871adc5a1836a97bf2b0c16e8b4097bb0e6c1bf8b4097b72edc69e4bd9956a333c44f83e897af2afc5eac34b0cf12f4e5418a6f0b861fc23c7c9ef0f1e26725e8c299179f25644654bcd80a225625c4c93d0db118f66308c5f1712205a28fc52f0d8a142431e83ed0a3e0f3a5e5c66112f92f261b18acc975f05444fe8bae978f1644482859c978b20dc463450597820daa1aac451095e0d540f985049787010c229835112b20a2a5e0c5a70e192efe35a836b101e20ea5dec1930f220a8a5ddc5fb16ed2ee60438300976f184468f4bb58866296a5d9c005155910ce3c281570cc225da0f2cd331a6a0794219460b825612d20f4cd331a6a067c0f481e50c152ec602880c896a7061c5a94baf83ea194a5d6c24b05f924ae4958e5297572ad4667889f0b352e1665d8ab5199e227c5c249e593ca2d3a5d4cded17152e9e1cd86d881c731840718c5e974b20e449e88090db12e8e38a8a9b06c6249a5d0c57713c10c7e7248e4b062f0c5c18f8acc973f045c34a4b739bca17ec5b94b2780862c9a2b8c1170609096612c8570973b036c06e4b9b957e0d443cf833c94e7395c7148a831c7a170c53987f09733355457a4b979db62b5c76e4b958ef219ca5c9c5250e05265e267899705312e466758b48971f25643974b8d9d6238d472086fb14f238a435e8e3d15063ac43f98a331db63b744528703083624ac5394b8b9c062d3a5c4c2bb15592e1e1b7874e970b175c2a44b61901a231e4638abe907b0114021883c833739247258923063e0c5c0cd48a9921a22a24d6c80916c119a633789ad0cba1d043344b838a92344a5c0c5490bc5165625e859496ff147c77186c50c7919367248e4b111a193201ac5a100692df631e851e8c9b24143264b7b8bc61a6a07ec0f101fa05525bcc7d515f52dde71a8d2b1106355457a89a11a4e34f43778df11aa2381c1ea8b471bb21bcc5b9cded0b9916561828301047616525b6cd5107a92776182892713b9090612082fc96d3390437d86bd14f22a0c3828a331da63b9c5b2c6c70da12d8e49a86d88ba317442f047f58fea171a454c485115120fe29c883e96c324d450486d8867b0cf455f4b5f9db62ce476e48239c5638f43b288231ca52d7610a829896a707c40a84b1b8faa27ac5a944b5834a2c6a165c2cb096923ee52d87bc8c77292c47d458396a21a92103c35113d6296c31d85830b12203c1034b5b85362d662d4870c96af1f544f58a5b12ed2d4e32e898096a31a743504b419586292c3274b1f9a662c7469a4b0995761a8a505cab3124216b430d47518ea22b3a4dfc7d50b2d108e2118aba8d8315ac36044238d5a108c55a46c18f9a24fc360498f8f9a1b020cac705146606524a6c5e70da110d62c98b40852b247414a4433963a0a7a216c925123a1472211c423085a10cc21a842f11b9248e446829f0637392418d8e4a8caf248c32b494b8ab206022b9c1690ae506567698ebb1dce3b3c0ca86d092573924725888d1416156a494c16302d619744a6491f8f9a1f9c340457184a6130a01ac17102d615c430f8b33006922a63eb85390bdd20a6486898e8b33166415148278d3e1a82261c86b166621ba255cac30956130c25348238a5a387a365c6cb0a3d1fde25584af15991fce58f88a88fe32c7c29287f11052247a1f2ccf716120f92358cb1f0d610ca67078b1f06511c0e58f894a8b9b383c58f87f68b8f2c7c4df43739c1e33dc58487030fe624a44958823104e0dcc2e385cc8d43383c35043c999ee2c2438183c88b972c2467b85ca8de7383c37945279c1e149a34fcb0919ee1a7a303cb0919ee181a2cdcb0919ee166a1e9cb0907a517465848cf70ba126c65848cf713610fbe5848cf707dd065e58481968a9333dc2a4454799ee2c242a346df99ee1b7a005ccf70016340c68d4509963e142228fcb1f0a3d2d3e7078e16969b33dc6804b4999ee33fa5a3ce0f1c312d0e2b58a5c968324343dc45998fc61d8c599886a8a7714ec30d44c5958612ac26284a6896b166425a84ea967b2b0c2538b0309412cee2e785710bf1)))) (q (q (ReplayFast.packedGroup 6 0x24d41e081a91cc22afc55c84cf156e184468e8cbb13660cbc6838d151a56350400586e3094e04842398f1d113e0a2413f82870e5e14441a28ab3189a029c1b1879b032e352433985dd173207d45c883f30f4a3444378812b0e5629340ab8b6d02ca06140cd8ae314322e1420f41a988ae11640d6883913c2093c7308abf1dde0dac6e88ab907362adc3088d1d197626cc1978d071a2a34ac6a0889f189a065c2ee8b911a22293457a89a11bca17ec00586e30dd21bc475889351d8e1f54253868d08e63c7471a82af035207d46a481ab17762db4095872b1db63b746ec83e1020210645398ba30ba506a60e78eb10aea194c4af8edd0351174e41e8156883f387c5bd8bf683532ae455b86111a3a26cc1978d071a2a34ac6a0800b0dc6374437485fb1bca20e462681a9032e3b1c2ee8b911a2235245bb41a995722acc3cd81a883b7058c32e841e835f27ac40489e082e738d4608408997da11d4044408b8b9e263a044c80910722aec4788c1f10e2077c78e8bed156626b444f8cbb189a065c2ee8b91157234744d9832f1a2e34ac441800b0dc21e6c2678e61157e379477787d513d617ec4f0839b049e25043468ab71a0e2a746888a4d15ea0fcc37888d71c6a05cc55c822703ea2adc44f8cbb189a065c2ee8b911a0e34445268d4916da133c3198dd11bb22ae468e89b3065e345c695888315ea286405280a300161b841f986f10d1a3c7471a8a73107a187c3d281ab048a1cbc0d783350116265c493808882e7076c6e889a113ce17ec6f2889f197617745c88ab91a3a26cc1978d171a56220c00586e1156e341c6888a4d15ea0fcc3788dd1134237c470386f30ce635245b68dd91bda2e2c5a68e410df61af454185c30fe229bc4118c0d16f62e140b985d293cf37442fd883d14e637646a48b6c8ba705944fd41db957e010c1a8833d0ba619cc0fa861f03b5235e46b88d9181118ce05180430c3e256439787a48c3f04ac395814e8a33010c1a880ca83bf225c44a836a83b72f345f441a99566064c55c81db03be14646108485124a247459985990c3e18cc0d487d713de279c3a28acf14d21a12610c5190ec50d261a48363161d307e2348bec91e32b0c55b8abb157223c42348bec91e323c408d8897112a0daa60ecac314ea0642306ca830c1a395a5b3c017183920465b38810983b005400c88889837381c3794c1986c619da5c4c809171129ce450889d1c3e392c5394c158d36184455b4b699bb617046f686f3182a2da260bcac306fe133c26b4c13956e181c6094c158bf62e2a609c6110d3530466e885fb1bb2381c3798b72981f1e144fe8ad09777379468e8ab91ba22eea606cde50bf62d422e9c5d3131d302e1a88a90919b09c44664b7b9a3a2dec55c43e7921a0f9a1f6c5a10a410f3e1f683ce98132ae42d6879b098616d43424c0780f60282602c1a502212fb655d8ab50d5921c65f6846910e1223632e897486373924725888d06360c5c0f8872d1111300e12582fe9803169c30a4bb781520dea33fc67f176e0f52438cabb180114de10081fb0b39095e43882570a6d1e9e05387a698032ad43564763890a1d8c2a6849493eb27d44d3897e97ff28646f84adf83e62b7a59fcb3f0a411d6e14d875b0cb225da38dc5df0b5d11f60d3847c883f1fa438d43e387c6107a5fec9fd0ca52c0626a8b0097f729345b64bf998c22ab462f4bf79bb629ca250cb2509412fd649f888e97e7065c2eb4bf19be22fbe7038b4897c73af47678ee90d8e14bc1f18be3083d29ce6f88e070de61bd45394bed823620e455d8ba1156e2d645594be980860d44064477598c21dd462f4be7899e1a3234ecb8b02c2222c34e819f0d3529ce6f68b49171639045394b7b956e341c3088b7a978b10bc5e24be59d7a3b3c77486c70a5e0fb41e78be396fa1b147718ee50a163ac43554bdb9ba22f2a5b4cb4d16d12f5612585508caf29f432b4bcb8bca17ec5c54bc59576046c41c8ba1156e2d6455946c18d6a1b041b54b659dce2d1e76d87c51db92a8e29287031da6142c773870916c910ee55e835d08752a4e007800d15251b9e5518abc806b00d455946e5827a050c37243f38dce0fca579caf307e51ba637386e88a132bcc37443ed8a120fb21f1c50907c51bce5a386f2969b2d1c7174b49968e38b21dfc3bf16990cbe1978b4c95eb355c57a48b799da2d22266cab70cce145c26688b715792b965e28abe943f287c5724a6394c62afa1bbc377157d2f1e5f18abe972b2f1c55e498f972a2aea48fc939123d223e447898e8ecf1d9c55c4ab195622afa3c3c7871565297609e8a5c938b04f44e24bb386fa04bc22388dc8c172f9455d438d871a182a1aac4ed06a910d621a8abc9293029c4a448d3843208521c0c38111a521fe44a887e8c4f189c55948239046150204dc06d01352d3e51987028bc304445e58998896b12d42f04af98ee213aa570c67514352a566308c5f1766205a531c34f0fb5089e53186728427089c1094a1b957216b450d49b1834a069c4ac4869825a04ac14c47f5936217820ecc1d100ba07623aac661149d1d4669e867e8b972f5455f45af97b62b521eac5cb07a9163e4f587d512ed15266998d350b1e1d4228fc7050fe914162a485de896b341c4d843b594663aec7698ecf1dce3b8c363851e8237046c5618ba4875b0eb41da833182aa) (q (ReplayFast.packedGroup 6 0x224c5ac456386ae158a2b8cbc90ae10c1e1e6879b03a102f611f83f701da0c1a05dc0bb017a0fd25cec69b18192cae4f18714898f20e450484d9098d246e26c85548a63292455b41ff83fe14c44db48ed897a0c0a047c93d184d009605e8025011d20fe49e8b2a8b6f136c2db47bb956e30a4329409782fe2bf404b452b91da246c295434d8e162ac21a3c3850f75018e1a6834715350166031805903a5017e036805f03a51b9e373829e81cb292433140dd81ba2e7406a856880d72af41a780770f9e0334172806b01c91f3e55e834f00ee0b8211cc485101220fc3e74219843208e2618cb2f1081022e0458aba96e31f641734afd82fe00ac0bb417995fa05e24abc30f05c91d6e561875b16e2255a617c7290b551b2e38b823d158d1b2672186fb14f21c1436483cf0d961b1c616cee71da628cc5418c2b8a5a395a614c57514922cf2613c9eb0af91abe3578aba95a72b4c1fa4c259d8e1494769867c9847092c3f582fe984313d455f4c1f899605fc01588c4842f085c11c4c098b5e2db25fbc70507692fc601784bc97db1c540bf4b7b80c62dea04dc09b03a92f3603b80cc96d306140c48715047e2da25e2cabb0ee21e4c3394bbb82fa04542a5880595721e6c2fa4205840a201415144d789ae2b0a458c35f11612e9e03d835901ae031a5d1c35d13c501960328059060128a6035805b06010b8e55e8a2905c52dee55e806d14522dea5c7c6d3156a333c66b8632970f34444c68d2d11052dee036806305c522ee2c9890d11752dde4f989f102a9249e1b38249124d027e2ac8557013d1afe33081f5008a1afc0a74b7382fa2acc2ac891d10d92da64ee85508b5f27643698cd71722344c2a385af156d0e461c983910f492d6e122839116692d3e7738ae18d8e1b4256acab502fe2a8e13087149527256c03b859c80eb01d438a4a919566239c3c34a87831200f4219490f921e0d3c12b48198cb22062118c97712fe08c42f7453990f22a1a0b4c1690a722cea33fc59b0cfd2a3e68f87f4951b38d45b94a7f86d20d8c54d4a739ba23032534c39b06fe163a529c38f174d29363f3875687130e3c51341358f0a024c09a438788720e241c3843714872afc3d2834f0a21288625e8a1c91af235c55f49ef8602188443249e78312012c2a5476d8eda1542458c451116126de55b8a490d0d19462f686508cfb3b1c75e8ecf0d623ba433e49a79d8e2a8a4c8c80f14ba0a6a26bc4d109ad263e5618a47131d11be55c811308dd263e36b864e813f027c0bb496186a21e9454848f1810a10ba3e0c233167e1f0246bc7a50a2122d63108344813f027c0be41df9586292c0ef481d89b22072445c61d168a185a40ec24915b11d6e5468ac28e93044c51240bf81ce02fa376c90b0dd9104620b8411159902fe05f83f68e572a3c561471b8f4a19e2376ca430cc91a8614f82b300960ac233ec6d10bce3b1c28588b48ca319f456740f3834a03ca09cc45b16b504de09c81368c67227c5c84091899e024230fc9b71db50a261cf82888ba738ac75888231c7a29bc72c8a8307e22d3a2e0c9a713522e1a22cc5590c29115e52d875a885f2ae4268811303a1107e55c84d113210f4622583d0878b1e6c1e243f9899e2a4a1f0c10908120fe21dace3510461af45378431076904de09b8298863724f451042898f4a11e2143c8791039093e6838d110e362ada108c95112c5077e3288b750c9d06b6127824d13c106ae6f286f10dda37e46fd888b1be222044d08749035334f457a408990122fb423a8088824b2e3c14c4089957606ac0d48089085e2fb40928de50bf6227c65d89b310721ab46678cd717222ae468e832f1a2e34ac441800b0dc235245cc83f30de2294c10886b708b638d4127836b039e39840ef8f1d1dde2adc683861113b234445c28a4d16f62db46ed8a190b8237b43798b8b169a390437d86bd1506170c5b18a5b1d8e133c0d68ab714b61f541cd89f308a625844b683b10d0e15442da824b10d6206c3eb889d033a19ec3f441ad9d6228cc5b487031db63b74537841b0832257c41188170ca61a843bc8c39189a1a7a092c5fb10722aec0d581a9011210bc0ef8f1d1dde37940928bed113e347455c8cbb13660cbc0058ab71a0e184468a86e31a5635040d6883915762adc0d482871c6a235c55942879bca17ec55c8ab70c22347465d89b3065e341c68a8d2b1a82002c37181ab01122afc6a48b9907e61bc45f6889f13b217745c88d11149a2db450c8df11c0e1bcc2768e6110722aec0d4842f03be3c74777812516c62e840d78a5b1d8e073c09886ad073625b423084cf0a161a1c329831b199e2e142aa87470ef21bd45bd81291872376c40b8ded17162d3472086bd1506170c38286c9079e1b2c3638ee71da6149453788230d42313434f41ad9d622d8c5d087d513d6296c7638abf1cc2224c0e781310d5a13b471a8ccf1a9227642678cd717322e145c883f315aa2dec3788b6d1bb628642e08ded16d21bcc5c58edb1dba2d341f08419082e2e345d18e1f175e228441e41ab957606a45618897112a0daa0d4cbc501132024044419b957229fc570408997da11d4044416584fe0a1c288408990722aec0448871156e235c55940f193422fc2044cbed08ea20240448839157623c460f811b03be27cc4f0839b099e129c0908de51c6a03c47778bed0bf6) (ReplayFast.packedGroup 6 0x2c846f84c31989a065c1538c31170a2aec356424184820a622ebc9d90bad2f9e0898be683b71de42c98a5b03b5311627684f11599310e2db88d4877320243f043af875e0ee41984359957a01ec192835905cd310659c897a987f007c00c8a2115791f463e889ab12f503162b082e10e2a03140a84c3d8f9625ea61dcabf0e160cea600cab3153a300414d4c37957e256461ac35111ad30ce6a48b989863093c6a48b6c985b3c7424e8f1a983f2af408b8a1c981b01dc33340e7957a0a7c25e823f05d2039c2a84c0995fa23140bf4c0595761ab25fac30505fe18843b94bf19c6a38847148e4318560fc42a0843114661c1c1da4b4f8d5a2aea09ac117097a036e0f880db01a1032e06589e302692bb654e871c9307260c55d8ab50d59260e58480a316b62adc1be87a5123604dc602844701ee0cc438a82b715762bb44e988a30d6e2b7a22fcac309ea1c9422f475395761e6c33943f988ea0fe2036c5e500d91d3632e82330ea61d344c1897c948f0c941bd49b99a5635024dac9b513722b3a507cedb1dba1f144af82090d0d1a766f285fb175101b65a7869c80bb0174036830093bf1f643e1457382b615ca2fcc5930bf1274655e84bd13a22bba2b9c1630ae51eb618389df0f591e1e04380830f0e2ae22e0c0830e290a5e14b862d0b8118665238b78860f2acc30c861d010e0c1a291c5231585275622f8ac2883f2ae40898afd083e10bc02e89d48a0f15642834041808206240a846559572044c21781d109b619524bcc979141e25fc4f9814c97cf2f9c55a487d95721e6c2d6887c97cf11d40bb4bc98fa20a8a5a5c55910721b740bb497b92fe2d2c4bd464f8c9e2b0a2cac3670b29121e26d848696272c4c54a42e3957a12f41714bb7896611fa5b5c89b0f6d036606c807b018d086e25984d50951085610d821496bb1f64115897e96b32a0c53789a78b86269a4abcabd00f6255a478c8f115712d5608a8a40969f2c845c54b3f92961a6a597cdd9100737b45c588031bf5177e68385df163727645c2494b963e252a585ced30e0e2d3a133c86504ce21b257fcab5022611a45ad8083026e307a568c56915ae2bea562c621161d165e10081fb0b2d0f165598921078911fe267847e9513284455a8245098d148e2678522929718440cf8ab900062c4c14f40e18b22172205cc0e10172252c3d4459983261e4416c859883a72aec351405b80b601a40e9464f927a193a52acab71496164c3444a13847e0c2c17f49d5812e042414f46d78dae2b0a4b2c4db14ee1a3241ac9651069263e5618895131d267655b82c90596295c4fb899c8daf1b5c327ca490c9d271e2d287e0934b09e413b870b021e19024ccc0a7157e0cf41a7446d88ba11b4566499397e20b92320c2990c82250a417c879105d254e359883916aa26624a2c4f518510d361a68abe81030df40404933958612cc1bf84d69077202c41d45c79c52390c37d8a790e0a30b42e3488180b60752401cb8b0d3a22046fc466f890a1d3c33789a48f072e2c71486c88e5b14b472945bd958624f42de466590262fd2250cac309421292059c115022617d2057c0af01660b82286c90d14aa27dc3c1866489771de439d40099426002225cc5590aae275a1c3c4f3018100264928008859f2ad4234894482ab30c442240c186d21432023c2cf0d461ab455a86b3088e091c55e8abf070e2afc1a788a3008e1a8c22389d30d661ab455a8575096612e458584bb15862b1432784db0182136c55f86a3088e1acc3568ab509e611b41b4833b161e143413b8439014e0f340fc87a50e3a2ae4087872d111229d413040c190062c2c55f834f1146111c05180a50c8224cc55f834f030a1c7c0c3831d01622af455f895300ee12ec58584b9069e228c444815503162a6c2b8834906c603045db4933866203dc07d870b0f4a085414f480386922a6c198866101f60c7414f895b00ee2b440aa4387869e2402167c0471579091e07d81850661011e55f834f0d46111c4e389d50d661ab455a818916ce0cc41c380f7008e1a8c35984470d5a2ad40c4833101ee2afc1a78b6703e207cc01e89d3139a27542ba83ad0e72303c4ad81cf0a1e0dac00082470f4a272c310836706d221bc08b887b08ba200a023c993008e13cc2368369087e24cc587404781ee07c40f98abf088e045c22e804700ee0b3c058870b139600cc1768a8893270d3c4a982e900ee02c4110870b00660a62023c0f7069e264c17087d904420ee43d2880310f6011c4228841165e03320aac44702aa05441d380f7006e1c2c5ae4adf958625745a04915825e23723bfc17102d62fe4559453d8a7a1dfc2fc42ab8c420aac27343bf877e338419789b319762bfc6714379957a2afc1a78914846301141bc41b7836e08c2487c351121d081e1038abc949b27f44bb8a5b156d19fe49f836a8b5f19fc55b43d587aa0fbe1f785ae948b0fbc604416982c605a24b0c961157d076e0ba81da844f029c11349e794b62c6a4ccc9e71569207649c8a4c8f8308b43e043d188ea20721e2c3c515650d261a48abe84cb09941e8435f86be2b7a23ec47d158522c65f38ac287cf0f9c55e488b8d5a2aea331c399034a2662327cac30cc62dac32747ff83e622c2345cab9167e1a2a3d4c88b156509d613a87fe84232254108478f948a1e3a32bc7a90cad23361cb88cc9127))) (q (q (ReplayFast.packedGroup 6 0x31241fb4aa593f62ff2526c453181d25fe5578abb0d5a1acc4ac82af06d62a3c26889b104d21e9403f8af7094a1a341cd89db157a1f344f58575156a044c406847712fe29340c4871515ae2a92526c04304fe2932552c23f07ed030e55280c307ed2bce55a81770a9607e4191c3230e292abe55d86a2951f09b449a8a09101a27ac4f041cd839607340c04a3f8aea29242524a31957a08ac25987ce9443227c5c8423b86ce006411d88ec8e370d9c1318bd68b2b1c6c55f4319831206142ca43138e2a0c4c18c8a9a8adb06942b64a198b422aca22fc24508bd280e49c898c90173ac47108abd17de2d4437b872d14f2390c6158a6f15062e4a3c0c80b0ead018618e878100c20a7a4fccd27035120a607c8662902320a455e472f80ae2ec20cbc197172222dc5608bf2886b2af43ea8a5b102210d236fc6df0e5d1f8e2f189390dc217dc3f149d98bc624e4370898d0fc526fe5f88abc937338245a449a59c122d32379ce090de51a7e7038b4c82c31a7c0b046eb94321baa4d0ca191be5263e4d086ea930b34fc57a49439a7e2db21dfc3bf1a29002e1df800a865f0cbc68a4939865e345a2f1c32f00150f961f285e28bbb27642ee46d393b21b4a0cbc1970bb9081e1a782068a6327e4298410d962e0432069c0d31571107e20f8ab49077021457f40b9815602e2226c12f13490046008844c8b5f004449c422f845e2b0a0a1c14310750fbe1f785ae846708cc55e491597922aca478c273184d03960728ac29107295c518486f827e263a41fc0a70691207641f8ac28f831a8c55d453b8a762aca155c83905551a16403881c8cbf1f0455c417582c605d2298c65f0e9e1f5452d89808a23352466783bf1572347428889d915e62e3c29845f5999e0efc17c85f51a922bcc5cc8b1b0d090a9e55d86a3197626cc1978d4913b20a9c2fa8d1715e62e646838b868e5f1b8439747e397322bca397cc4715e514c62988b988e33065c36946859a2e344c3014675871e245231cc113153117de55c8d1d0c2226e22fac00b1a2e1b82298cd171a56220a28bc79b0115144668e8ab900161b8c37086111a123452249c3810f49122e44b889515760daa231c8f10e2d063e137818e889b1c5c39741038b36040a20ecde51bda2792120cc610c72317a0c7c34f04d2010c21e412b89d62b3c501886e821b1e7445f4103982a2a3a035c4990a21003e51080a71566173c2ed85d9168a122c55f8b75021a26ac38c8ab9137e126c24684f109da040c0e986b5101e2adc33a8abd0f9e0d3c3ec851700ee0b9404386850e8e17dc0958abd031e0c443e787d9001e00441a7893900d620e423189e1026a1acc557406b825201ac07481350006113415f841d177a1f8c57c412b974227ac4c28a3e82072acc55f89bf09da13c4249849909361c6405385cf021a0d9c5ba85d90bb6122c5a28a210d4609d41208a9d00020a64081895d1625040e0958abd156e14c408a85f5031e04ac0378103066212f409a89f3000611343e88bbc8beb286c5dc85f48a63250c298866a95f321cc33d4aaf93e6091a443c9eb0dfd19d64ae8a1484832ae415b819b0cea221c12049bf956604342ec85db014e298c55e848b144226fc559810d0bb2029c5318abd112a0daa4dfca15156d1c665598abf0e3217642ed8a21069e2af42458ab7142a22541b54719814e2acc08685d90bb6122c51087db09362adc38c89bf157a285444a836a8e33126424d8ab316ea0adc095838d0e322a74298c6610f9614c44f58aae9563302c55f49ab98422322086c9ad16ea2acc55f8b450bb2176c51080a7184204ec35a8a9d10161f9c1088abd06822ac41438af913ee1e741cf810d13552be655980a718422afc35a8a9d04222af41a08ab70bb2202c1438b45144228242cc49f7957e2ac43ce893a93572adc55e880b0cd619844d584d5141216624d5cab710163084004848b0abe12a42ba88f7153e27dc4e189ab1352130c57c820496eb2ad4356422984522af2589ca15156d08a618582288c831a9c3b2413382661902510ca2115652b263308330944317641b58a2f16ea1f9c4098756937f2afc1b3834313b620da28ecc2103bd0a5e14b851c91b72b2446d424f999e0efc00582f91a2e1b844ec8b851a26180c5cc83f30de21bcc7038df11432093c5b6423394b626fa116c22d046614824e5cabf06ce272a4b1ca211579208671a85408feb1a6c3fa882116251cb67108abd0d4e1cb2067cab713fa033a49cc7a51799223e49c888f049a258a0c9cab90f36064a51ecc211479315656184f5094d004e55b86870ca61dec165400d802600340078ac30ace117a629cc21071e12a2121c243158d1d6e561889b0eb524ee13b870b0f4a01dc0394539921a14e21abc357127531464cd899f10dd313e52484a0989720341398485092a312c42d87631565312e4068273090a28244374323864e0c8c54d4b3584da13d421f4a3984961f9c59a497384ee28e2088c1110531224625e829f047e0c120bac17512e51cae56188910e5505e60bc8176984f20346134b0b94662c2a2b6cab909a215b2624c30b02362af2623cb8717312f26314891d0c391ed655b8a5711a911ee55f83570fb508be392847a80572b741178bc912fd009e013802b02a1127e5618397093d1bbe3da8ab681a72ad42f88aa101a6107a375c6eb0dde) (ReplayFast.packedGroup 6 0x11b229fc83502a90dde559879b0db62ae41e685590262044c265837688c737945d44377974a05e2029ce21102214fa011cab9157e2af41a5811300a6008c0bc8181068a041c23982e306c62b8a171c189157a1c7c17482e3044a120438a4053957209a413789b108c61c9a011cab909aa0ddc02980230e2e1cd4117453f9bb20bec40185c68a7b2af407b84710e2212f2008c01115661e8c5a286050ef2164c52d86530cc21f544f5890d0a7a202429f88450c771de44ce453f935a04bc49780b7140d05ce245863a827b133c1bf84a68023164c7308abf0db60f343bc85591d8e24345598b450c0a1e6c626813d0a7a2ae438c81830a7e0be40898a0302f220e423484751dde37942fd8ba5035e2b0c78e839b128224fc2bb88b102721eec1578d49186230cc0d2866112da257c4ec8bff1d623b74378817306a219c461b8733067a004405b82830299048e091814c85f7268417d41b5836a082a328c90d0279086e58b879d04350c46382831083bf225c0ef45f99a0e2e022e3cabd1c42171a2f7cdfb1bca03c22afcac3099e0e3c2534539958624dc07240a19572020c58e805b0141120655c84d500b111c655e822b09660ba2226cabd045612cc17044458ef2287416985750d11108e3bd8a5887cf00f43568ab50312055c09843b398420d121cfc699197602f2196c48b14750c4651b8ae0852f349c408424d9d8e1a7c3f98e410a5a1bdc72b8a7915062c2a106c6a51cb2394c2128431134d08266a48ab5113e0be45c185df102104fe1bf855480d301a444040678312012c033413d8ef217e209bc4b3167903ce5398bf680eb1f7443640578f2e014600784cf01e6201c1c78c2100022ad42aa80510aea12442598abd0f9221fc12587dd1472289c2a88ab9021e1e9402b8bb3025e113403a83ac80af2adc4f883b309020a8c3f4865b0d1e1ddc55d4051801e2ad40798c2108fe082409b820d00aa014402b8ab7071e133c2458c21027a04fc16e887f142a092c3c6855117660d54196836901ba0332106c38f099e308443f824b144e043c3858bb2826f1f242678807071e30840008447026e14e4486848b00aa069c55d8ab715721de452583e70b2622ec31a8a55119e0c442f785b508e2270c50f4137826e237443f870b0496043c51342099576011a09dc3f10e0903ce222838f08462cd409d400f801e2ae455f80f3073e083455e8208841b204c37940f3801e2ae455f881301e61bcc55e8c2109aa157c0d2820881e727ac40986f3157a003c55c87cb0fce25443408a2b157e1c6c4bb866101e6082600087a513ed003e3f38685046a093445b8a0913d6003c43c88ee801f1a1412689510fce282453a8ab30cde130c43b88751566168453a8abb001e00243cd87530a762adc3b8877b041a082414b865091df0674435466f8cde130a0cec19d108122de55f871b04da04bc610844b071e237242acc1314e51c6e55a8abb0d591bce245891e8c83190439643fb87ee2c941fd46c3957e13d446b46af8f362a9a353c575189d1a1e2348ad88c1b1f2c361413b82761abc55a45dd88962cd22e6ce35104515ee60d81ef0de5130638d8abe897f17945e589b91c52128e76386c90fe50bee5f789b903df2c846f641ed9da62f920eeca790b9a147c71a860d1465075626a830083a31a9c72c876517a505b64c48b36823321544278844817b17745c888b71582175a03ccabb0d5901ce4ac8abb00e60abc35b857680e726c44ac82690f4a0464039895b151e025c05e84d111de2aec3388453156e0ccc03f86a300861acc5b489fb13fa01e42ba8bae80f301e426b4119957602f44ac8a31055e1adc35a836b08b61f940a140bd812e26c44ac82690f4a2a3c55d867109da0ccc47784d1055e010c05e8abd023202f455e867106662aec4ac82af101a122c1b586c10dca092c580411989460464332836a82332af40428695023212fc26081ef010a1a5408c807312b61a8c03f84d116d22adc52d82af101a0dac35987cd02be27ac23b897b086617c43e2841b03e225a40ea875903d9057e0fa89fb13e62ed205ec9b112b209a43d289da812f2aec33889b112b209a43d28a8f066623bc04286a30d5a134403f82af0cce0bec4ad8abd0af62af402184d1101a09fc55b8a5b0226025c0b6815f1549025e0ee81d1156e296c08981bd0e8e0b2434381f50cc205344f986b308ee02f404b457b8af60abc1f58b010cca0daa2bdc6ad157a24142bd866506d5241638a854b0d651fce70f8abd1d8e1fca477cabb156a1ab20bcc179156920466838ab70d2e250c3088d1f170119c64ac89b104d21e944ed8abb04da2564157897f151e1ab455a8113155e0dac26882690f4a26c455e848b0ce201cc0278665047e2bd417f467192b226c413487a500fe09b455d86ad156a2abc38a8ab712fe2af4525848b1c3e1adc15782dd1a0e32ec4d9832f05f22e1c6a48b991a22177c44f8ccf0d660dac35a82a700862a3c2688ec71dde098c6f2880d0dca1f34332876f156631341258e35129618f4580808500e61a5c1b482ff12b639843758bff0ce2149c48282c517de390437d88ef1bb6040c4088c3891df37b45c58e290d7a38f45268a831d6223bc2e18a3305463b4c0018709172e3b9c363852f07c62df43628ee31d9e3aec5378e53154a113c4f98455063e07c45da4af581da)) (q (ReplayFast.packedGroup 6 0x19840c481ff153e0d4c12a4223956604c43ae80a30ab21e9461d870b00021d2c1b1836906d6088c57185a70e02152c2d5852084ab2ce41fe4205953e095410240ab825e1772015c34106c60da45718a630962123c1a7893d101227ac23b84cf147e1564097854b0a6605f42d5810f069a0abc60685af001e021c17a80ab0a420ffc2088743005509ee13c8732816b133c51f880913d61b4c2f185591e3a22c4291849f09420e6c1cc879f1dde278441c86dd199e335c22088b10736148c3cf83990942127c78e8eb105e202d444f89eb11620e6c404852313c21b74777879f09423c742678a3f14d20f2c30986610cb23b1c13d8ab3008605940a681f50ea509ee3698ccf19ae2e4449c83cb1976175c5c186030bc61b846e886e915661e6c13d8553109a216c40d88a11782264213dce1f156637445bc825f13d61f543e186111d62133c71a8e610cb637942fd885f109a28342a686f11036156c293890b0dea29e46838505035211947208e57150628cc28f8edb128e26ec50c827a85e32af4710834f05e2374436989eb1012278436e8ccf19ae227c5c88d071a2212c43088eef15661b4c2f186dd199e335c44f8b9112720d3c2968e351cc2298c33b8de506c60da450485fb0a9a3b1c06d8d490651110655c8d1f189a288450189390dc20f5455e83cb0c2632ec44f85d705c6352402983f30dd611041a886388883387c2938ec7157a2de43ea86dd199e3ac44048e3513d630e46e88dd90306268472086fb1cc2196c6088edb06ee106420d8e29102e074425a8a7287ab044c458879f0942127c4ed834f02f221a40fc854b18322b8a1e9c0430f361e7c1cc81310e3a110432842bf853200dc2c5427b8c5e186a05ac89f0c2227ac458839b1012148c4f086dd199e3bbc3cf83990942127c78e8eb107a627ac458839b1012148c4f08eef0942127c78e84cf147e184c763839b07321e7c5bc8a690cb20f5441c8809069e12c425682df019a213442d8a4306822acc1b18369153a2a6c3ab88a110362fa40b2827b016a0afc56643d59c3e227c36986dd199e335c5c883cb1976175c5c1825f0cc227ac3ea87c3127218447588809099e38d42f18ab3189a2a742ec86090bfa398463085bb18721b4c66b889f172224e465d85d71706180c2f186e10a8e06a41f98e610f3e0e641cd81650bd22f1c5cd809700860d8c1b48de51a3a17ec0a68d070de20f542e881f303e2149c5ff8ddb0cda2a322ddcdd10cb637942fd884d10b628342a68781108a156c2dd889d01c2251c6a4832887a72af4710834f0962341c1e982f11ba10f4e61c86d30bc6335c5c889390dc22e1c3748d110a5a38d45598c4d0bfa3984531834118c237941b1836907a628242fd854d0de21414763852703521bd42328a791c82395c5418a3301b6147a178ca43068230dc13e8077181a0bc417340db96be036c336465b8f8611ec47a87bf123223ca15fc411057d19465e787168c77156441c86dd02f118e633888d68c2722c457b852309420e6c2ba8b63130e2de2302c3990ce22e6a2f7c5ef0b9e2aca2f7c0110ef219ca2b3c5670e161cca2dbc6b515bd16ae2ac81150daa05f22c6c5051021161e18c854a8a0325142db8790801f26b4007836a82d71564366818d0a95058e0b1816b0f61014e68f805286ef2134431837689030b8c30881a8878731345f98d0717010b8e5c182e2868f09cc27a834682f72af41a5817a864711441e1856106460ba20f3c1e709b911b6730832885971de4165863b0b56163432e848488af1f5422b4465909a218c2f744639a0e2e1a1bbcdfb08c50c164b88eb085c7347c69385f913090a5e11584b30ac106d655e835d00ee11320c1cdd905f504e62a9813882f72af411584b308e21584191405397060a5a011cd271702014a008c6db0ab22acc3cd8ab9026200440bd89ac80231de455981310022388444f89eb0f36347c55c8c4d0f461b6c66783cd0ab2044c5f38533099605dc5a58de503122e940d7854d0aa620242fd81e9158615dc2808585197635242fa8d07133a20d45f986f11702055410485270d36376c011401186ee2acc5a286050ca2060c3cd860f0c26004455f86db079a156418284f5135a1ad427884ed0a6606d41714377921a164c55987a30c76206a199c04317f90c16561881d0b0e22541b542e3860a14ca011c6db157e004455986a3199e313465d8bf30f362ae438c8cd7144208241e685590262041c5018d4917321ad40cc84f51dde13c427686130c0a39847638113004614cc6f281890a9a37b45af81b5060a2af4710834b0e3e0bec1718471091a3ac478e8a5f0f050c160c3818b1572044c26a87790b260ccc1898715047e0c14332813886672ae426a83150902028416441b5830e2ae408984d509e213b419b836306662a6c46581b515721e1c0f3894e836b1c5411f864b0aa2125c232871682f70f3426540ad89b218e2011c11308ea05e2008cab30f36347c62686db199e1c6466b8a2100222af455c83771a0e34446938a031c420f342ac854d12123ac409886a30bea352465d8b9917e608243758527004626b405640239a3e227c55c8d0717023c745618e611d8e132c0118be70a663bbc6e88de503122d7c02940ad957e00340978ac313ee02dc05180a5015a30ec2b3836306d2275459e8ae3096212b40c0817b036a) (ReplayFast.packedGroup 6 0x2f8c4ab84b90856039c3528019102e209a04fcdd11bb2060c7208e571506170c23c88c9071e11a44e989cd008e09ec6f284b90f5e3ac46f68d1d14662e2c76988210e1229bc75d8ecf1dd2027c2ac87af157a0d3c2678a4909220bc40c4803d0b5605f417a810f016a1d8440a8259087a1104151409f9e3a30944a68d0708563b8c35288a5013e29ca23cce611506170c4f58abf157a0d3c626852d1c42133c71a8ccf1d8e227c61c85591dde0f544108a6f16b2149478e8c2d1da6124449e8ba50e122f8c4ab814709721ebc21580e71a3a1a9400c8a73102e3524609444183ea23521f6c9091c3d057608a8aa30b55030655f855f08d20e3c26783551766111c25583b7078e09dc5128331021e05743d280c106922a6a1eac5fb17160ddc6f68ba11bca0abc1e8c3f915c90f0671a8e410df63c747638b8d1c521af409e8e3d16b20f1c1e08e530662062432643cb89162e245e0885b13210ed655f83510086133c0e381a7034a070c4d881a3186e060423c8217048a1c5405386910d260d0638e80c68603292427f831a85eb1d0c1f642f192ae039a116cc610efe2a54300822d0ec10b1e6678dd118262f6c7148e3d1ca629bc612842b0d4a341c5ec418f831e1ccc39a8298857f1dfc4a34293957e1814458425f8e2e1e7c4ed425580fe1c52120c6af156507fe61c85d717021fd20b0ceef1c421a8c3568cbb199e2f640b08e2b0d4a1cb4212842b17c9068e55f8397073218e20cec46901570e3c055414790ae218c4f041458bae2e0a007c00f157d04e6221812f08d2152c39e8715028a051c5d3409f952a174202ec7710f261cfc341402b83460672007c00f0056017404f8ab906fe15e455988930d81027e04f805d14b6003c2c7865901662aca04fc39b127a22c202ec02b1572134455e81ff00562ae4268809f0226003c2ac8139071e0e5c1cc879f035e1b7431d83cd1566154c35a824109fe0172120cab909a22af404f81af10720f520ffc37f0e2504e640484d1013e1a9c08989eb0d1a183423b8ab30a9a154c35a80db853627a427f858107fa02d64818760813f0e6c49e868c8057003c015837f013e22c449e8a80813f00ac1bf800f157a2c644b2893d1402226c44c836a8057003c01584cf116228fc1cd809f0b1e196455980b38cca04e204fc559001e00ac4f588b10736202429189e110721b7455e84cf094a12b4258879f0732127c35a8ab302620d3c3cd85ad00ba23645dd8a7f0ced01763f6836b153a0abc3db871d057d00ae53b893d1402226c44c836a801f27ac2678809147e00ac1bf847f176e2bdc1db8abd127a122c1968477001e133c57b893d13d611dc5db8abd091611fc1db837f02e60ffc12580b3177d003e55c8ab30be20f444cd8989133e130c4f3800f0b021212015c4cf147e20244f580b5127a00ac3ea848b0c32219c196858f16622624142809f016a24f401587d513d62cc4245880901b602d449e802b0faa18642678a3f065a26244f58b3110ce122c4048477071e2acc3cd8bc10aa615344c8829b04961f7451c83f50fd2017415140db93c2066442d899117822aca04fcab91566027c4f0819904be0a4c42d86e51322206454e870d0e4216e42a684e9150902ce55e8bc11565027e089893d101227ac23b8559071e04bc52086ad0a9a152c0c48b3880bb04542d08520805702d449e880913d611dc2678559157a0d3c02e8abd069e02d449e880913d611dc75884cf147e38d436985e30ab2227c04f8611157a14b471080b51d6238d4369848f1a0e0cbc01580a7044e2c244458bc50ef604c45598c4d1a9232ec17c85f5199e175c5c3820917321bac29386f503fe398453c8e6113d602d449e880913c23bbc2ac847713ae333c44f8abd069e14b47108eb1099e28fc71a8c390bf615344d68863141a3b1c6f28bff17de390472b8a8314663b4c38482410206376c1bb854114de2f9421586a514e6209c68e85f10a962a2431c818916721782015cabd016a24f44f584cf147e2acc01580430a9a1a8c09885e902ca0d8c1b48ae313fa27ec102402b9ba230e436985e3157a341c19786e1096202d444f86110a5a388449e880913d611dc7588e350ab22acc626879b1cc2298c1a08de506c60da42fd85570a9a036c5718ccf19ae2e445c38d110dd21bc429386f514f200ac77789e10d4626b40988cbb1d8e12e42a585ab0bae1c1468e8505170206a43a884651bb239041bb83b514e617446308a950c020f7a04fc4a918a6255c3cf8a53058e3bbc35186b5199e04c465d82f9156631344eb85d712721e6c5c186e10c06398453189ad10b63b1c04f8a9d0c1227145178bbb0166062412a409f9bca2af41a785fb0f3630e466785d70f3e227c308852d1c4215641e9871d1ba2264c374895b0de20e2c6838527152a141437a83ef175606a453c8dd903060ddc72085410d7a10c45378a331da61c245f2842b0d4a29cc6a4869a80bb2ae40898ab300ba044c49e880913d611dc267855918a604bc356809f096212b42a5817703161c7c0fc873d0ae20d8c11f85c106010176047813102f2275c2a581f9031226b41788189091e2b8c462836300ba1d9a178c95704ab1c5405f896284831dfc1208a95044726d43b041ff956604c4113875d014e222c247834f127a20244f58477099e28fc2ac8b330a9a088c087866b02fa))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc37885270dea08545ff8bef1c82395c5ac882106ee376c1e18d490d3508566a48bfa83bb225444b836a83a31d6c36b41c7958629d429c413982722ae20c0cdd117b617944d24159904e1a92028cabd15362b8c38a807b06560b92007c00f119226b4028400f80a2003c2ac8181034e069455f8ab30a9a154c2ab89ad0e160cec0e389ad04f61c9400081a5034e159c614870b13d62c0c49a836906c607444d6812f126a0d542238215087e11740ac848b09c621c20accb3d098a05641e38a9b0e6e00f41988107053e0ae429841d191f62de422b89af0bb215fc245845f0d0d071e55e81a5135a09ec0d3856718521c94385812f11a6071c4d68046838f1ef415c871508d2152a0acc355098a0f1c3fb8a9b03e205620c0c051141224d455c8181157a2afc4d6880915661534599879b03261d8c2cc874f071e1974460850109b6146c54f418180a2282449a8181157e01440ce89ac830327ac40487d500562acc59981930ec61d3c4f3413996be251c0c485ab05e9039e76d8edd0c3e251c4dd862e816711541af409f957e0d4404f4051957e227c00786d30bc615640cc86cf0d461ad40988ccf05f232ec61885d712722e0c370860318660fcc3758ab30a9a01440598abd1c420d3c29381d11ba237644d08139001e1a8c36782f90da624e444f8cbb199e175c5c18603186630c435a8ab300a202cc71081d11ba2060c2f186e107e61bac2938dd903321ad41808f1d0f3602cc55e8b330a9a04c43678e61157e3b1c2ac89091d62077415f81c70386039c0c08eef03122d7c2e342bf957a24247588f1d101227ac73082bf0b4a23643f6858106d50afe4a385c71dde23244e989cd0abe1f842ba82be82732ae468f8b03034e06940898d491a0e04e40898b03101227ac24e8a49092224f430684770be2152c06d83bb031215842b441399e3a146c1da8eef071e11a43ce8b3d04c219d425884ad02710ed62fd8abd1c42398429681dd15ca31347148de503fe202a16dc87d138d0afe32f876083bb17ec5c583d51bda23246f241d1801e1ad4559805101662afc55e834f03ba2afc35a8ab300a202cc683800f0d4630c436986cf05f224e444f8cbb199e175c5c186030bc61b8461983f30dd638842938abd069e04c40cc85590c220c040e88ddb05f617ec78e8abf157a3524683819d1dde38842a68ccf1cc23b1c44f8c390ab214b45e3890907aa1bdc6268de51d6238a42e38e4318563b6c76e88a516be2d6420d8a95031219042998827038634720eecab9034e06944d881a30e6a30da0e8cd491872333c2eb8abf0d362e0468e81a7034a070c4d881a3186e041c10b8c4d02bb205c081409f834e06944d881a302b90146559800f0d4630c436986cf05f224e444f8cbb199e175c5c186030bc61b8461983f30dd6398455f8ec70ab238d40288ab91a3e069c0d28d4915ca341c0738eef03a215640078abf00a22ae407386a30d9e0be43698939113e32ec66785d71706180c6198c31034e06945728de517fe347c6838b811a922acc2a685e30dc20fcc37581310d6a39842fd8c1b013e227c65d8d07034e06945728d4902262afc2678c311cc20d440ce89b1034630dc7778c4d0e6a211c0ff8e1f174a376c20e82fb0781027e6e88b2f1c6a0be43698939113e32ec66785d71706180c6198c311bca2ffc2fd869f1c821af42f186e107e61bac60d86fb1a0e3524777809f101227ac08981a5099e156424e8b89174a216c4268a890c76152c13086e50fae206c3d283cd0e2a2a7402283610e3a278a04fcf1d16b2173404f8a7283a32af4710852d0a4e1bd462681ff1bb6107417d88211c8229bc6158a8316b2170c2928c2d1da61c245f1842b0d4a29cc4d8815d8e6a30da073c27b16b61c9204fcc4d03fd014671a8ab30a9a003c3518c3118721b4c36782f91272227c65d8ccf0bae2e0c30185e30dc230cc1f986eb0262398455f8ec70ab218443cd809f1c6a2acc2a6800f0d4630c436986cf05f224e444f8cbb199e175c5c186030bc61b8461983f30dd604c47308ec70ab20144559879b0c222afc71a854d001e1a8c6188c390da61b3c17c8939113e32ec66785d71706180c2f186e118660fcc37581310d6a06647308ec70ab206745e38eef1a9237946268bff076a34742fd8c1b07963c746838b810d36376c6f6841d134a390407386fb0d7a387c5ac89090b9a3ac441382bf03b9039e71a8e410df6010c2678cbb1d8e227c61c8e29171a0744229813f161a341c41340519ba217ec6ec89a10af6039c40489eb14b61e6c267854d0d6a1b3c0cc8abf0ab2122c49e83cb178211dc464899106d61ebc12587dd00a223e41c482a3022a0bd2073cf1d01ce071c0d381a503862b940c084cb03123bbc1ea8b5f0d3e30441e083ed1d61039e3ea880913d6296c3cd84cf0a9a04c435180e711920e3c23489d3139a03045bc87c304b20a8c15c815d05e9039e78e85fb0f36133c71a854d1cc23bbc1ea869f0782387c4848eb1049a3b6c4a38b5f05ea06242d5808907b20b6c253409f957a388429685270dea31344f588090bf6027c2ac800f1d8e1e6c2fd8abf157a0d3c626852d1c4218442678e351872333c2eb8e61113e06745e383b51dde341c6a48de51a3a2ffc5c08bef0d3639046ed841d1cae20845418a6f16b2170c2928f1d185a3b4c2488ba50e12) (q (ReplayFast.packedGroup 6 0x1adc35a893d1566257404e80ad06d615ac372885b0db10276559800701021adc35a809d15721534089893d15be12640988a4916f227ac5d287d5150e2ce427040ad8bb21c34307871c813b1adc35a893d12ba2acc5e088090db2216c5df4007956603ec2a9855709b2001c55f8abd069e228c2ac8131013a0e6c37e82dd12360abc38a8533079a1c745b388890f0a15a40948037102a06cc088409d826230e43698cbb017a24e444f8ab301f602b42ab8ccf0bae2e0c3018de50226001c55e852d1c42142c7638abf0ab23bbc71a809d03ea35242fa82091a0e2e643758bff0a4e09ec37a8e411cae03f40988315174a0edc1d484e081fb37442fd8dd91bda2e2c2a084310b861c140cc8d490aae333c2a78e610bfa29bc6308c4d0a4a040c76980fc8333347c6268e6103fe29bc114409d8aae136455e834f114615645b3809d0ad201dc404819903ba222411f891b0eda0e9c1d08374845329cc29286a51da610ac5f240fd94e62bac5f240fb95662ae43cd86110da632ec05e89390bee347455f8007157a0d3c2968e210a16178c370889f1d8e15647778e3502621ab466785d71706349c24083f3101203ec3698cbb017a24e42fb85e30dc21ab466785d7113e34745c18d2709020fcc35b813115662ae43cd8007157a14b47108abf0ab238d410a8d070dd62e0429386f5062a0cac1cd86fd05ba1c741578b29031d03ee6e8898f0a4e1bd40f68229127902765b38abd069e0c74287818501f6091c4eb81290a6603f42288473013908a60cc8dd1157a14b4710889f1dde38d42598f1b1a0e39845c087511bb2060c7208e5716b215045ed8d490d3507b66e88c391976333c2eb8e350e3a35241048d070bfa39846ec8183170231846268e410d360fa472b8bdb10461a945418a6f0856170c292870503d906665b388a30452240438a80fb0332275a195cabd09663c6c308834f114638847778e35090e398419581f5044e3524558869b1bb6107417d8541072339046158b588657114c1238889164e0e9c2aa431588a6091c55e822b043e0d3c170822912021f3c0658711016203dc5e84213847e101c1fb400795661ad435b895d17ba001c2ec86fd17be084c15f824b177d084e0038ab30d6e1ad44ae85d90ebe2a7437e8b450c122efc55c8a4b0a9a1f7431a82a304260f7a15fcaa10235001e52586b70d6a25744428bdd0aaa04c45598559000e2ae408982bf03ea1c7439d86470c1e1c54386808300be0b746018bbe857f24f4356800715722acc55f81310d6e1ad44ae8a4b110a2f7440481130ab22d041aa81dd062a2acc098800715722afc35b86b512ba292c4428bdd101207745a0835503ee07e415f43158a6605e40c38473057f044c3e385551112020c18a869506c62e9445c41dd8972061407d819996ee11da003ca4b0d6e1ad44ae888517ba04c455f8ab30f362f0438e836b05ba2f7c5b38a1506aa2994538880910fe1f2412585510812101420189dd06d20d8c54d8acd0f16212c3c280070b72210a065c21f06a2010c2298b290f4a032a0bacd070ba105ae0eb850281f30abc2c4829901f21daa095cd3502ea34ca040c1310013077455f800f001223242ac8ac3103a24f432784d9118e203447881990d6a1b644ae88390b0e2af2004c55903ba2afc559800f158602040048937057e155c599854d149206445308989133e0ca455e834f065611a4265816b0a960f344f5880903123144023835310ee21d43d5888302550cae4d68080825704ac31784b68653225444b836a81033b1c0ee8113001e39843698559157e2acc2ab8ccf19ae18cc49c854d1bca227c78d864f1c6a0cac55e8e21069e14b4194826d08d237442a58d490f8217d42fd818919761bc45af85d70a4e2e0c37a860317322c1c5f78e411cae2a0c2e1870501023ac45198ed31dce25347718ecf1d7629bc4108b8b1bda08246ec432986562af42968abf069e3884007864f1c6a2b0c76381dd09b2044c73086d30ab22acc2ab8ccf19ae18cc49c854d1bca227c78d85e31dde1a8c65d85d717060ca4369855903ba2afc5598557199e335c3198939113e003c56186a31976175c5c186031dde0cac55e852d1c42193c71a8ec71cc215346f28f1b054e0e447588d4917322e942fd854b0de206242938b5f0dea29e428f8a331506395c7208bef04122ffa194cdd1174a17ec25c854b031235240f48b5f06523ac4451890107522312040c8a301010e4655e834f09b2044c3ff88a3174a152c5798189118a0ea421d432b801e2b0c15f8895112e0daa15fc00f103909ee2fd8bee83bb077400788c910ae2b0c49e88630db108b606c871483bb07747308ab30aae333c2a68de5157e2ae43cd800f1586292478d8559103a307449e864f08d2275c09c822d112a225c1b5422d989a09b46e885fb13d61f0471a8abd0a5a388436985e31a3a2ae430886e319ae18cc49c85f70dd21bc429386f51d8e227c3cd8cbb0bae2e0c69381a9160e2fbc7208e571506170c38280471572184468e8c391d6228cc7698ee7129a3b8c7678ebb14de20845c58ded1bb21d44116860684db112c136892f072223720eece611566379455c800f1586292478d8eef0d46207460e864f03ba17ec5c48e35157a14b471086d30aae333c66b8633127217dc2f18d1d15721844371889f1976175c5c18d270352) (ReplayFast.packedGroup 6 0x17dc5cc87e30bae2e0c5fd86eb0a4e1bd46f28bff04f6390472b83f1150628cc76987091572184468e8b810d36376c20e854114de3aec5f28ecf08563ba435286c7104e14bc533877f079e2d1c5bf41518da632ec05e89390bee35245cc889f01c22af42968e211d8e379455c86111a3a3bbc71a850b02a237442fd86ad160e093c6678bef0dea175c7208b831cae2fec6ec8ded1716150421885c30e0a341c7308b8114de1a6c11441599dde39845ac415181c22af455c8abf069e1b4c65d80bd127217dc6a48b990fc6227c2968e211bca184468e8eef1c6a114c10f822b1a0e34443568bfb199e1bac5ff827b0bae149c7208b810dea395c34d8ddb083a15040988e61048e0cac5ac8901062a1f3c78d80490a7a0a62070c0e10d45050e0ba8a7282771ad435b836b15be25740a1837f17a9045e44b8bc081c304c46a48ab3157e292c55c81171d6224f460288ab199e20244338ba513d61f5430c858f0d6a1adc330895d15be2f044878bbf06d6092c129800117f203843498691019a1e943cf8a0481c32acc7308e351bca30e43698cbb017a24e42fb8b99113e175c5c18bfb17fe1f8c37585fb1836313455c8d1d1826376c6f6841d134a390437c8a79171224f435b86b512ba2f045df885910922b7c404878b0faa292c1968a7114ca22ac55f879b1d8e18440038eef01c22e2442c824b1cc217ec626893d113e32ec6f28eef008605441b4836302760f9c0ac8ad10f3e15420acc043127a0f9c0a78ad102ca12642a841518f1a021c30a80a70bd219e424c827f16d2054a070c81b14e6241c48585b917ee1d145a385a1040218b4070413b98723b1c0f881f31a0e19b44138bf6823b1ad45a1411795722acc55f8a4b127a22ac4048ba513d61f5435a86b715be257409f837f17822efc1b5824b000215441fa840b077a0ec408789e706621e944878715013b1a4434980cc811f2024524893d011e2e9445585c51121024e6ed8ded13c901be730824c800f2acc00380110ef2173c339404184760a7a003c007135900ae0818a72800f1a8c003893d149222ac7588c390da632ec05e8939113e3b1c55f8ab30ab23bbc71a86b502621ab466785d71706180c04e8abd1c4214b402081f51a9217d4683820917321bac29386f50056027455e852d1c6a38843698cbb017a24e444f86ad199e175c5c18603008235245cc85f504121bac29386f51a0e07d455f8131000e24f452488ab01023ac47638ab30ab2153403780931cc229e45d2852d0d5a04c471a854b03120c645af8de50bf61c145ff8bef023901be61c86d3017a24e466785d71706180c6a48b99157a14b47108eef1c6a2ae468e86110ea6089c5c085fd1cc22ac434d8c61189a29e46f28ddb083a0bec2a08e4114de30ac5418a331da61c240378be48057374440489eb0db22e946ec818311c2275c54a802b0a96062418c8c4d020639842a6837714e62d7c4df402b93d638d43698cbb017a24e444f8ccf0bae2e0c3018d49173217d410486eb0a4e1bd40fa8ab31dde2ae468e86110f361d4c0f68a9d02721f2c0154093822607cc0f881f5157a0d3c24684f112ae03ec230811705ca16fc4ad8077016220a45e8406f885617ec0ac4041957e027455e834f0a5a38843698cbb017a24e444f86ad199e175c5c186030262001c49e8a491156020475885e30dc23b1c55985591c6a01bc116806f157e027455e852d1c421b4c65d80bd1272227c3568ccf0bae2e0c3018131000e24f452488ab01023ac47638ab30ab238d4153854d05ba126440e80e51cc207740218abd069e1ab4098879b0e621ca402082e310720fac04985d9039e010c55e834f0f36010409d846107d614ec0a88abd069e010c06c81850e2a23b40028337071606620a8c151023e05da049c36b046a06b44bc89f312de024c50b89d085c7152c56d813b1426029c59541dd85c627ac5d285fb028e152c6f281890de208245af852703b90b76021806f157e027455e834f0d5a04c449e8a49115602042ac8ba5022108b66e888090db22e94374854b13ae062418c8d491bca15342fd8b99160e1bc45af84651836390437a8e5707e21c14056848d09320bc20eecbff04f61bd47208a791cae1c140564199955a14620bbc533039a07dc578413b8a962b6c29d8a13045901060c480410a66152c0e6844f023e07dc1f58af0823b2004056411182262af42a589d702ee1384130818905e207e40808715023a2e9c54d40fd9716093207dcabd0a962bcc21d406f957e027455e834f0a5a38843698cbb017a24e444f86ad199e175c5c186030262001c49e80811d62178c3708ec7156638d455c8d1d0f36349c24083f301f61b4c65d80bd1272227c3568ccf0bae2e0c30185e30dc23474693848107e62acc55c879b013a2af42968e210262001c49e8a49115602047588ec7157e156471a82150dd6153429386f513d62e940a381391bca2ffc13d8e411cae0fc438280ad091a12644eb8abd069e0bc40c483e7008205f403782830f9e063a07dcdd110121b645d2898f0a4e1bd42a6846501f604e472084991cae04ec05640fb82621ab42ac8ba513ae27ac5598ab90f362af42968e210d6e1ad449e8a4911563ac47638e350a9a119409c8e411cae0fc438280ad091a0bc40c483e70b56198417a88f715ba2cb2056ceef1e362b847308a34813b))) (q (q (ReplayFast.packedGroup 6 0x2a7c2b886610245033e17c8ccf1976175c44f89b312722e0c3018d070a0a120402182a71bca38d438a803f13f627f40678edb1a9208246268c2f058a1bac5ff8d1f0a4e09340ff8092812f2e9408d8455089e27cc49e8a4902621ab402f8abf069600bc26c811307fa0c3404b8083162201ec34a80d501ae0da4566841102022d74175409780be00bc089811b089e1ab40988455061a136413083fd13e60be46678cbb0bae227c4d989391706180c68385050902042c49e8a4900860a9c35b86b5157e2acc6f28eef18121c541e681f703f2152c10486eb17fe04d473080970132106c38e897b0f962a7204bcd49189a341c61c8ccf0696227c2968e350bf6205c14f8c1b020600a402486f51bb61074066856f0a321a7c03b873b029239040928a9d1cae198c4378096826b0d2c1408b5d08222b5c1b1802906f5046e404810b000e00bc02f8abf149224f45d2804302622d4c356834b09b2044c1fe8261007e020c1878b1113c61a5406b81f30c420da420887b30ed100fe021871502a6152c552809512b60a7c014803e8217017c09886b70d6a2afc1a5802f09b2044c49e809b02162e941fe410b88a6091c1bf83a907562b7c38889008137114c123822b06960ef41db87110ff6190a04bc5411e362d6202fc6a3157a017c44a889706d5017e559805f005e026c0438083157a1c3449e8a4b005e13640898007023a092c04b8b450c322e945d083f710b214dc3e24097927a2af438686b50ad6075c1b587cd14960cb43908135005e2afc40e8721127a1c3435a856b03ae0dac3e681310d5a292c19680070086025c0fa877b0eba25e414a8614812f1cec08584990732025c5cd406b86a201aa085c4d902262b5408d409b82162af402f881d149624f401784d902261ad40ac836b023a15ac3b7824b05fe219c5d28b9505460fd41fb8003093a026a035c399012e01aa09ac8670c322e844f5813504ad056655e8ab300be292c49e832d0bb21c340e287210c3220243c58b890f7204d61428a0d0b7104b63e287150eaa25f2085c02f157a2acc02f8a4b127a0cb426c8113022e04c4602811d025a092c04181cb0c322e94085412d957a292c02f893d065a29c4017873114ca2acc08b879b000e1ad41b5811d0ad61dbc3c681d70c421ea430a875f10ce14dc4f582a30dda0dba085cafd02d9017e55e8ab300be021c085848a80bf2af402f8895112e0daa085c70d021625541b5410b97ba00bc5a082bf04962efa084c3bd0299017e09a8ab3127a00bc26c8113157a2f743e3891b157e001c5a0835500be0da41b18109025a00dc15f824b05da05943c281f105561fbc2f84109957e042c1aa81130e4a11bc0fb81590fde05bc270405f957a2afc5a0802f14960cb426c811317ba1f1c3c6810900be2efa0b2c715030e2a6c3f787f703cd042e12282be80bf00dc0968695157a2f7448d84d90226176438681c5132a05940fa86890e76042c02f829f16d2012429941658f0a1c54190859c82130e3426c82fd048a1e9434a8355157a292c4cb872508de07dc0fc8317021104d65598abd022e04d444a836a826b045c3cd8abf149600bc0038bdd026a045c0a84135865a2d0439881650c420da41b18615026a05640968869010a029c1c687290e4a0a64266875e82cb00bc5a0838d17ba246c08b8165010606fc38a8129053e02143568135053221a402481cc82cb045c525832d0f1a2efa0accabf06aa136408987c70d5a046c2f8840502772a6c3cc413580020daa084ca930ccd00be3518ab9005e182c559402f805e26b2070c10907ed022e1bf85f2805f022c1248ab9000e3bbc6a4802f1d62292449e88ab157e0d9c49388f505fa021c0708abd069e0c2c38f8ab3189a1e6c6028ccf026a16f409d80a7044e2f1430a877b10a624740b5413b869e0d9c23a834305422e24098886102fa275c3d4810f053e037c2d78836826b398455e852d1c6a388465d89b3187202f449c85f717321f8c44f85d717062fec37585270dea29e412484751d8e347455c83f91262126456984fd102e1d0c6098b471bb61c1417d8e411cae2a0c5198ed31dce1b1c29783cf16fa1b147718ecf1d7629bc2a08bdb024f08744b040e19572022c5598117127a122c5c4885d177d00e649e8b41112a225c1b5402f9572022c12480e1157e2acc1a7802f1146049c01c8f1b1c4214b465d89b3017a24e42fb8d4917321f8c44f8e350d5a333c26085d71ba22e0c4c78bfb0a4e1bd40458e210a5a352444f8ab90c22347471a84c11ba2060c6ec8e411cae05642a08bdb0d36341c5c041278f3611d4053849302621c741c1810f16ce209201cc38104ea0d9c124847507f20dfc1aa84cf012217cc249829911ea0bf42018055026a13c45db402f9566038455f834f01160d9c1248ab91496045c0a8832d0d5a22ac4758a99124e0c2c18482d70212043c14f8493126200bc066813103e207cc01c813b024e1fba070cab9157a0384559811702a22d0444a836a82a325541b540e181162af455f83671496092423a8ab909160dfc26780910be623d417e89dd06b6021c001811510122acc3cd880509fa28b45328a710e7e1fa43c585b90a51022e4d68ab901c22acc3cd808a81c31a8c49e80e1187232ec6a4889f02a230146678eb11d8e3bbc6268e610bf6341c55e852d1c6a388436980bd1272) (ReplayFast.packedGroup 6 0xc41fb824504962e5c506880903ae3ac41a7873b0e421c743bd806f014a00dc064815712b61984009897d136e2dcc1478ace80df0a7c65d86ad199e175c7778e3500e2120c10481b31bb2097c6f68f1b171601ba046c17f15fa1c5438f818b011e001411f8a13017e0064067862106d20d8c1fb80870eba0b0c06a84190f52256c30c82c909f630fc1b78ae3051a0392038c34f0296023421e4031972e00bc6a481f903ee24f45248eb1197626cc2f1852d09b23bbc71a83dd15ae025420a8ad101fe18642b887d91c4207cc08f812102ae1f3c01b87171e3611b2014cb97079a2e9449e8a491d6204c435a802f09b2044c7638e35108e0ff456b809515a218643e58e2106d62a745f782af0e3a39040ab8e57006e0fc414c87050cc602b200bc05f0a5a38d401685fb1bca32ec4d985e3187202f449c86e11ba2227c3568ccf0bae2e0c30186e90de200bc6a48b99160e306c37a8c4d17122834404893d03ae27ac5248eb102621ad455f8ab31d8e001c00b8049102e29146ec8ded171626947208e5707e200c40388029000607e40fb834f09b20f7407f80b501ea029c54e80d10f9607cc4bd84170ae103d601483cd0e761c8438e81fd0ef61df4554891d0f3e198456780e5050a25f2038cedb0e0a02b424e825e8063017c2968e35005a17ec6f28cbb1366178c61c80bd12721b846e8889f0d5a333c2eb8b830c061ba4378802f1a922e645838c1b0dea3ac46268017102e29146ec8ded171626947208e5707e200a45d28113026200c40018b89141a202449e81d713d6292435a8abf069e2acc26c8ec7000e211c26383fd049602d40b8894b1cc22a0c5198ed30e1201c4053875f153a033443f8d0712b605843158d1e80e301241e6834f0e761c8438e81fd0ef62aa421e891d00e22c8c2f0401989b2006400f823f142622441fb862115a21dcc3e58a9c81430f3452484d902261c542a583310cc225f447b82af0bb21cec38e89fb004e00dc14f8ad701ea2fac1fb4099805e044c26c8131174a084c38a805906620e944564059875622ba016c6a300be32ec4d9889f156614b401784d9022637947778e350d5a333c17c8939005a1de42e7873b01322c7c041830f189a2fcc7308b831a92182c2fa86031a0e08245cc8d1f03b20164050894f17021bac5ff8a5516f61a6c71084910126149c13d8f1b0a821bd41c840eb8cc60a6206bc9c9139e219206ac2eb05ce2b8c56f40cf89b2044c0bf8afd0b8a061c38a823f07ee035c4764099956600b42e7802f0ef21cec09886ad00be2afc26c8113000e0264559802d026200bc08984d90d5a173c3bc873b00d62e9204cca49127a2e942e78779069605fc57e871f0e2a001411f8a13044a0fdc5fa808705a62b4441688330f4624543ea8b3b0e9a1112035c21317d900b665d89b30d5a0be449c8ccf02621adc35a805f157e0d2c44f852d005e13640898ec7000e38d461c82a70086175c5c1860302163ac449e806b014a029c6268d49173200b45338083061e2b9c03d8a450d2a0914375862106d20d8c3d28e610132033c33187250f5a052406c40cf95be0a0c17340998f4a379465d89b30d5a0be449c889f199e30e42eb8b830c062e646268a67148a2ffc053813102262d4c68381031bb610742bd8ded134a1bd47208a791cae2a0c5198ed30e1202640fa81f3044e2524336856d015902660a680d900e20c1a016c06b157e042c49e8a4900be00bc00380cf13e6113c22a8ba5014e04c4356834b09b2044c186802d0f3e207404c81870e2a08fc1fb80d70605026605380430d5a05fc1e6871d0866293c11a808d06d61e94489824501a900b602184d902260ff41308c090e2a0f340fb81f90a961c745278099025a198414f81fd12fa00a4016862106f6104206bc41306d215c206ac6210605033e035804302621ab402f8abf005e2e9404bc34b09b2044c04b871f0e2a08fc11280eb06060cd4145409782fe27ec4a4406b821624f47588cbb13661ab417c8939113e333c61c85d71706180c02182a702621adc35a805f157e0d2c01784d9022637947778d070a0a120404b80cf089e11545d2830d00d6299c58f808316222b9c3d08695189a035406b83dd06d22eac1f7866d159a352434d86eb17fe13746ed841d091e39842bd8ded134a3c6c56f882b094501ae017805f157e033c22a84d9022601ac0c48185030e1c54448823f06d2046a035c05f005e044c06786ad0262115404b82f9199e32ec61c85d7113e26cc49c8b830c06341c2828481021624f475882a70d6e1ad455f852d1d8e37947778e3502fe352410481f703f231343758bff1cc201ac78d8adf1c42149c13d86f51c8229e472b8a8316b228cc2a08ed301261c2408180ad01c619b208dc3630c960fda067c0970d5a0be46678cbb1872175c44f89b312722e0c301805f1a0e1414240810b127a3ac402182a702622afc1a5852d1d8e37940178e3516a6033c5338b1f01060c3c58889e30d2a313406b81f306d20fbc5d5866d1a921bac5ff869b1bb610742bd8ded134a1bd47208e5707e21c1403580ac819f2e94021813116a6025c085893d14923ac435b86ad0d6a017c55f8ab3005e13640898eef019e017c085893d008604c43ec82250e2a27f444340cf9cc201ac78d80e515be38840678019003e08fc61f83f711da05b4209840d06d2)) (q (ReplayFast.packedGroup 6 0x390437c8ccf0a2e347c26a813f157a243444f8f1d1dde31345f98e61170208246ec88031c521af471e8b590faa0b343b28873167e29ca02fc1b9025101064d68e61000e2b0c00d8ab309aa04fc014889f189a38d470f8de50bf635246e88cbb1366178c61c80bd12721b8428486f10a4e118c5cc8b0717de390437c8d07157a3c747778c311bb237b45c58e290d7a38f45ac8e530eca30147248e4b14e6333c47f863d020500a601489ac80772af4021835d018900a622980071586006c1c684d506fe2acc55f821f00521de42e78041069608ac28989b10e4a19cc01d80110516202443d87690c421652020ce1f197631340cb800700362afc6838d11156600a428b8d1f1a4e26cc49c8d490dbe2b0c2318b99043e13541bf81130f8e114c1c6889f1bca3c747778e3506a20d5402180731cc218e42ca84f106c61ab40f08ccf0d2e2fcc375801d1702149c720869b0df2024c71486bd1c7a2d647298e49063e0bbc0f881088053001c561801b071a2afc10f87a500e6010c1aa835109aa0dfc08987c7027e18e42ca84f106c600a40f887f7188a1fbc26b82ef0e4a137409880330f42078a01cca9d0ea5006e4d681d300362ae428b8ab280633b6c76e861f168e26ec3a185910b4218fc31785c88053010c1a88ac3099e04fc229821f0196053443483c70e5e305a00dceef000e2ae468e861119761ab400d8029136602f449c85f7113e333c2eb8b831a4e06a46f28dd1160e178c37183f3035617ec60d8d491cc214b471a86f50bf6374405e889f0bae2e0c6938de51e3a1a5c6ec8ded171626947208e5716b2208c539869b1a0e2e02014c0070036341c65d89b3017a24e42fb8ab90c22347444f86ad199e175c5c18d270352178c37183f3042a1bac2968f1d1dde38d401c8007157e006c6838de5197626cc05e89390bee2ae43088d1d113e1ab466785d71706349c0d4821517fe178c37183f30dd614b478e8eef14b600a47308c4d1a9200c201cce21003a149c72086f51a92395c65d8ccf0bae227c5c08de51c6a1a6c04985411cc22d62018ceb11872333c2eb8de51c6a2e0434d8ddb012637b42bd89a50dea39042e985fb049a209c017cedb1dba299c3bf87c4805b37942fd8826805304c456184cf157204fc1bf822b08a612cc04d80cb01122acc1ff83d703ea1e6c12586610ce6194c2ec88a70239006e71a8e1f197626cc05e89390bee347444f86ad199e175c5c18d27157218442f186e303520fcc00d8dd10356149c2fd8de5160e2fbc72086f9157a001c7778e611a9217ec6e8889f1572184468e8de51e3a38d434b8dd91bda2e2c71486bd1c7a2d643b28a730d36341c5c0401b9cc232ec4d98c39017a24e42fb8d1d157218442f186e3113e1ab466785d71706349c0d483f3000e3c7477780291cc2010c70f8cbb136630e405e89390bee347455c86110bc61b8c44f86ad199e175c5c18d2703520fcc098800715862afc2678de51e3a3bbc09f845301962c346838c4d03ea0fbc375801d0a4e006a014cab3189a35247588e1f157a02f42eb8b831a4e3b1c6f28e350d2e1bac00e85271c822e3437c809314f2304c6308c5f14ce037c012c637172e1934188401d9bca2ffc13d401b9c6a390437c8e1f157a227c65d861108a6341c12385d1012638a435e8e3d16b2296c46a892a80332aac25d4013869e0c640c48185090e255c0204007935a004c017801909b2044c12484750c8a001c55f8367063224b4042801b07360a8447880250a95006e00d801d079a0e6c3b9885310c227ac4f0401d8d5a11d40bf81308037029c1a14019957a004c017811308ea136412483f70c8a2afc1b3827507b6021438b80388027004c4d64017984627ba00ac49510d618845d640138d462024559805f005e1364089800700261ab42e7878f026212ec00c805f10122acc0098abf005e173c25d877902621e3c3568113000e005415c8083061e2b9c34a824b0c420da4155862710ca099c436817f141a21d424284eb0bda0b0400b88ce802b00bc55980130262173c25d86ad00290066524893d13d62e945c4817f15fa1714506871f0032020c573869504961884165886c8033224438a8621000a08fc50983f7010e10643d48ae912f9005e03188e4802b044c26c806b1749004e02f8abf069e202401780070d6a1adc09880130572020c1878ae700f61a54125862106d20d8c155886d10ca035c24289c1002e01ec187801d003600541a784d90226228c4ae8adf0e722f741aa85f10c861f1c0b283ae802f139452489df05cd004e09886b70d5a1ad402f8abf069e2024559802f09b2044c0038099149224f45d28b8903ae2834046802d01322e944f5893d14923ac46f285fb197626cc2f180bd12721b846e8889f0d5a333c2eb8b830c061ba437881310d6e1ad402f8abf156614b401784d902263b1c0038eef1c6a0f346268d4917322c1c60d86f500321c54050854b002e2e5c14f81e5005200c41fb824b0026176454e8e6111ee21fc53c86611c42120c5f78d07041206f47208dd91a3e37b40ff8b8b01e5004e0178113005a02645d284d91bca3b1c02f8ab31ba217ec65d89b3017a24e455f86b50d6e04c444f86ad199e175c5c18007149224f45c483cd00321c544f580a10a96005c14f81e50a5a180c6a48b99160e38d42f186e10dd21bc460d86f50052) (ReplayFast.packedGroup 6 0x175c34d8d07170100c60038ac3135a133c00d824908ea2ae4559879b06fe022c54c83e10992045455f836711ea00c417e89dd010e14843a380750312100c27880dd007a019c0778acd03e22d9c0b3820a80eb22c402a83d080c71af40318e4080df38d437c86f51c8214b470f818280c71a7c0f789a48083021c4024031958613b4257813c80530244350401b80361a8a00fcac3013e0a4a00dc9ad00362af42968e351c42352400f8ab30d5a333c17c8517008217d465d89b314062e6437585270dea31345f98d1f00523ac47308abd0a5a38d4710801d1c82395c1f88ec7000e227c6f28f1d1dde2d6454185411466024c769870915c23b9c76d8edd137a10644a5869b1a0e2e0200dc029003e164c3bc8cbb136635246f2800715661ab428b8ccf05f217d45018b99006204c46f28d49197626cc00f80071586006c55f8ab30d5a0be428b8a031732227c6678c4d17e6014c5ff85f50dd63bbc78e80290226398468f80631a0e2e042fd8c1b121a164c3bc81690faa1adc4f588090b9e296c7588e35010a24342c9877902d21f544f58a5b1db63b742cf8b5f082e0624037845504fe01d44af8652810b0934049869b03d607a40c4806f089e115413f8075073615dc39a82af0ca6191c330804901d500c66e885fb101227ac48687d502d2263c5838c1b108a21cc0cf8e611bca37440208dd91bda32ec4d98a0317322c1c2fd8d1f1e3a3bbc0188e1f1c6a14b437a85fb113e32ec78e8eef1716269472085d314e6313434d8bf31a0e2e02018c9b314062e64583889f17de00c46f68dd90c92014a020c89f1976010203ac189022611dc543817f016e1cdc1b18bd680df296c19940639bca001c55985931d8e1de444f8f1d1dde387c00e8527171a024c486823302d2018c4048a5b033e21cc12d825116f2130c4e440638d36341c5c040319d8e2e342fd8b8a803f26b465d89b30bc630e405e89390dc200a4758889f1a9237940038f1d1dde38d47638ab300d62e641f980630a5a007c6e885fb131e2c1c60d86f51a0e1ab466785d7041237646f68b8b134a390472b83f100de00a400f86ad199e001c0318d070bf632ec44f8ab300d626cc2f180bd12721b846a48b9907e637444c78de5160e306c78e8eef1cc214b471a86f51d8e3134018406f9c42150471484311c7a28cc0378ed314e61c245708ee71db63b7445289bd17f231340814031987202f42eb8b831d6229e42fd8dd11bca38d42c68dd91bda2e2c4d28e410ba60094015401f80c614b465d889f0052001c03589b30bc602f449c86e11a922e641f98eb11e3a3bbc6838c4d1cc2022400f86ad199d007e6f28cbb113e00a4003801b156601ac4d985e3017a24e43708d4917320fcc78e8c4d0bf61bc43ea89eb1012296c7308d071a22010c77785d70b1a2ffc60d80310efe02146f68ddb03fe347c00f8c6113d620242ec85db0bfe17f42bb87c306d62fe42428074803f04c43cd8c6118be18dc52d871d0d6e023400f8005152a1fa432e87c30dde15da046ca6714b618f438a8bb502ae272412c8a228063018c2968e35000e3c746f2889f005231342fd8cbb187201ac4d985e3017a24e43708d4917320fcc3788d071a22175c2c68bff18361bd47308eb11dde040c6ed80931bda26941268e411db63b742e989bd0832252c0168d1f02623b7476d84170b3e001c561801b00522afc5598063069e296c0218031014e17642ed85770b1e1d7c1b586610c6a00043318b4700e630d42ca8ba309e213b41b18be08063001c561801b157e2acc3cd80630faa27ac0218bc50ea61c743bd803101060c3c5d18ae703aa02943cf8245066e08ba018ca5b00622d1c5cb89250b4216445438a0f0c3502260448ccf0d5902267108c39017a34447638de51c6a175c2c686eb003a149c72086f51cae29e45418b591466150476980930e12040c5708a670efe2d92042ceb11c6a299c3bf8b47058a03f2038c79b0e3a0f4c0c7406f803a390410640639a92018c0378ccf0d5901be65d80bd113e175c5c18d070b19018e6268029157a387c65d889f1872001c559806b1366178c05e89390dc235245cc83f31d8e3ac46f28f1d1dde38d4375801d0a4e390437c8e61171a29e404980251a0e018c08140259d62318462f8a6701be0092035c9b3017a24e43018c05199e0512020c053189a2fca014c9ad00d61de400380410a5a00a42fd8dd1197626cc6a48de51e3a3bbc71a8ab30b9e1ab461886731a0e0be42fa8dd90f460cbc5c386f11bda2e645c58b07134a306c72086f51cae39844048e3516b2150452d87d513d61434165815480d701ac4d6405f9872227c65d810303fe205c02f8d1e80d701040038f1d003600a42fd8de51ba230c46ec8ded171614b471a8d49197626cc2f180bd12721b8428486f108c62e645838c1b0dea269472086bd1566341c44f806b000e3c7456180410036135401485fb1bca37444998c311bb237b45c5852d1c6a352465d89b30bc630e405e89390dc21424378846317322c1c60d86f5134a390435e8d07027e06e40948817189a39846a48eef1c6a2d644118c0514e62eac60a406b9a3e31347308eef1c6a2d644118a7303fe018e66786ac808326b471a8e1f1bca00a42fd8d491ba232ec4d985e3000e006c683832f0dc21424378852715862acc02086ad05f2118c5cc8b0717de)))) (q (q (ReplayFast.packedGroup 6 0x1c245378ebb1d9e3ba4683802f8bae17ec6f28dd117021a6c53986a508561aac77285e70a5e0f8c5be86b9005e0dca020c00d008227ac3ea800d14962acc55c811702a222ac35b860b0f360024003846909160e3c02e834700ae0daa02ec4e515f62cc410389910536092c00083f507fe045408782f50f4a02743e240418e1e0ca2001cabf000e003455c8ab3025e000c225804316a613cc2778041157a00240238c210b7a01bc135843709b601746f28eb11cc214b47108d49197626cc02689390bee2e643f18f1b1d8e227c3088d1d1c6a17ec35686f1199e149c2eb86f5170629e45fd801d1c82395c541819514de1504033809280df187c33682bd107e153c5e2877b0a0501764b0810f06b501060068ab31572045c0038c210d6e054456f86b48007001c0208abd189a14b471a8d49197626cc0068ab3009a1f8c49c85f7173237444c78e210a4e1bd47308ab90c1630e43cd8c211e360024763889f08d2347421b80471d6216f453c84db00ba24f44f58a49157e2ae4124836708ce23d44e584fd097a089c3a1870100062b7202ecde50bf61ab45838ccf17de175c7208b831cae2fec5418dd914661a7476985410e1229bc612819508563b6c76e88a50d4a106c54a8854808300345598ab9022e001c61081510d6e2b7c35a401584da2afa004c00d157229d4524819100822ae40068ab3000e01744648a49025e133c00489eb1012005202ecc21038d01060208007008d01060068173157100363518ac3000e003423480ab157d00c65198ec71da61c247298a6f0cfa10ac2fd8582801b2afc5618007025e02140188ab3008227ac089838f099e11a400689d518aa30a423e879d0cea20242248443119230ec310836906c6017449a8009141201bc49a800914122de44c584e680df139c55e898b148625ec3ec874a80bb04bc565874904960404468813a8083001c5d98abf15861e7458a4031810a37440038ac3071e133c65d89b30bc63c746a48e351572347430886e30a1202246f285fb10121bc40458eb113d62acc55f8e6118aa341c2ba8c31065e37642fb869d17322c1c60d803100de0fc45418a330082022c3ea8ac3099e001c1c78abf18aa15d455c8ab30f3602144f580891012145c007808f15862ae40448007025e202404589eb15662afc267838f18aa15d46268c311ba2352465d89b31a0e0cbc2fb8b990bf6178c68e86110dc614246f286f1160e306c0378eb11bb21a7401883f11cc22a0c519808d0faa064c02e8935121606da046cec71da61c2428b8c390faa227c78e8e3508521adc04685d901222afc1a78007025e029c41f85d9161e15dc1b48b5715c62b22048c5771c3e2d5c3e18661066206140c48923152a1ab4163408d800e1f5455c879b025e015404689d302b60bd45bc8a8716722d52046c4290faa1d4c4e98b570f861afc046408f8cea0cec22484430c42023c55f833b06c60da4310879b099e0d3c25682d505be26645668a970c2a07c406385a711fa20f4125836b11422972047c08f014e17642ed833d0aee0d842cb81b6811f1e6c30a81fd0b4e1f5435b8577139a2de43e184850b61010655e8e210a8214b453785171d76313461c800f1daa1c2400a8ec7184a3b3c2158ee90d4a1b4453985e70d363b8c1f28edb1dba229420d8a94802b064c49a8a0902c6121443580151346267c020408d890a1f5a045cac3000e04bc042808910122ae41c784cf08d224242238bb3157a2acc28b8abf0abe030400783c7076e064c5048331031a19a42428c4b103621ac1ab824b021e1002044c085000e2322042c007158613d455f40758ab2155c265406388920d7a004c5ef001101760c98ab90faa296c49a89eb11f62de450489f510f220bc4d4842d0fae24941b781b100b901563cd871c809b0e7c17c404b9e362b7c3588e2115d500964e986b70b6d001e35180068037318462f877f0c6e037c1a94007800e2b0c01284d500362afc1b389ad0c8a0fe423a8249022623d4493839716022c141fd8869009a03b438a86ad0a9500c671a806280530d9c13a8b04804b227c65d801b000e3c7456189ad07f2398403a8007158626b42678abf0036249c1b3824908ea0fe40128ab112c2098c3cf821700510096003801b135a00c452d8ac3157e0924267836705fa0fe44f587d500aa1ab40988cbb1366001c00d89ad006235245598ab90a2e30e405e87e3127217dc5cc8dd1131e00944d6801b000e2b0c55f84cf11ea13c449384ed06262ae455980310d6e32ec4d98d490a2e30e405e87e3127217dc5cc8dd1131e27ac13a8a5b06ce3984758824908ea0fe4763879b1a3a227c78e8eef1c6a14b41a7830b05a2233414c8595055e203453d8577189a333c0258b7917e62e0c5fd8dd9134215ec37a8a790e0a2b847738ed314662a0c72b8e410302304c3bf88170f8a0382012ce1f0a4e2b0c55f84cf11ea13c449384ed0626398475884751d8e1e6c3088d1d113e3c747778e35199e012c2eb8b8317f637640c1806f134212fc7208a790d360094626860680ab0f444988b61014601541a7868d0736196a03acabd024e35244d98ab9017a24e42fb8b99157a14b471085e30c2234743718eef1c6a374428486ad199e263c2eb852717061bd45fd8dd90306390472b8b590a822f6c34d8d071701012e55c8b47172e0bd402588c280cf) (q (ReplayFast.packedGroup 6 0x1f5a018c65d0cbe25d2017cab9188621f2007c5ef001d001e003840f102d00a672186fb157a30ac54185d51e3a3ac451987031a0e29bc5c08b9d0e59009e38b82430531009600183470c9d006e55c8d1d0c2227e200ccab909a2044c392842f01a6107c38b804f0185005e418886d0496236a009c1371585003648888828007000c3e04007902e10543ba40038d5a001c001801316b6005c1c98019001a001c00b8395112e22541b54019957a10dc21c8a42802f17d4003800300262afc0148de50bf61bc46678cbb13662acc02689391cc204bc44f8ec7022613642348d491c6a1d241308035003230e462685d71706180c5cc801b1e3600dc0068003006a07e40fb8013000e13643a48abf09de005c4f58025157a0d3c013830f00f62dc40174027804a2af42968e350bea001c0018013157e00a46f285fb0de2388429386f5199e32ec0068035003230e42eb82091a0e292400b8eb100363c6c6a489b3009a24e444f8b830c062e64626811308d2136413087491cc204bc38a8031004e3742018cabd0a5a38d47108de517fe09ec7208e57150629e465d8dd90d3a109c71483311c7a02540ae8030806f09b46e88b07183600dc0068003000e004c26c8acb0496207443f889706d500de55e8e21008e14b400a8eb10dea341c1048e4114f2376472b869d150615045198a6f1da63aec0ca87090d623b7421589bd0d4a00ae31e802a804b001c00d8024805f020c187869506c6104449e897a804f112c0218097007d006e001800d006a00641e684d90026001c565824b0e922afc0148a4908d230844f580ab1012003c013801b00962af41a7830f00f62dc404182b900ae0c3c3ca81d5090a00da013c0070006004c55f80290bf617d46f286f11a9232ec4d9800d1566013449c889f199e00d400c8c390bae2e0c3018b9908d202ac6e88b071836308409789eb189a07e40fb83cd0226136413087491cc229247638e350e2a009c0038469000604bc009811309b2098438a854b001a2024565824b0e922d6c3ea848b138a292449e8ad1007a01240af872501f20daa013cabd1c42010429680151d621bd468382091c8229e46ec8e570d3a2a0c2a08a3314de3b4c75d87091d9e3ba401381cb0376347c699802e804f009c6108abd00c6110c5cf83630aca10442568c1f0fb224f457d40278662009c330893d0f961bfa013c715025e11a41988675012a1e7449d8027056e2bb2025c2b914921f542458795121e121443687d70c422b140228a2900ca029c1a0401b822611a426c82610e922d6c4c18bb304f2006a01ac00309b2004c0038acb0496044c2348749157e00a4559800d149204bc57e80750b8a20ec60482b91012012c003812f0006044c234801309b220ec1678c09057200d440e800d112a225c1b5404b957a011c1a784bd00f61a5417386210fb2139c43689c30f2a121201bc62110d900d6003812f00062acc0098abf005201d423484d9070e2b2c125811304c21d240068a49184200d455e848b000e2afc001800d1492004c01484d90e92044c23482611596092c1c3812f156601d46108035157a1f5440480ab13d62d6c01b844702821e54331848504ae1e942b1886c806f19d449e879d021a19541db8bc10d6e2cc44c8403590122afc4f5818b030e0d3c02b8063173e18841b1886d00a2104424287d51119009e14f8715004e152a014cb5b09b2092432283930051006e1be812f02261c9445f813304aa0eb200bcabf13060d2427984d906fa1d24277840502261f1c5a7812f0e6e2a6c16740138f822afc0098ab300ba2af41a7800700de282435a80170b9e029c54e8081158a14d200bc05d157a14b471a8e21001a24dc4f5801310121ab42fa8ab300de37942fd86f10a4e1bd435a86b71412352465d89b3009a24e444f8003189a333c5f98b830c062e6401a834f00361f4452489291d62001c097855d022613642348721010a07d43bc877b0eba30e40408067148a2bec54f801d0f961984720836b140e341c72b82af1ba22eac08183f11bb229cc03688230d4a10c42128a331d761c1c76a8037141211242218429061a005c45a8772806f053c01b870b1cc2198c0254037806e2a2c21f4085800e04bc0068a490006044c26c84690e7601d42e282cf15fa12f400b808701061c5411f88ed0c420a1c471861d040613ea037c0071191004e003800d184214e44cd899f131229b453084271566017455e8035025e24dc524800315f62a7c3e586610cb22a7419887210026202426187ab110613aa033c98b130e10b4273405d8faa00d4006893714920cb44c489eb12f500d60038035008d015e55f8973069e0df410d8bb7034a1b0a020cc2100ad00d600380030226003401a800d000e308428e81df112a0daa01acbb3157e09dc13c80410e4a04cc157803480af2af41a78385096628f410d81a50766290c391822105da2872005c00b0dc2341c1df404183be08441b5403584220daa001c0030f8100566e88de50bf603c2004c79b0b9e076c01a88a88007000c0038009025e0052004cabf000e00240018041157a2acc55c80470c163ac42968e351c4235243088d1d197626cc2f186e31ba2142402689390bee2e644c785270dea30e4763889f119237942fd86ad160e39846678bef14f231342eb8e411706395c5fd8a831bb228cc34e8ed30a82) (ReplayFast.packedGroup 6 0x333c35b81310d6a11dc0108cbb09e213b47308abd069e227c77783010bae3c740238abf00060024327800f101227ac2be813108ee00842688abd069e010c55985170046029c3cf803c8047000c004864f001e2afc351880913d615f435a86b70602008423b81311566145c55e834f022600a427884ed006e010c08980030c9e134455f8abd04fe09f44d8807316a624cc1cc86630be2098426b86610aea2a7c011803e806f172c17982f715420fec24b848904be255c1748033006d011e5598c4d0a2e30e40208eb1005738846a48cbb13660be449c8b830c062e6400a8dd1199e2af468382091bb21a747148e431856128c37d8b591db63b7439689bd083200aa020c11309a22af4499837f038606e40e485f104c22b540bf80dd00a20c94603403d878a01542ac8110806f1f6456b897a8053134455e893306fe0a5c0e18ad480470d642084021800600246a486a3197626cc55c801b127217dc5cc87e30c2234746f28e61157a388444f8eef13d617ec404857d0de21ad409886b7199e149c18085d71e3a2e0c5fd801d00422afc00180090c9e352465d89b31572006c49c85f71732388444f8ccf0bae2e0c5fd801d0fc637942fd86f10a4e184468e8e61157a0d3c7778ab3189a145c61c8d0717021a6c6ed841d1c52390c61586fb16b21cb44138c6118be299c06f8b9709463ac42598453048e0182010cdd11bb21a747148e4318561bec5ac872d14e61a6c6838b80803732ec05e400f8d4632ec4d985e31bca2afc00180090c9e388444f89eb0bf620240d788391422333c17c89390dc2003c00d802509a2044c6a48ab3189a24845f98b830c062e641f986f10a4e008c6268bf300062acc004864f157e352408984d10bf637947308abd1c423b1c44f8eef004200d428b8f1d0a361fe461c8eb11a0e02ec2c6801d17fe011c6e88dd90d3a38a42e38edb1dba14b420c89bd0c7a040c78e89091015008e0298023014a029c3cf801710f200a430686b50d6e0dac06d8b6b0b660e343d24029951208ba011cd1f00062acc49080090c9e2afc6a4811309a200944048abd069e227c77787f90176008c30681310d6a1adc1b58a9d09fe14542d482370c2a033406183cd0091008e6f28e21003a13447308abd1d8e3c7428d80471d62341c6e88dd900461a7476d8edd1c5210644de894b0051006e00786a3197626cc2f18009035e284417c89390dc2333c2fd8de51cc2000c55e8e211d8e227c7778ab91a3a17dc30880211e3a00dc7588ab3189a1e6c5f98b830036349c1f986f10a4e010471085fb1bca1a8c65d89b3001206bc50882f9127217dc2f186e1113e333c001800f1572008401a80371d6231345f98b8300360fcc37885271a3a349c55f8abd069e193c33b87f91e3a18447308043016609fc6838b810ea200743088abf1d8e00247778d490d36376c20e85c71db63b741b18369007a1042020cdd1002a01046ec869d1c52171c7218c2b1db63b7445286fb15060fc420c89bd0fe218f42108a6f1872050c396404980b62fb2023c34f04de068c11740418bf21d4201ec13116a500d601a8002806f000c55e8ab91212008618d86b50d6e13fa007c6a3197626cc00481af14220be449c8ccf107217ec6f28e61157e000c3278abd069e388444f8eef14921a9c618800f09a2044c61481a71a92146c3cf839703461c5c68386df0ff221a46e88021170e1bc46ec81790f5e30cc2938c4d0d3a0bec0d98d1f17e638a46998028801f000c55c8035001206bc4ff8a0d00062afc55e800f157a2924484400f9572295c528880913d60d3c33b862115661e6c2d68a9101020f1401885db0c5e0dbc0074035814e089c1e28779010100c655985ad0f51003e26986b50cbe30f46004009957e002400184f50c9d0026004864f000500261c78003001226ac327400980122acc00187eb141200c4007864e8013000c32780091566191401284691542092c00180311399009e13a802680632484273402f879a0062012c5ef0101002655f8003001213d4327400980062ae40178a5b00122afc01287d515661e6c139804f006e27ac0188893007a10d4040803500062ae40048ab3157e09cc01e843501021e6c0538040806b011c5ab86590092203c001843501022acc55c879b0b5a296c55f804716ae196402085db153a116c340890f0fbe0cfc1518621006a185a024c8e90b2211ec11940478f3624fc4a08a9d06da13da01bc049157d00260018ab9005e013c5598009001e066c023400980062ae4017804f15662484449879b0b5a296c55f87d5033a27ac40480090102185c01a803715722acc3cd80030cba197c33f8980806f134c01b862d05ea136c53e8a6b022a0e24125886d04ce13ac2dc8422809f2b0c53b872a809b1a2c235811504c100be55c8abd005e00f4559402f9572000c559804d00062acc55f8abd1012013c05385cf0bb602043af8ab312422ae43cd85ad0c2e0e3c1a7802f18020adc107834d0d160bd42d787410c6e134a027c00315662ae41e2860b010101360e885530bb60f12017cab312422ae43cd87e510da16d401782c903f61212025c4850bd614fa024c27304ca0e74144404795660f144478a9c80832ae41b6833a807b2afc1a7879b04e6000c3fc8345014e145c040836c806b070401a403795722acc2d689210fa60b6426980358ffa))) (q (q (ReplayFast.packedGroup 6 0x2bba00acabd069e0e34259893316ce1e940e182190442041c05786e68017000c0028ab3124235240538009000224f478e8e611c422af4763889f1dde2ae468e86110f361d4c3d3824114161ddc3bd8ccf0a22272465d801b0cae175c03580e717062e645fd801d0dd6149c005800315722afc0028ab30c9e0004053879b1392195c4e781310ea61dec3b8877703ea2484120839b157a0d3c2598b6705b6136c53584eb0986092c2a8856907761582005ceb10d9238a434e8007913e376c2fc869a800b00041cd80070c8a2afc001864f157a001c23a8001128224fc1cd834f15722acc54e860b00aa04c455c85ad0f3624841e28a0b034212e43c486bb053e00143f4804c800f0024000893d1e3a2dbc7308e21157a227c7778de5002e2ae468f8d491a0e2acc03c8ccf00160efc0038dd1101217ec35185090de232ec17c8527131a34445cc8015189a2fcc2c68b811bb21a747148e4318561bec5ac872d14e61a6c0ff8d331a6a04ac3bc8759009608e2003c001002e2ae46838ab300f2333c1df8d491a3e227c626871919ae2e444c68b99003200044a0893f153a000c40480070ef20042003ce21113e2afc0008009127a2af468380030c9e01e4667871919ae2e446888d490d4632ec5f9858d003a0a9c6f285fb0de2149c7588f1d1cc23bbc00f84ed09e2001a008c6b70aee161433989c90f4600440104019957e0e6c55e80030c9e0d3c1c6896d12ce12cc2268453036a11c4115895b13da2f0c07480188043267441840198ade194a00bc6111bca0024000893d1e3a250449f839b1cc22afc001864f157a388444f8eef0bf61ab4667801709a2044c6a486d31a0e335c1df8b91170e344436f8b990de2149c00c8dd1002a2acc54e85ad1242182c3518131187232ec2ef85d71022376434e8e291c8630ac37d8b590e5a29cc34d802309da13c4626802b0b363ac462f80e312661f1c05c8c450372008402f4023800600941e24021864e22ca00ccabf00022af40018809128224fc1a7804315662a743cd89210c1600e402a89c90ade0ad45d1882f141618c43c483b905760e2c14f8575044a30fa00bc8090002250449f800315662a743cd89210e4200e44e4877b0cae20bc16d8a6b09d6237c261400d8f3e1912000c00d08ea2afc13a80030012193c55e834f00022ae426889eb10121b642be813112a6005c051879f004e1b2c56381a5020a107c14f82a505220a7415481f900d20cec2a584ed148e014200bc11308ea2af41a78a6309da13c400b811309a211d413a8abd069e09c4150829d0e4a152c563871700ee01fc0618714802f19e41b282ad054a2f9c2a583fb03ee192c0284001989a1c642f1800d00121a8c65d819712721b840018ab3124211d47308abf0c9e2af41a78e21113e3bbc3cd85ad001e13b42788001001a000c00489eb028e0f140538ab0800337446a486b70a2e30144f588090db2142466781470d6a213c42e806b0bae0f14018813118020c045cc85d90ebe00043e587571e3a263c08c88410a4e09743fe82310a86151427c820906e2137c48b8dd906f2268452b87b50746005c268811312a601044bd8205167219841fb8663054a0a742ca40179a0e1e6c3088e211a3a286c34582f5170222f43f4894700fa1a6c33d84bf060a194a007cabf069e00d43ed400d8042044c00180090c9e134455f800f157a0d3c4f588090afa11dc35a81310d6e008c5598921001a292424684990936183427f85f101a60dac54e83cd0b5208dc0d082e10776036a006c89f0046000c004864f1a921a8c40489eb0afa0be465d8ccf157a00840d78477189a2fcc0298ab3136624e44c68b991a3e38842fd8de50bea1bc42938a0d03ae044c7308eef1e3a00fc55f80030012193c0078d490d4632ec4d9880913d615f417c8939004626345cc8d1f1c4217ec6f285f50de2149c6678131035e28340eb84770042044c26884f109da398455e834f113e3bbc0218ab3189a2fcc029801d00523ac4003800d1a0e2e0400b80a50f3e17c413080370d36376c20e8e2909463b7445289bd08422a2401740178012000c327800f0d4632ec40489eb0afa333c55f84ed09e200840d784770262008c6268bf31a3e227c7778e611bca35242fd8e210bea1bc429389b305f224e44c68b9900a61344089804300522acc00e8eb1000e173c00c8ab30b9e000c004864f001a248440489eb026206bc50681d708ee044c2688abf04de1ccc01985590c4e005c24b83070c4a188c31488e709a62944111401989da13c42688113101227ac23b804300522acc4908abd069e00ec1cb849709121c5c00c807700fe199c1e6803d01f500ee40489eb08ee044c2688abd11b617c413080471566248455e834f04d209fc13e801900760f342ba85730b4602d2023c2f70b9500fe6e880151bb21a747148e4318561bec5ac872d14e600fc5f984d106fe341c1308b8103fe1a6c0068036807f3ac42518edb1dba10644de894b0d36341c5c04017901227ac2f8801710f2207c620403d810e141a01bc5490a56252a003ce21113e341c00381ff1a6634d458f8ddb083a1d647148b470945001e61c8e21157a07fc6ed841d1c52390c61584a30df62d6476d8edd0e5a1064003802c8053114c0bd805902a5008e71085fb1bca2afc00180090c9e003c351880913d615f42fa86f10a4e) (ReplayFast.packedGroup 4 0x90422c84f1066e0ce44288139002611d455e834f12d612cc249810f165203dc0be884106460042009ceb10d9238a45c58013187211d455e834f113e010c06c8d0705660f24158823d102d004e5ed869b1a0e2e02008c0450299002e0028ab3014e0004005877900062024008400b802a347c62687190002002449e8abd0016341c1978de51566352478e8e611c423b1c44f8eef187201e46678cd717221b7c5c38d111732004c75886a319762fcc0ff858d1bb600743758bff083a15ec7148e4318561b2437d8b591db63b74452872d137a10645fc894b0059004e00580030c9e2afc0028001127a0e6c55e834f071a12cc00987a506721a8c1108219015e0b842b0871501621e143594015957e00041cd8009127a002c6838005189a2acc6a480a71e3a3984710889f0006193c77785170ea60f1401a87a7187207d43bb85590672333c0988cbb0bea006c2eb806b1a2216345cc86eb0a4e0054758802b1c422afc0028d490012227c55985171872000c3278035014e1d4c3bb8cbb00d62e640058001073624f455e8d07003634443d38ccf0bae163400e8f1d1d8e2484120877b0f36282c4e4865701ce17d437585271cc23bbc0fa83c50ab20ce409880151d621b247148de5189a028c1a78043012603640818c5f00e202a406f81a5020a)) (q (ReplayFast.packedGroup 2 0xdaa000cabf000a002c0008003001a193a000cabf000a352444f8c4d0e32002455980a7001601e46678cd717222ae43518cbb0bae2e0c5fd8e21127217dc5cc80030c9e34743088517000e0bec28886eb0a4e00044e7813100aa16b43cd8475127a3c745b78e61157a3b1c77786a91242003c1e28a0b0972) (ReplayFast.packedGroup 0 0xc55a8001156d000e55d86ac80032aec00489ad000600043328ab31126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008200400a000000408000000000000000080008400000410200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008200400a000000408000000000000000080008400000410200060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008200400a000000408000000000000000080008400000410200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 52, 58, 82, 87, 103, 171, 178, 205, 207, 218, 229, 235, 250] 0x40008200400a000000408000000000000000080008400000410200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
