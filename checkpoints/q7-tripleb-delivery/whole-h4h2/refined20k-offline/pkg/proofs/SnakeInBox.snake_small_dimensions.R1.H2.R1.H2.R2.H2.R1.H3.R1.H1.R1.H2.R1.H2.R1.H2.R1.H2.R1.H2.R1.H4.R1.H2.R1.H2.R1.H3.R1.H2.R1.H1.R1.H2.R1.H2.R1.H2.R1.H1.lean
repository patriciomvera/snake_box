import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8c54843e190b6217455043df8ae22c842b7417782ee095a1eec36915d20daa1edc21704bd0f664268b4b10950e6e1cd8a8e87a327e431f8a15079f1ff44f243cb8ff60f263e0882880e701cc2848a8e80b72a4c1b2836d00b60e4c12e43c78c3a1a721e2c2770be619142f643b984ee06c430f85ec876b0b0c15f825c87671dcc3bc8aa0875f213c5a38852875b217c42c825e8757202c507884a87530cd421543a78aea2a121ccc8e507310e6e10688ad073323a412f438d8af22a121c5c44908961c621c4c0cd019e09721c3c44d083d0e0643b887904ad083654788a9041a22b21bfcf3b1e950bf617e8d7a86fb0bf46bc437985fa35da1b7c2fd1ae90d8617e8d7285370a6c644435f8536321a1aec29b19090d6e14d8c8286b30a6c64042ab855631ea1abc2ab18f10d561558c7686a70aac63a4351855631ca160c2c118b90d3e1608c5a869b0b0462c434b8582315a1a4c2c118a90d1e0058c4c85bb0b745fd434585ba2fe219bc2dd17ed0cce16e8bf4854f0a9c5ed42c985922f2a198c2c917910b5e16b8bbc85470b5c5dd429f975a0a7c1518b9e865f0a7c5cd432d94fe181a11aca8104690156540805486471f844c2431d8d4e2c4c35243198c2e1a92187c6ab0bf219f2182cd8f0fc6364217ecd6f000235c2179cc5f0c063182176c30305d10bae0fa86210e29009e060802701890b9e037806885bf2f4c5ea82d98a0e2a32160cc5104ee314a155cc6f0c4631c2152cc5f15a23182150cc8b191a04b60968a890c810a6e63e827d18fd0a4e61e8c3b18222b2c609400b97fe002c16d82dd186e0a4c5f58bfb1816002c16e82a7186e0a4c61c8c1f184230446098c0717f20b7c5f4429398522f845638be280170b9c17582dd17fa0b6c5f782d917be0b245e882c105360a8415282ab0526002c7a48f4716c1002e0058b6e85270a4c5be42ab85562e1a152c2a517290a861508ba485370a6c5da42c185822f0a175cbff181d0b9e16e82db054e308c6128c1118262ffc6058bfb17da0b7e5ed8bd315822f5214fc29f171209845c5429f853e2e3216ecbf104f62fca16dc2a705b22f72153c2db05ba0a9c151829f175e2ec45d48b9d173e2e645c680ef17150b7616b8bbe85b70b245e642d985b20b5c1608bc085b30b245e742d7976e000c5dc42c9978a098c5e342c185360a9c5d9429b85420a6c5d142a1854a0a845c942a585560a945c242ab85560b047a38f4516bd0b060058b6c85570a4c5bd42a785360a8c5d0429b85420a6c5c842a1854a0a845c142a5854a0a9c7a28f4316b90a9e0058b6a854b0a4c5bc42a385360a7c5c7429b85420a6c5c042a185420a8c7a18f4116b50a8e0058b6885430a4c5bb429f85362dfc14f82a11e7e3cf45ab42a180162d9214fc29316e50a6e14d829f1e823cfc5ac429f80162d9a14dcb7505272a045b8400b94fa2d8a004c009160e002a147c009160a002a145c0091606002a144c0091602002a141c00915f2002a003c00915ce002a002c0051562001a13ec005155e001a13dc005155a001a001c0051556001a000c0011552000a13bc001154e000a131c001154a000a130c0011546000a12fca8314fe2a7212eca8114fa2a6a12bca7f15062a62128ca7d15022a5a122ca790015090e53b800a848329d4005423f94e6002a11eca69001508ee52c800a846f28ac005422f944e002a116c92d0015088e495800a842f1fdc00342158fea001a109c7f3000d083e3f88006841b1fbc003420b8fda001a103c7eb000d08163f4800684071f9c00342018fca001a0ffc7b9000507f63da800283f71ebc00141ed8f56002a0f0c7a50015075e31b8006839718d400341b78c66001a0d9c631000d06963178006834718b4003418d8c56001a0c5c629000d06263138006830f189400341858bce000a0bbc5e5000505d62f1800282e7178400141718bbe000a0b7c539000d05b629a800682cf14c400341658a5e001a0a9c52d000d05462958006828314a4003413f8a4e001a09ec4ef000504ee2768002826713ac001412f89d2000a092c4e70005048e27280028237138c001411989c2000a08bc4dd000d045626d800682271364003410f89ae001a086c4d5000d04262698006820f13440034105899e001a081c4cd000d0406265800681ef123400140f58916000a079c489000503c6243800281df120c00140ed800e120400240eb800e11fc00240e9800e11f400240e7800e11ec00240e5800e11e400240e3800e11dc00240e1800611d400040b9800611cc00040b5800611c400040ab800611bc00040a9800611b400040a3800611ac00040a188ce0022049c4630011024622e8008811f115c004408d88aa0022045c45300110226228800881071054004407f8826002203ec411001101de198800880eb0cbc0044071848a0012036c2410009019e11e800480c7083c0004061841a000202fc20b00010176101800880b704640024059822e0012029c0f7000101460798000809b024c0024047811a001201ec08b000900c6031800480570184002402980be0012013c05b0009009602c8004804700ac00040218052000200fc02700010076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x112a20bc263082d06c60d381b0861f0c3c54442eb83d60baa303c2b515da0ada159c2b9158a0aca302c1c515b2072208eca8d0df22c6437b410b84fa0e54085817b01fa047229dc50304f61ce4480853a884f109c54a460188522a5222bc457018d0f761ee8a928bfb107c54a45fb88522a522fbc6f5151917d63798a8c8be31be454645ed8cfe2a22148c291151d17ae00087ba85130a24517428b8516296a230c0050ff10a3e1478460815b02b454245e985d22a422b8c571150915be2b78a848ae715cc54245e784f614ea2f2c8af151d178e4558a8e842300041084521810e2a0c29045e1915a2a3a26fc00309bd0d961b28a9281f309dc07c45df84fa18e2034c26300d102c60588a84815f02bc542402d84c200b21b6c36d15250d8e1b18a9286d30da4549436786ce2a4a1b5c36b152505360a68a88828f051c5444065800601920a1c143151105260a48a888297052c54445dd84ee17b2104c0070411176e33d8a888b9b19dc54445cb851e29c2004c00914f517263788a8c8843108454a44a984c613c2234c00908d10d36544863f13f219ea19bc2770daa186c2f6403b807612a454442d7869a0cdc6228c3d1876172419b8c45052630ec61e8c470b8230a46168c1717fe0b5a2e4ca8501a90cde19b85c90b960cdc5ff82d718323004199850b05be0cc41518533065e2e5c55b8b988b970cdc6098c1717fe0b5a2e4cc11182e2ffc16b4145828a2a222e3ca850ed214141d345c599861abc662433d867a0942249c2610ffe12f424945b591f2240455045b3942216c64f48b4d13c114ce2998baa8a4f149c78745af8a4e3c3219bc33718650b7e16f8bd68a17142c5f245ad951a140c1fb45ab93c22794241881b09250fde54687250de90f961fb83e5153d169e7758a131dd909e66f082791bc5167e68b87291a3115fe54687230bf21be22bece3111d638ca2bcc6bd033615de12f800504b915d66aa81f51aa5159e6928d1715ca34622b1cde110c2378a2b0c8fb15410b8e1718a9085332a3c17b82988ab7140c48784fd875a13f412f455985d22bbc171455591ce238c5504539900a127441445378c8a192c12b453583a607121a3c1d3038a0b6e0d781ad04a10b06310869c8557196432d8256854f098424942a58caa193c12b4275855a3872138ca9104ea09c4171406380a6018c128429b8c321c8c38b40c981862b14064400b854a14d414d82ab059231b4160800b17fe0a9c60383470526306a005c34705260b6c60f8c350016313a29ac2a1192d0a966558ca90a6a32641528c9a8a6b0b24634835706be0d3e1508c9485930d3c29a8337186a0b2416d8c208a6b312c19b8c311852312461e8acd18750cde1648c1d17fe0b5e14f8c0285930a7c1538c08853f0cdc29a853705920b5c299829e8a6f0b7c5ec45358a162f9a299cba709862ea2298cd61000e358a297cd9d000a367a296cdab100236b2295ce6d065239aa294cee113f63b8a293ca951e1610dc78443459e560a3c79642dd9e66002479a42db854e303416e850b05b62faa153c3450a4e0b7c15345278a162fa216fcbd3151a2f5416f80731509147e310878b0e35142e5f0808717c5142661d8c3d0bb2174c12f45079bb637bc6f88de11bc637545798dcc807f2a142538a7d007d140613d825c89fb1f1c41844ef9216241c55044ed886e10a2275c7250e460eb2274c4f709f613f45428a8f086a0bec10c829089cf1bdc54644e59352263a271cec1073a3b0a24cc53f0932124a270c53d0a7e095a1e3c3c704ad1376546818b030e1bca26dca8d022e097c0d181b70de5136635084d3022e097a268c4d10e660f8226bc8a7151d13563778a8c89a71a740c486a089a31cd439c83ac899f38c471982c512062a3a21bc437152513362128a9480cf0abc03382b4899719e454444c9830e068c34f44c78b76097a262c57715091306403880904ad0e4e1c9839504b912ce4548a8e885710d419c842a895b286434e44ab8ba22a8224fc8ff120a097a248c8ff11f6241412f86b71541123e549839501fa0da2246c1ef023e071a245c08101890ac611282cf056112262ed85dd1541121e27c8570890b26744d18aa0890724fc49e825689030eb4415447f9992337a23ec5110e3111ee4588a8e88f31f8450c83d888ef0cd4219447587422a7a239c989168e2632238cef505123bda237c13f02ca16da236cae103890f6e0a983da88d707a41f84467867210a2162ce31058a38ca232cec11d8626a44d5825e88c7097c22fc7c7116111763cb879b0185116e19a8a9288af2b0c061445585c62a42229c63f13cd11467028e18850739e41418e7a88733c5421c444f83de030a225c2e3152111261a1841e88270ce421044038826100c4c54405880a3c7a21cc4051e390a5614a8a8e886710d4214417783fe05da0d8c1b1085e2a32211ca890ede108a110c221152510be391871c8847192420dca890cf2068c33b441388262a22201c4031511105e29e84f0882b10d42114413839606cc33a43df85ca2a4214bca4d07bd0a5614a8ae9052d104612f83ad0ff61ef4416440f9d820e5c761440990aa2c4c42944059e320a2c78d4403830e062433a43f593f21ff432489e487bf1884389417587be2a120b8c17502e21c721f9c61b04ad0fc60d381c282db05b40d2825e87db1a74597869e87d7) (ReplayFast.packedGroup 6 0x20ac59f882c8fcb12dc50a884e8fb713ec25447d1897e11e23e6c1d309191f2e39287188f8b069c54787c50f62118c1cc8b190bca1f1c12f87c98e4a145438c47c594a22c7c276879f08c51f0e54284a110561e1408a8b1509891efe27b84a88f772a4417d85e88f73070c56b81c88f6f128c4158117822e132a3dac7c104ad1ece24b82a68f6318543d7c7230e351eb60eb818d0e351eae414810f1061118e547839b0732140c23147a9894216ec26247a78732097c3e385e48f4b0e6c26e81b08f472a1448684a5150a14143bb85708f4318fc32b8535151107460e881e3038d1e7e30a81b08f372a3c12f83990a0617923cac1ef01891e3e0f580c0887b28fc21e8a8e8f0b045408785728ee32a142dc84ff074d1dbe38d87190c2a14441d6476d8c321c6a37dc1a70df51cb650389ef13d505365448147159e053237ac3ad0e5a1bd23b5c5110b7216da3a6ca1905811d2624d82a68e730c5c17742039096213c10184d88e67127415347318ca628544f0442f8c3210ba397c25f075a1f5c42a472b951e140c2fb816f0bc11c7e2888725067b1c74596871885b30b64542433b86760cf2385c02f024200b223bc47715291c2607e814a83532a5422685fd035606a4128417f82f605fc1da414382862b540a2470782f605fc12e4701862e0bba37dc1e903a6047c0e6443d887a2a4a37cc54709510c1e183890f151d1bde12c825b04a11bd61f0872b07591bce0ff81fd13091bc671f8e41058a1bbe7128e071c211b8e74e8eb68cc73a74758436f9d1a39841b746439c6e392a320ce0d1c4d18f67068e208c73379c6fe4637860a374231acdbd1ba114c66de8dd68a5b14c429646339a3a34c2318cd1d1a6d18be2938d068c5b33cc683462b99e634321acc35919bd0a861508cb88c53327c65c4627854232ca312cc9f196514ae29586431d6514ae29586250c823a3a295c52b1d3d1896307836f0c7a398a307c5750c7239322bac52f0c6e38e2297c3610c6a388a1b0c3610c66383a1b0c3530c6237fa1a9c3310aea37a2198c3050a5e374a182c30506620d4c1b08d84860b0c146df43318af20cc43178d488af315e43168d328af314a43158d1e8a53149c3148d088a4f149c3138cf48a4f0d643128ce086b30d441ac8cca86a30a841a88cb485cf098c17342a186920a8465045258652249a291c6b5032615e222cc7a30a49102e511860e86ff2994494432b94ca148a11cc32b0471015e19580568083102c02041a188b2068214fc29f0cc50b7e14f8c2d05be14a46214349853e0d241bf8c2e88e311c4293465f88e2197a326c64d0cbd1b7e75f8ed08db73af476846d79d7e3b3a36acebd1d9d1b1e74a8eaa8d8b3a5475446c39cae0df2360ce2f1c891a367168e448d1738bc72146899c5a390a343ce051c3519fe6ee8df28cfb377c6f9467b9bbe37d233cc35d1b910bf669e82fc8cef34fc17e46759a2a34a2338cd131a5119be68a8d2a8cdb33a467f466b99d63402005c00b19ad199e0058cd48cc730b41a4429f8cc60a7c60246639802306216ecf2305b90d7e79082dc86af3c8c793434f9e423c9a164c2c919790cbe1648cba80170b240058cc085af0cbc65142c98cc60d3c1af835705ae0b246354663865e329a330c32f19490b7679282dc880b3c5c20245279e0e149a32fcf050a4d16be78185ae8cbb3c042d744719dbe11c2326cedd08e114ce76d85328c8b3b64299450b9daa142a321ce9b0a571904745437d9cd20df21bcce6706f10a0e73282830a5639ca141c2831d01190631e86411cbe14ac7374641850639f231ece490c7338d431bce1f0c6b382c319cdfb0c6337942bacdcf0a5f0c146dd435d9b1a0d721adcd8b06b50d566c383548a5b360c1a9430586c214b42978d81060a364a297c52f1b4114b62968dae85fb354417e434b9a9e0d2a199cd4b066514c66a3833086c318bc1b085311a8a15d46ab45318a623592317cd2f0c5b346c315cd050c5333c4313ccdd0c4b331c1acccb106a30a8464e434998820b7a150c52905420d641a88c63187e0d22150c2a1191d14a6615837f98023052151cb9905450d165cb82a285bb0dfc16e83451e610b7616e8f3886ff0dfc29483451e5d14a616e8f3688e311c477985291dd111c62388efc8a6714cc77885291dcd14ce2388efa8a17142c77785291dc9142e2388ef886fb0df42958e7686fb0a0c742437986f214ac73a437985063a0a1b7c36f0a5639c21b7c2831cfd0d761ae836f060a366a1b7c52f1b510d762968db686b70d6c1ae83051b310d762978da686b714b46da435586aa0d6c1828d9686b714bc6d243558a5a36ca1a9c35306aa0c146ca43558a5e368a1a9c52d1b610bf617e83530aea357a1a9c5311ad90d2e1be834b0aea35721a5c5311ad50cce1bc83330aea356a199c5311ad10cc61b783310aea3562198c5311acd0cbe197835d05ae319c1aa432f8542324a16fc2df06b60d4c1a58c6485bf0a8464842a38666142c16f833105460cbc299461d875a097c417820110a112464818490883f2a54223841e8ac338c471984cf0ac113963eb84e489eb04ac29a44f184c613d4278460d95220c5c2ac460b95220bdc17443cf93f20f3a190c2e9064112b602484c30959119e54a843508cd10a654a84350851105620a8a948933098424c4487950a150c2434609924a))) (q (q (ReplayFast.packedGroup 6 0x95412787f5060e06a42fe8421088e293c5468a8f087a06c43108a110e361c4c392825f03e21f1c10d898680472a4401182ff0bd20c5a011ca8d152a008c2fe844d149e108454882e1141e06c421e8a9105f60c1c54780b3151e07640e9872b151227e427e40b38c0a071432b8621062e1d3438d83eb097a1c943938611077e097c397823f041a02cc2d942e18bd20c5a10dc3db08f5061e3e38831042611ea0c2c25f09fa1f1c08ccb0d105d02ce27d8482804706140c38a95034e2a345488a150046111c52783170c421eec2f4871b0e262a3c183872509d6097c3e387d7105e21444c3898501de0f6c24181190bc9008e54883170f7617a4547837f152a2a342fd843d030a28540c381a715220bec18383170f8a0fac170821b0e321c4c392861b04be13f43e381f1041a27e423d882f10a201cc27d8505151223fc01d80ef04ae074c15a80b1000202cc16d8023038d0b8627583ad05c21c621bfca8d0bf610f40c28a15030e2a441dc83170f7617a41bf8a8e87732a441dc8a9108be2a5454685fb087a06140c381a715220bec18387c5062e2cb410d871c88bf17a418b43b9951e1eec18b437f8e4a097c39384eb05f60c1c30881f10486215210dc08705c20ad412f88ff08bd07c63e3820508f5061e54a81a7151a09f439187b110161e7c52784ed010e21ac0c38a91062e0fac03382af07120184063802105b5061e50a86150f3e145c25f869d0d3e195c152863f0d6a00045498a89029a00bc16d4185952a069c54681af035a2a440c2832907d61eec2f486f7151e0c1c0c38447149e283c0d881f11632086c546872509fa27e4544880c84371c6438d808711b2187c10d8087141e0c1c5478329034e2a34111883b075a1c7c28681530f2a1794406809f0f822a2429b8257079e1ccc11f854d0a4a0dfc2a7421b84361c7c286815310d2179440684c30f822a24428853713f2222a10dc4fd13f22a2440641f1952a069c54681b10652283c2f483070f762a3c385871905c2097c1d687c70fae0834417847b10a213ec07782170906263a0c3ca95030a0ca42f483070f762a340d385fb087a061c54a8a8d034e06c454a818506522a340d388d70436061412188d7152a17ec1948a910bd20fac546843d152610b40d3872310d609f418082f510ba088c2178a43010e019c15782b500c20b6c011801f038e07c42ff84e70bea15a403980b1009a097401883b30299086e507821b085d061e2318187065217a418387bb152a2a342fd843d08c6069c1218a0f165a290c1dc861104361c720c3ca0f0e161c6438d8087110e061a170c2e1151d1c2e5478a8d0e4a13f44fc8a890f99184654787250e42097c27e87c713ea27bc23d88f715410ee654784eb075a1c74170c50302a6178210dc087030f21d41578b110fc621420c2ca95034e2a345488187030a0ebc50784c310aa1f5c0d887b504be1c9418b8719010e21a20d8c7230ed9061654881850f760c5a0c2ca9110e62a3c54a8a4f09da061c0c28a8d060e184454a81a7030e061454681b1010e1c1438885170f6a2a445278a9304360b841578a0f0fc6215210dca4f09da21ac1838a8d075e283c26184bb10aa120c3f189670fba095c2f783c50772177c544813903061c2c0a682db0076084410d882e83632a540d38a8d0f6a18640d8461190ea20340438a8913f220c441587c70f82127444a8a8d03621844429489584be156c39285ad164617d2439c5e9062d17fe2ff85f91512047c0e8887290a7137427d82568f6b283c38f872e830f2a540d38a8d09d6061c44a8a4f030a061c3da808710a62a4418b485387d6214c15748958e36021c0d781ad1522186450783ad0a220c5c0f7880d07d617a43ca886915121bdc04e84c313f2071c1d58139111725dc4f34887810e2a5443a85110c320eb243aca91062e0fac157886900c2012416d4873953e0f4c0c0814a90d72a340ec81d309ce17e454448538fc60eaa3dac08709861ed454883168f6b21a42d047a58366139a1f1c1f107870fe423442a9953e0f8c1e183c0830f2a540d38a8d09d61c745968718830b2a441548a951522214c0d38a8d09d60bec183886b0986061c07a8873151e2a340d38af711be230427687a50e3a11ec27d81850f69061e18382fb034e2a3427584c3030e21ca435c1a7151a13ac526871911ba283c42548538bd20c5a154c2a911ba21ac261885285532a540d38a8d15220aa454681a705f62a3c5268874855317a41548a4d10ea2a3c2148a9290eb1c64392872304be0e643ea88e090e71c64435c0870a3a0c5c434c1ef0181061e0d38a8d09d62bdc46f88c109da1c7423d84630312061c40788110bb62032426c727154121167148e3e87e704041f9406b80d601a226cc0e701c6041c26c484383de210609b81c2907f2a4417f83df049a092416d483d83d60fc241cc07f153d20de1d6825f0faa21521a6c34d09972c8c26546a794220b021f9c10d092e0fcc35348358daa3a4c40c88339d4a20b675c8eca903b1f8450788549033193432284050cba0d3c21c835e902727d4550438f871e2a7a406c1d30919202e0d387b1163e1e7a403c72504bd1fe639285e68fef0fac3fac255049e0b6a3f9c9f90c7e28444f247f1952217a457883de8fdf33dc68547ed8fca2d143f547e989461fa23f5c4b7142a21423f4c9f90fcf) (ReplayFast.packedGroup 6 0x3fc5494955915a009c033825c92a720c43d5821304bd22b6066807b0189227e54a81a7070d064e6618cc50326066c12e44c78b72131a02cc14500b2051a3fcc0d101a62a7a038c07104b9104e54a84350825189e09481448bdb0d24479455384fa097a2a8c4a10aa615443fc825e8b4f088449585ea86b32a4c2d388ac868b0bcc6568a85113e304c313847f120e0d62170c5a705c20d146f88e031bd617b211fc5a705c20d1411f48198b4e2062295c2e1068a0a8c12182f30a551b0e17086c286df0d14170836e8a17169c285428385c20a0a330c2f30cc114b6121852c860b0bcc12182a3060a375a1aac24306a90d6e121835a8cf3090c33c432f85e60cba16bc2f305ad0a8615182f305410b2617982c886c30a8c12182f306c23882198c2f304860a8c198463785460bcc12186368c5f0bcc151862e8a530bcc15185288a5f0a8c12182f30a5d0d4e15182f304860d4c6fe495185460bcc313457985e60a8c2bc494f85e60a8c1ac435185e60a8c1a8434985e60a8c1a4429385e60a8c149452785e60a8c2938d0c8cdb002c336466b801619aa326c5a70c9911c62d384708cbf169c32f45338b4e14ca322c5a70c891b1e1a286c68d8b0d14362437985c20de21bec2e11cb20df24a6c3451d21252e1a28e928f9f150c2a2825684431f3c1108a8e929308ac15740af8ed202ba09ac1450056052a098c131026a094239dc53f0caa1d2239bc73b0e6e097a4a3c62114221bca057c7910ca61d82056c0af156602b22a6c7dd0a9925162f18b3f0bc10a5654783b5052901ce0398a8c9287092412682508fd7285426c87ea85d32a4417d82e89277049c29a45598ab22a4249ccc3d0b8230ea49bca8f1c120b1445245cd8eee173249ac1eb039124ce15182f306a211fc2e2493184f237546dc8dc0925f1c5459c8712853f1e3436c829e925b24ac15589e092571fec3ff82568d9f1b3c54649298e4a144438b49278ffa279a490ca9104960bfc172466786260aba005c2f30cce249c656838f1242002a493c32f00150e3e4458c98868b3a1c4a08e8885e72a4c62f8c61068a0bcc546434581fe2a22151c2a3113e2a1425383448487090c1c78a8e85c3397472d82e1124b2454542492185ae0b223d3c7a7151d246628b84a8922707bc1dc404b8252012a485c49d0a72082c41549078b8a326a481c6150d6a1a92480ca8f0a06241426b48fd952a111c23b43fd87fa0fbc4f248f9826e04e44f1470982f61c22119c233046223d642f87ea8fa7214426983ac8f7b1ef43e985ea91e730f406a8c3a918323044c64187830e2a3a1a6ca890d5a18fc1a643c584ae120c30f83c48097012c478c02f00591ea654285bb09421ea4477cb150ae51f2e28887ca91db16f42df8aa091d721c44f788308f531ea454248e5951e1f3c28284b291c720bc41884a713f6051220bc517082d237e4fd882a91b71dd43be83e091af2a2425289f90a6e106a466c82b041620a2465c12915112316544863f061d1ebe3bf8777038e047c54441a58b9206942fb42298452084226eca8d09ba1eba087c115021e15ba0c5c18b0d3d01e6310869e80d701e403548c1840e261245ac1d30256071a458c31305c521063558615063906161d681848bdb380411fce171c5208fa08cc11910610c3e54486ab0bf20c3c58685ec83d307a442048af8d56097a456cebb0dbe2064455cecb1d9a103c7568eb4915305540a648a7951a1c94281847c887710ec14748a59c2222867128e3a88fb2a342fa8b230bed0b7e1d684eb08f90a7e28b871285270a7c14982de8b87170c1f0489f868a00ec151489d9b82375244cca89023e21d244ac3e10fcd222e66181831989221e71882d51c6521d6544825d0e0e00d40a6487390be1fb2435c617131a072c35241178946045c3f448539d423ad2426c085018120ee26585da906b0d3c1af437f858218841bf47f799861af466247e599de33da3e6c6150d4a06dc38e47c58c2a1c6c0db86a48f6b054412f476d90be1fa2388c3170e17031c03383888c2305bc38e449f9c62127c71945ff901e12ca0b7c153027e17820b3c16f02ce17822b4c6150e3a06dc34f454d8f8217aa0ecc1d903a62a244fc830e8a4b09541278250892307940e3445f909e2d144284419896a213a1dcc1d3023e071a1c8ccc30d6a33121c7cd7d044235fa170ce5b060e3972121cd7d0f9e35fa10dc1bb028902ce1c8838e8047008c1708a95152202cc18987f68167008c0728a95107e038c1d68a910166086c2238441088a106450783170f7617a454782f506020c1c12180e5107e038c1d68a9105f62a3c3f48a891019090e3f48a89152612dc31081d305821a7c32b810d038e20ac41789fb137e1f3c0f2898d04860db210dc0b30046039454a80e3075a069c3f287ed0fd60ca431087e304350b8654882e105fe17a418b439d8c422844160837f820a1a92170ca91062e1eec54780e501c60eb450787e91512074c30284b70f420b02121c39d153d08fe36086f10d86394c36283791069086e3898087055d07c6390884c8167008c54a883f1522293c27681f1149e039407183ad151a0bec1838a8f0fd202cc25b87e50fda1fac50a832904862cb416087e30fba1a7c15c82a5021a1aec27d882b0bc227d424841f18bd20c5a059ca891019008e54a8a9100461fc418982fb07d6)) (q (ReplayFast.packedGroup 6 0x293c49a4ad5865221520b6c6e70b8e15c4084816c95a717240b685f695a32a3c3e38aac959b33643678cda95972a5421a842095932a542268938956b02a425e8ab692732a5449c85fc806300c412e498189862ada2f1cab51302178c54888b3121a2a143dd8316958f266475c445393f2114a562c6530b652b0e319852c95831f5c4284abf97fe1714544819313aa27c20f5c1eb0f712606102821713012aee38380fd02912ae65ff8c2911e60d4255bc4c108bd0d265ff83490bd92ad6100820f13012ac625f891f10ad10962268424955f1dec6ec4aad951e243428284d695572a4417d85e895531d646964aa79006201412b493995f6133213fc27f05711b4e36886d304ad0d261a48293127230a239fc1df0e7e0712552c6590bb92a8e4c58b4913190b5603d82d48c4f2a2401786268aa70b3c47f8552953b130c0634a9b807600e44174a299bde141c6f08de3106a370443386030aeb0ccc6908d3485ab0b54303435d93b23a82179c93713b10a8e310899085070fdc514424392960a0c1798243054615d4728433392960cca1a5c94b06b90bf64a5866f1a220bf469286791a7219fc1a584510ef61a246ec86c31bde1b547018a31103114b64a5852c9533252c1a54677929619da54bc94b05f90cc64a583308c6f252c31b435392960d4a2a9c55304b92a2e06a80c4950f17dc2e4856f020605b2541c60f06b23a8474c402d809200b2540c1a30d51066e01a819b033129fe3cb86210a2224ba4dbca15136d011e15c8047055d29f61d784b70e5d29ee027886894f315043b4876094ef038405a84bf13fd29d62be8e1c8fcb34942b3859f0fc929ce54684eb0239258e02780c888db071c236896294e30eb427e84a30fcd280e25b8a028e6f1cdc54646178c2e1ac4352486d897e1e4426948359bc221b46f145af83ea186c18e450b92963ab43158d211a6a0ccc6e08dd51bd638047088e251c7627643078eb90dbe18b4319852d0c6a18e431e86431d463ad4766864508e2101441a84390b5e142c537cec91d32198a536cec11d8626ac5234a6b86ca03fe07f8a8c94d3039c07587a694cb12dc35686a094c7001412f4a5b83be172252cc4b90ce9295e04387168fdb17e439186ab0bbd136626c87ec94ab187c2ee45d5810a0c5c15745cf8b9e17542324a539486294639387169297350c0ef8d408593252c1648a4b196d0b261648cd09497330c6628adf1959291e760896d1d8528fe2a28748947b0bbc18082f5153d151e2a3854904ad28ee0c0817d153d13e627c84a8946f2a843938a330bed28d619483ea946338547658e291d7238fc50b8998945f326c3148a89199a333c4458cad0c4928b60e9846d88da071a515ca49001128a60d2825e9403293c223898493ff0a9434e4971897e19d24a6ce3b1c7a15f470e863c926b18845088984893302ac24c46758f2e0b0224cc537093119be33a866f1a2e34646878ae51a051bd64fb84350c0105962b981650ae11b1e0d389348d8b1c7c1d783ad0dea186438d897312e20f620a2ca01152900ae549836902960514015839286fb0df4363435586fa1b12199c33306a90cbe1978cd092970b2466946c792961b1a307c94b1d4d0dbe1418e371ca10d761b7824305460bcc307435b86b6090c1ae8dca8eff0d6c6e3477b86b63712141c28312990de672a83788d770b14547849f0d761adc2b041df8ef62a343bf81df15091dee544877b151926d605a89b4815f1504057480b8d9e202a395c72b15191fee4ff8a8c8e131c24544454d8ff615323d7c7690f5d232e3b4877f0eee232c0e347a18ca61e8237cc6d309f61be2219ca95128210cc549473b900a1cea1e2c0e1078923c602488f092db0e944b64945928a2a3a279c6cd09e614342544437886e1332513c6cf025a1d540e146298cc218a2512c1f50f1a071a511c1f503d624ba466c9f91199287e19485e8943712844174a179ca60de2509c4bf0d39282e4a08420941327e42528828840707d40f78a15054a12f4101473b89721cea502c8c104bd280e35686a28b9728e42e54a01884201a44fb49ff8bde1c8c2f849fd878a095a4fbc33f068209424d9ca8d1366172224ac495054d0f1605a80a90d960f124f9c0c51576031a361c6c30d8923c609088f093e30d444a7847f111632b24f4ce3b13b32534727828293af013c22748af8d5a22ba4eacc3d1876035a430cde110c2378a4e9cde115e6378a321c64306dd273625f884e9397196449f89e087571f841d549c781aa174c54249c58e3226ee5948716887b10f454647bf8d9a146c3df4323941e0c8a4dcc12702520942056c0ad150926de15289e0936b0e043ed49b3967213524d8cd030b3e342c69045cd951212942e645ed950a304c2f648338c8a252c41949af9d9619124d6c9570e0d268e30b8a190d3e2ccc351457f951a1ddc2bf499d951a1c8c23e45679a4e159c6818d0a88eb3b0476184e308e9180e68b87371a31066654481d3028d06560ca8199153d03fe07f86031511266e040806892db0e8c12e89a912d926664a58ea4932f021c25449958fc60aca4c9c78d0e2526064c78b2b131125f63b482d98a0a15c2039c07305b125be00182cf04b925b6001825e8bd71f7c2f54025804a03224b2c087018d258e0fa871a92b700c4014814892b32a2407f814892af030c01e80c081ff) (ReplayFast.packedGroup 6 0xe7440384bd16f21c6a59fc621152a24e456487b915b2293c0fa8a230fae1f74160839d1756201c25e850d167e1c6a5fdc52d04f62fe65e0863297ef06bc16d89f704212fd60ef89b297bf0da457d83629507304464d8bdf08fe001454148679bc2378c41a886697e700041a34b6d96da15c2045c0fd01152fc61a4880d18212fbe6ea8bda97db28ec0a64a778c3629da5f5c317179d2fa67188e3305a70b2c1698a9e833f09f40cf4bb19b9a158c5d84be782d232b2103c215040d012e12a804a872b0a942d8407186e60dc41ca807097cb078c54f4be39a722a624a4c447129209425f0cccd164d2f7e6088a8519362a2423f894b072214225eec52319892f6e6f58b2e97b300e40cc4bd79d820e8c7614a9d810e2a72278c50d09e12f5643a838917312f4e312847e975b1c1c5d68a3a916322c45484bd182aa051a377c6ef1c7506567188e3316ce0b4c1658194979f02041574adf921a2b7a5e6cd35066637025e5c9e7166e27aa5e4cba51d852f1e23f8cf8846b019c15787e304692f161be89d913e12f0e5df8a90978311fc31645539c6238cc4438552977f0c5c2ac4bbd9b8637522a9c9050aa50f1e15283c6977718b45614bb99bd62cbc7084bb786fe2eaa5dac04d056d09ee6618cc5032609ec35a4bb39c3a343c3f28d3915321dec6858d210cfa376469a8def06662c946e08687176337541704baf9a6a0cca113c47f19f2342a038c2b9008e01c2108c22704212eb622080468af315e42964bab90d628125d4c08101812e9e36a8999105b20b440c4ba587460e9412e4ba3949e2e863f182ae95bf0eb456f4b9f894220aa5a2c399106e097c1d68b450f8e11825cec78b10810b961728a908d4312dc3504b319c2638944a68b311c752e6e0ed8146973301ec4f94b978a8e095c25d82a6972b24f42a64b598bee17d40ef8b589727079c06146138bde184c5524b9190be0e625c7c6191356261a5c6c5f902392e2e17f82ee970b115c5c280c0971302140604b8780b20e225c2c0a10ff12e0e51c8a331541146612b83318a321be213cc637066218e413c8db88f4f1e9c58c84628c231c943084b818c6a18e22f5c7c10bd52dfe3cb871e96fb0bfc3804167951a140c0b3847c8403083c100898a96f71b2c5bcc6cd04ad23a6474894496ef061c12f4b7589822c3202ec1c300ba07125b8c7d916e11ce617f873896e72a2425289f9083520e61b68369087a20e25b8c9a9130d2da636c8b6896df07d40e1496f995a25ba5b6c109074d0f7e48a83de96d71f845794b698a3613e24b7c95112dd2d9e443825d16cb38c41678e328f6b1f1428f88c10f6a1c4a4b7c47f120e252a35ece311c66221c4b7849e840f081c5a346b58d6a1af412f449589620aac24a8256956f0eb455b4b63949a0c8a086cb63098a040408686a096c7040c08986a095bf1f9c25084fc95b72434546850502ea12840d28adb15be1f1c5a3820511652d8648d884e8317132426a81b703152d7e106816704bd162e2c5825e96bb18dc31c4b5b9342269c5504b139626095a5acc0ff02952d5e24d857094fb0eb453e4b538e4a1c8c3d34b518e4a13f25a5c5ef04bd2d260d882de968f214458888549687292452188da9683130c0634b3f8d96095a3a4c4bb0e91105e366841690cf219c12f4b3b839e078c0e34491839e1242599c5ef066d10fe54a842d087e17ea598c2c51c0d2196392872303e2219412f4ae58e0a1c0c4c24a6f821a1a7a32ecead1d6a29ba21cc65d08712b362168431153d0d961b28a90957f130c02a4a83959a2afa2f6cbff0bd927c65728a828a172b946fb850a92972b345ff89f0848737dc5668bff04850d2e6fb8bff159a0d2a17ecdf715ca0bf21accae506b10b866fb8ae505c10d165ff8acd068924ce5668bff126508fe572823e90332b9440c452b959a2ffc6fb894b0a5518e66fb8638860b2b345ff894b06091a1e6fb868688a337dc22842a197fe0a821b0cdf717fe2b344a583608c6f2ffc56686368c5f2ffc566862e8a532ffc56685288a5f37dc5668bff129614ba4a8cbff12a115e65ff8acd0af1253e5ff8acd129d0d465ff835085272ffc149447f959a11fa293cacd17fe149a336cacd0cd9002e566800b19d23402202cae5080910e65728438965f37dc7004b2b959a3392593cacd19c52c966fb8e029647126c2494b1d921a129c2b84b1795220edc18b83ea8b171f5c3978b1110a1161e2c3858b10952c5648f84b5106d2c4e241861f13092c3e1d6845e961b247c25d884a9617128424d825f09062302584ca95085a11042fd4b07886a2c0a582c10f0732097c10585e496070db41b885fa950f1284543845e95c72a542fd8ae308412c062a084c70af50e6e0d2839a95f308345694af78f2212e44ff416d841a05b257ac31b07d5201e391880681f303ec07c4af3949a24d2578c10310a100ce2fb811d087a29aa016c033005920e607f85c886cb0c5c225408b86d220e41b2808b06d10d4e5498a95085a17ec044836c86632b346fb8bff066218e44e9835295df12bc3d94aed8c5a2bae318833295d3128c12f4ae79512074c4fd8a930e1222624e9c9d31b992b967888a4f1e2519ae5668ce50cd5159e688856695c30e4c4ab8311063e02ca56fca8d10b2217c1d684ff15b72b4c1c6c3a716160e323d2c1d70f492b6649c8ad7888e)))) (q (q (ReplayFast.packedGroup 6 0x6bc0e981c703ea27dc01141738ac637aa0b7c43d086a2be2086c8070dfe1bf44604079821a2a1450780790ebe15143ae85430b2101e65468a85021a1da4282890d15222a2450785c7163a15c4250849b152605cc4a0893d09061b4c2548087028205bc0e081bd0372053420b831701820314261815901ae148c3c5807882e72a4c54a8173034e2b220b9ca8d150a04343b48505121a15c45078a91152a05cc3fe8bcb104a206c40f89ef13ea171c250849b163a1b240d481c10372238c07f811d0e461c9440387bd182a1cbc3eb822d15ca07c427c8a49162506a654686c9141e2a543fe8bcb13f60c5c5498769151224e40498441149e17a426e8a0f03ea07bc32981a889bb137408f81cd03aa153c51d815900ee113a2a7c959023a201c46087bd0c3e1c0c2a74591890616c22a7c4f904ad1376329878b035318843da4173952a05cc0d38ac9152505ce5468a85121a171c3b487710a0a15c42508a9309361b2454a84170f1a05cc60a87fd15b62f2c3fd8a33147227bc49188ec82e72a3420b849b1272293c0d887fd161505be2108acb087a2be2086ca8515222a3470e8a89141e34b4086816f127a24fc54984e11852305c3dc893903ea07bc527862114460494396416f950a04346968a8d152238745448a0f0a9e04346968a91141e05bc3678a85151a243454a8eff0ffa069c60a81af035a2e54270861f0b2205cc5198a3909ba1c7c3c485950b321e740d444dd9a063ab4605416f9512283c5468a850f7207d4282890d0ffa05bc54a844d181105be26e85e3087a1334527816f0c221b2c2a684e089bb2a143fe87b903ea2a34282890d141e178c26e86cb0a9a138226eca8d0a0a1c7c5498939149e13740b7825e8a9f30a460b854b862e1ee40f585e9181207bc3108a9503ea14144868a4f15ae230451187e3010e049415b82810dba1c6c365872d01561f042a585e50a9e054c19585208e5b095c07989fe8dbb049439288070a420dfc19580f70a9e152a2f7c8db0bed06a61f0884e82e72a3428281a9151a201c14185f50bde05cc12f8c0d12e116465428505121a039407184a110be12d418b8175075e15643be87750b22246c4918adf14a61cb21e3cb95097e0f1a308c71f0362097a2f1c7b903ea2a14250817503be07143028657073905be46087bd0c3e1382086ce4719360b5c164866b165633b467d866f18220d245178b2719ee159c33b8d2d1a722a641ad8a8d150a14144868a911d5a38745448a0f1da6178c4a08eff15263a6444f8d031362167c69a83330efe043454685e3150a141420b84830e7504366148bbf182e1ff43dc8db9141624e456581f517ce07bc6e0843d149e18942838ddb10c22a0c3108b250cf618b451186870c6605bc296853105c211943e189bf0219178e6968a911c3a2dfc6148c171512283c54683170bd21ee45428505121a178c36586cd1812293c60386dd0ae2126c2a682568bc707ac3dc8621151a07d45428505121a178c21e84cd149e230438d88070dca12842b845e3862e2a340f585e90f7218840fa8a85121a178c39286110e361c741408a4f1681178e54681eb177e1ff43dc81ef03ea0c5c5428505121a2a4c49c8a4f09ba178c12f87c3073a27d432b89c3108e00244cf4c179c8e326c16b82c90cd62cac6768cfb0cde30441a48a2f164e33dc2b386771a722a641ad8a851d5a2a345448ed3152a3bfc0d38c15177e340c4d88dcd1b72167c69a85630cfe1dec1998dd91b8237bc6ea8b251bd61a1c5978e171c521b043788a1706fa27c44ec8b310c7218d429686330c5a252c61e8c3b0bb2174c23282e11d31302649c8a92980f07bc31081f5150a1414486893514461f8c04382b7050212cc0b787c1054a04345d54b7f951a2a445078a9518121ff40d381ad035e1b3c6038b7f151a2a142828417121a1ea450781690e760d943d78525071a16343fd4c1586261fd42254c0f96360a6a606c71f03ea1eba605ca8d0b3e33b42328e991c8e326c16b82c90cd62cac67d866f18220d245178b2719ee159c33b8d3915320d6c7698bbf06ca36e42928dcd146d30265078c0715121ee40f74c0792e22a345428505082e15341524c05949e24e251bc56317651fee3978b950ff6095a454ca37151906d6544811f036a22a2585c4c716161ef430f82568d231c64348446d88da077c2fb4b41810e0ad256cc11302061a7a4cfca95107a18845428505121a1ee40e281f503be0e342b884a1152624e4527898d118224bc0a08ad9133e097a56cc0870282097c4d281cb09122d0434f4847952a195c41e8621150a24e456c87b9038a293c0fa81df125e2634460838d0ae20504250825f0396211c34f4bf997f214b2037ca95086a10844fb806f133514067608ec308ca0e941d18500957f27bc244472d93de2a82105c035005e026c55f80c6833f020c35a869f098612dc063825f019e067a103c9eb0e5a27d40f841ab8fae081c4c741a98fae2d1c109820b1165018e54a8ac9035206ac0314c03952a069c49c4211842226e2600c9f1165e229645289d897ff0e8c1b646ed862e17a2375c6eb0dda17825cdc17d1735183e3078eb897170c4c1238b8a845f3b0476189a7045e2a825fec3170ab129ae0e781cc8bbb187c2ee8a6a977f2efc5484b798c4224fc49e89411272282c3dc8acb149e10f40fa820d0582) (q (ReplayFast.packedGroup 6 0x2a4c77f8cad13e220641b78ecb06c20e4452340b1951a01e40338a91062e2a543fe86211512074c5078055035e2a4c2a78b9502662a3454481d3141e13ec25484f3010e02dc54a81af0ffa283c05081bb03ca100420684070472068405889f7004502de0e380c10cae02da099c2a513fe279c25e89fb04ae0cdc07f862713ee008a05bc4c3058102c63108a8903a600440178235029a293c460819e80cf2a3403c8a950ffa009c54481d3141e1e5c02a8a9300ae0984094802f038e02dc058807312320f1a02bc1af0f2e27dc01140558c421dc4549402799360b5c164866b165633b467d866f1a5a2a5c03c8a91151a2a24507805500ae250449e893f09c230a444f880d0526340c517859f0c42343c5938d2519ee34e44d88a991a6a0d6c199877f004e1b3c09981a90f71009e54a893d127e13844068941113e1ff474c8a931dfe074c7568e1d1da6008c0fa87b9038e06bc0d6854f025226e42ca8dcd004e36e42b18dd9010e370433f8def1baa2c946f58687165e01bc723823e80af01545468a8900f2074c5488a0f00ae1b3c09987b90c0a07d42f1854a80af2a2403c805704162a5202bca8900f2074c54a8a930ffa015c30283b9035e07d40da802f13ee008a02bca0f15122a345488079152a1ff402a855d1526167c28281d31a5a3ab464d82d705922cac6768cfb1c3a19ac769805703ea1e5c3c387990f72071c61481af035a195c09483170a9e165414989e713ee22b46e68db9145e27ec4fa89ef1d32158c5938e47155600cc2b08cf71c0e3bfc391872500cd015e3108c9b05ae0b243358b2b19da33ec3378d2d152e340c6878a8d0b3e349469c8a9906b6283c5448a9100f22a5402a8a930ee206bc0d6854f0b2a37346dc85630ef619fc6ec8def164a1a1c02b8c29052628bc5938cf7136234d41998dc11baa37ac5978a950ffa2a4c7568e1d1da6391c01186ed06ca0cfc4fb830105ea027c0108eff13723a64064823f0922028423a41a983ea1cb2037c6211d823b0c4ae895f13521c5c47a880680cf291c17e40578a7a178a02aca8d0a0a2434544807903a6283c03389411526227c02a86cf0a6a181432b8b7880ab019c5488a9515262a342828a8900f2074c02a8a950ffa2a4c54481d3023e18141dc81b5005e06a202ac05500de07d43dc81c7035e153c32b81291372009c04384f91646120a02ac7fd1282008a013c317141e03140608027013e130c02a870100ae018420682af01261002037c4170e76120a033ca8d0a0a2a2403c81d31522283c03386cf0a6a1ee43028657025207d45498ac900dd019e544807900ce082c54a4067941e2a245468a9100f214140e98a950ffa019c549821b03ea1ee40e381af0cae04a43cb862113ce0c5c4fb88ad13f620e401987230e4a1bfc04d421b952201e45078a89151a2a540338a9319360b5c164866b165633b467d866f1a5a2a5c6818d0f0b3e349469c8a9906b61ff4282890d03a6086c5468a0f0a0a105c2f18a8900f22a543fe81d30c0a06bc54983b9036a00bc4fb8022843730a418b880d052628bc3108b2719ee26c469a83330efe1dc40d781ad0a9e16546e68db90ac62e546ec8dc10cfa37bc6ea8b251bd61a1c597821b15122a344068621141e2b64120872502821c72120ca89151a2a5440686210a0a074c507816f09ba293c300833f13ee26e4130802f038e05340508401081a08e411a808700f613e429182a50b5e095a10dc57b0942129c120872509e6047438e82a513fe03fc04389e7098603044fd821a84833ab470e8ed308ca3bfc74c8e47047d01be36783170c422ce460282c1073a263438a886b09862eac04383db0a22031c0378097128a10f40a2420b83a61b1a04dc96d1319019e64d82d7059219ac5958ced19f619bc6968a971a06343c546859f1a4a34e454c835b141e2a245488079152a1ff448681d31c3a3b4c3be856b0eea082c0338797151a01e45078a89152a2a4c28284170ffa074c011833f0bc6047c30287af0dba0d1a033cc29062e20341498cad145e18945938cf7136234d4199877f00ce07d412087b9038e232c0d781ad0cae26e42ca89e7000236e44fd89ef15263a646e085610a9e27dc2838ddb1b9a2c9433d8563092637543438deb0d122cbc70b8e290de20d542ee809b0fee11fc7238aab142e1baa04dc10d035e27dc3108505013607d431080870e1e0304460898d0986097c0e586a2813713e438b8257149e13b419b86f5041a2d2a033ca89152a203431083170ad61ff44868a930ee206bc0d68595172a1ef4310856b1512074c39284f30e361c744ff8a4f1686021c26188df0182031c03381bb01362e1a3dec7bd01ca0dfc4e18ade8f7b188448684dd149e2d0c3f3882f13861f1c352825f085e072c04387bc8dd7381c28545dd89e616d412b83370bba10d437547bd9742262a3b8c771180a1c6c39284dc8ee3074c29a86050cae0dfa36ec02f0369178e39d83c68417283c5448a8d152201e454a87fd0a0a24340e985b113d6195c54989fb038e14d40fa80a1035e06b41058a8900f2074c0e381f50a6a283c5468a950ffa2a4c28284170352098401781b5078d082e18b880d092218842a78401081a101c02b81a10b2a2e5415284a909e6021c1058199033e16663e38859105d16564a18b7c8a9f1fd40258bf689bb06c450241a98a6a) (ReplayFast.packedGroup 6 0x3b4c08f80071512047c4438b6515cd001e0b88ec11d86119404d89ab12da217c0038b4700f611d43f18093055d05c634486c30daa20647658eb91332285c71f8e291c2a2c946f78dd90ef62a6469d89b119ee2c9c51785ed02ba02940cc40b795262a241ff83e900d6074c08f8c15127207342208be4816319fc2288d031a1e167c6928e9915263ab470e8cf7136234ec54c877b1bb237bc5928e151c521b043618bb31a6a3b04761833313560e946e086bd1baa38fc6f58a171801026e232822f10be12d45b04067966e326c16b82c90cd62cac67d866f1a06343c2cf8d250cee283c3fe8a93062e1e2c160839d00ce30a41498559145e36e4593867919ee02c44de80b7062e15641768aab0f160b0426184fb02e2026c60241718f161b243e2851f0e4a201c3e389530bc902de25e84828163283c59b831715260b8c03385591b72340c687859f1a4a26c469d8a990ef62aac703878b0582130c1ce86211c8e3bfc3648e991d5a387476987b5180a026c0588dcd0ac62e5425e8dd90cfe095c6f784510c262a94592849f1c2a1a2471486c31c7e285c4cc8eb90dbe206476584650a021c94067896502e102c63fa8c0481371b2427d81bd0ebe265c0604067941e25c202bca9100f22a2450787fd152601ac546805700ce026c18b8941161202c405b856319360b5c164866b165633b467d866f1a06343c2cf8d250cee30a41498a2f164e33dc4d88d3b15320d6c6e6867f13ca27ec77f8e991d5a387476981d3023e07bc38481cd17aa06b40d78b650b2a36e43bd8dd91bde2c943438689033d02de1ff83e9157a1fe406181e7016e2a7a0cfce4715561b0c7038e151c5238fc50b89991d721b7c40c8bd71d9502c654680671522009c03c8a9301362504584893d00ae1b2432b82ab09f6067c5498941161224f415584fb0cae1b2403e80b0833f2a4c3a180b100fe20e20aac2af12aa1f8c13e83ad10a102c618b8a8900d6074c3ae81ef016212a40e681590092021c0a682db0f2a02643fc8701012604ce03082ae816f0bd43f8406b87aa10c4035409b951a019c03c8a91062e015c50780270ffa2a4c2d88bcb13f62e54155809b09f6098c18b86c913ee0124058409b951a13ec3648a930eba1d0c0f784f1095200cc41c88ad0e461c14381809a816321a43ae8996811707bc0e6406b86020774147406780ae2a3403c8a910ffa283c01389cb0d922a4c544878d00961c7c0338941127a120c58485470556098408f81d313ca022c4fd82610ffa2a2418983ff07d2305460281cd02aa078c0cc814b147a00ec07d824f054e0944257806b0c220014573408b89761ecc2d58b470b1625cc0d84067951a009c0258a0f0b6215341554057951a01e45488a0f004e2a4c3298ac50f16188418b894105820e742618057097a120c0338a4f180a13b4219808b010e06f4060406789f618843c586c90e26147c09288070ec21b942f482e900cd022e27d86c90e3a17a44038067921e083202bc93d0c42012c57b848280ab2a4c06880d301160e22025c5170df1009e03c8a8d1512283c0e9804b004e1b3c36685350f721814241865703ea12f416040279a5a326c16b82c9165633b467d80270bda28bc5938cf70ace34e454c8a8d00962504548889f136234d4199877f00f21ff4335866f152e0d6c5448e1d00aa0ee40fa802280ab250454a889f0b3e340c3fe8e9915263bfc6968ead1da60154614831711e60d1431686330a5a370c2838ddb164a19ec343806703ea1ee40d781ad0a9e16546e68db90ac6375431a8deb0c722cbc5988e131c2e38947148e410d820d541bc89991d721b7c40c8ecb1d823b0c03783a50746015a033c7fd1282008a02bc0870712031202ac9410f2e008a025ca8900f22a340258a930d9e14d40e986050cae283c59f404b951201e4489804b152a2a4c0d38ac880972a345488c9b05ae0b243358b2b19da33ec3378d2d152e009c2f68a2f164e33dc2b38d3915320d6c544807903a638745078ed31a0626c42cf8a951a6a0ccc3fe877f009607d43cb87870f321ee40e38c29035e06b432b831711e616541a289e71b7218b44fa89ef1d3237043198e47182a2aac2b085071bb614b46e68e07164a19ec31a85310ac6385434386391bda38a43458b2f0de21b0c59883790a15012e0338d2d19360b5c1648b2b19da33ec01385ed145e2c9c67b85671a722a6454689b11a6a0ccc3bf8a9100f22a542cf8d030cd619bc54b835b1c3a2a245078ed300aa06bc0d680b700f22a445468a950ffa18845448a9300ae012c2ce85970b2602c41d740b7985223cc2ca83451b722a4c3168dc10a9e18cc2838ddb1b9a14b4592867b0ac6375431a86871bd618e45978b311c26385c7128e291c821b041bc837d1dfe27c472389d8816313ac38e40679a5a326c16b82c9165633b467d80270bda28bc5938cf70ace34e454c8a8d136234d4199877f152201e454a87fd0b3e340c335866f152e0d6c6098a8903a638745078ed300ce30a418b88f3068a18b4319852d1b86141c6ed8b250cf61a1c05881f50f0e1e643dc81c7115a06bc0d68657025226e42ca89e7000236e417689fb13ea27bc5498e990a6215842a789f702e61a246e68b2f0ac618d470b86391c522cc4378837906aa02dc28187250b6a00cc2ee8493103e2aac2f240b79d3226647568eb90dbe))) (q (q (ReplayFast.packedGroup 6 0x343c6928d39153201e46148293145e2c9c67b89b11a6a0ccc3bf866b0ce22a5c1ad8cad0c4a1ff43108e991dfe3ab42be8ed3150a2a0c48685050c5a18cc2968dc30a0e376c592867b0d0e391c5df8db90a6205cc5978e170d161b0c17086cf182a373443985630c6a18e4709806e834325045268a8d127a1ee41708a2300e6140c27d88d91336120c0d0820280df38ac71f8a1713323ae436f88191d9601bc28a846485c325045268a8d1526282c3dc8acb087a288c46185e0847f18845b142338a361cb2112c0d50191086e50b8bc48267069c0f5409b949a1f7c49e893480f3293428e8797009718844974007800e2a52023c8a106f1001e0998a8d0d92012c548821b1526001c11f8a89008e0f9c1fc806b16121fe40b540479522012c18b821b1526001c099823f088e2a345448a0f0ca61ff40358b090bf611dc2fe843d008e2a24548821b1526153a023c0470baa02143f182250c0e01e404d81f501421f4c2618457170a01f402a4047887a1ff418b8447151a2a240238225045608cc17082ed0ab21d1c02185ad04fa123c4fd84fc85c31ff4329831713ca27ec2478042808f1e2c21e87fd0ca60c5c1598047055e01e404387cd075a0d9c17685590ebe0b843ed89fb11be13f441887c107e50d9e21e80790ffa194c4f289fb05c10d764ec89991d420d621a3c97b12ea24ba0b5c16b02d2032219bc1db03ce0822021c389037a0b6c45680c900860972170ca89091e1e2c0e086210d3a1a9425b819b0aed012e10d8a8905c21bec02542a7902a17fa0a5c14b15660522025ca8d000e04cc54887fd054e0b841fd878d0096283c1c28b95068e1e3438f8bcb00ce0cdc4c18b46868f25e44ba8b49168d0cde3c6844717960c5c03382af168e021c4bf892e85fb00ec3f342e1854e283c4b842cb945e2c9a153c133151a012c5ca82aa851f37b4597424184de22c211fc3351525086e54a8a8d000e04cc549823f150a24343b48505088e086c36786d1082a109c21e84b30f821b4c3e78b56843704cc0038a9104820c5c2238a8d152608fc542890d0ed21414214821b0c0217f43fe87c7087a06e40e085c9128a0a0c07f82d50942043c46f802a8483001c2238a8d02662a4c11f8a85121a1da428282410d9e1b4420a8427087a12cc3e088210f9e15c2120c00702662a445468a93047e2a241eb8a850ed2141441c803306e6111c5498a85121a141418b82b300e2000c40387c711fe11dc2f241e3871227ca056c073015902ce05981e2847f0cd454a405b81a62a4c19a8acd00b504ce0998a948473167c6904235844a0aca117c3491226304210dc601085210f425942118f2e29da105c317017a0aba0f1cacd0331077661e80dd187506d62148e0683530c945e74133800e0dec44f8132834314d449d81b48267001c1c2837506f6111c64d82d7059219ac5958ced19f619bc6968a97151a38745448a0f1da6340c2cf8d0f1a4a34e454c835b15220c5c3fe82af008e021c0d0880d195a07746e68b950ac606a433f8c29052628bc3128b2719ee26c469a83330efe37646f78b250d0e2a4c74c8199086a381c70a8e290d82391c5df86c31b7237046ea8deb165e38443788e25142e266477f83591d4227645988e3b0c722d9409941a1800e0e142238a910ffa0acc681837506f634b46768a8d1c3a2a245078a85182214144868349145e2c9c67b89b11a6a0ccc0d0890d0a0a0e1422382b317d60dd41bd8a93033210b4218843d086a178416583e50922049c0da41a19b9a2a4c0cc843d086a178416581a107ce0fe408f8b3b159906865498a89033210d47038563172a167c6968ed3035230a47238eff034104ce099863483bb1884549854f180a288c3dc41b58a4a08420d4c9710f2e0a9427d86cd082e008c542419983322a4a0d0ce9919360b5c164866b165633ec3378a971a1e349469c8a9906b61dfc6ec867b1bde2c943438e151c521b043618a9318220a4c5448cad0c4a2a0c31686330a5a370c6ea8deb165e38443788e25142e26641ac8ea113b22cc471d8639110e2d9431a81931b7218dc1eb8c3d1876123c06e8b66833f051c4ac8bf483330db4567836682ab0d741ac413383262fe2003c0071529026e0428b8909860552003c007089a300c54940798a0624144a2406790360eb43098b9680af149445840278fc62d1a003c02700f22a4474c8a931d5a326c16b82c90cd62cac6768cfb0cde2a3470e8a891da6340c2cf8d0f1a4a19dc02b8eff1c8e019c0cc802700ae297c52e8a8d0d922a443fe878d0096001c241813306520c4c04d4133951a009c3c686c90e3e01e454887fd00ae2cdc0258007090624f449f854715de09844de8a9305c60bb42ac84fd036210bc5278c05010e04cc16d419998520c5c47986ed15560d9414985591c0e28bc6dc8b270cf233dc4d88d3b15321dec0cc81d3023e1fd404541999b9a158c6ec867f08a2074c08f81ef115a05c43168631066637046ea82e11d823b0c1d183a5113105c664d8a891296057460980b7814a053204dc4bb0d89001e0138a910ffa283c5e58317151a009c6768a9100f2015c0338a89152601ac75685e905d2156417a8e071b7202dc6e68c9b05ae0b243358b2b19f619bc6818d0f0b3e349433b86790ac619fc22889fb0f1a1b2438f8e471dfe297c52e8a0f0ffa3a645498e1d1512) (ReplayFast.packedGroup 6 0xa220dbc26f06c9068624181a082b305645464161897a1e2c353415995220c5c507800700de101c216824515220ccc5558427141e297452f824d166e06dc54981f70bd202145c489f302b2058419844278d920a2a198c099013a0532145ca5d14be1f843fe8a4d066226f42138269036218643c0828a884f117c07787e705fe08ca198c7fd17962d8c30c833116c618643fe8bcb13de27ec52687e1131e297c52e8a95103a117c48b84b103e2109c2728485065a1d8c07f811c884f097c3e485030e7a1e04454428b930e26941f0426990b2217c1cc825f0f92140c3c0894514660f820dbc0a30fc21ff44398ab5097a124c42c885d07b2205c408832915561e6c13489a307c215540db81cb14820a2a199ca0f000e01bc5ca87e10da6109a198c85f10b22054407879a865b2f7c549424d972a1f843fe891f168e2c34198832d1096217c36984830c262c541cc85130a06134447085e71482170a122c42d000e01bc5ca87e10ffa2a4450789cb049a0cb412281f70666028c130865b09e6130c18b8b8886671ff43f08b9513960cb4548824504ae1b4c4da87e1062e13c2122c7fd1396194c4f282450146098425e84f2848b27d432987fd0fc22e541968a9104ae1b4c27d8245136a021c19984c3062e1e3a199c7d308be0f643c18793102a203c45c833307c113ce2d5845e89e3021c0fb80c1098623641ec4333946622ca196cb0d0a31093600387fd1c8e283c03789cb085a373477f8a951d322a4c5ca87e10ac62a44203857d19360b5c1648b2b0cd62a247698d030b3e1b24338842701460f1c1cf892d03a630a44fd8941065a23cc1498a2f19da09345938cfb19ee304c2b389b1129619dc69d862d153218c41ad83330cfe1dfc6ec8def164a1a1c08f81ef0e12073441f8db91b8237546f58b2f1c2e1a2c361831703de2a2408f8e471d322a4c75687bb1c0e38447158e3f142e266475c86df10323b2c4568bd500361052216c26f1161022618d8a95152601ac3f882f509c210b40cc80890bf513863fc8b93153d13763e3846110e221bc0f8439f85562a9c4f2405581a2034c3fc8055159a0e7c0cc44b38db2146c3c5829684d31e0c30b426784ce09a41714063849e018a257c6590cb60682203c06f000e2a1420385430a8a120c23581a0880f283c003806f172a1f84542890d080e126c03f8a8c89572d6c76144a98a3a264a24ac45f103a130c19480c0849b2a3428287cf0ed21f8452686c90f7e101c0198839055612543b088070dfa2dc2016c24d005911ae30f8b62884f293458984178a361f6a203ca4d080d048617081cc805b0484016441597923b02206c9a11d85102e48885ca880f2da4589404b949a1e2c02544018f161b243b0432d8ca629343c586210d4e24bc25e851b0905091628787da84671bb45484215949a1e2c3108233125d04566908aea821f3b0476189a71d8611942e789a10955037e36a8def10322c9451840938986030203fc97d150901be544807f00de203203fca9500de01fc544811f08d501fe54a8007149a2a14544806f023e283c5488a8d0a0a07bc0e187af0d9e08545428115127e24f4003890d151201bc5488941151a14140f787af065a138424681d5023e070c3678b3b149a283c1948c150fc201fc5c783e5034901fe3fe8a0f00fe021c28a851b10d20eb44c0407f8fc207bc5428a8d0f5e1414549890d048a07bc5428a8d0f5e141403f810f15e101fe549816f033201fc58485fb01260ab454f80df0f2909162b784a1073215440758a69168a10d44d48198842b085428a82450e4618642f881b30fc2261a1f9c82f169a209a1f2c43d03310cb654287bf0ae2126c241411595222a14544806f023e001c5078a8d0a0a07bc0e187af0d9e0fcc2008115042a145412287230c3217c40d98aa2848b30543fe83ad103908563678a4d053630543fe87e1103a2e4447041158d9e2a34526840708160454526870d0819045614d8a8d080e102c12286cf150a1414526811507ca17c42fb81a101fe0cb451c80f70429103646a898488170ca43678a4d03621f24205808711aa21a453d89850986187c55b440b949a1b3c0d881150e31101e3678a85151a141452680b5024a0a6c08a87190be217dc12280ff065a28e43488215881616c45338a60822b0ca45428505149a2434390811509420e6440387d90f8e263c4598a39123a103208aca850a0a24342b78215022a040c2ec89d7080d0856526880716a61f643e3860b0ffa263c10a882e881b245c24244078ffa117a200c505149a147420b859b0a7e24bc30f81a087e72a145468505121a1efc2b8849b0342187c5b143e58c3e1b2c38b43db93ee10821e3c7e116e90dce21a842086db0cfc54943678a36288a145ca3305150bb6549843514150b863fa82e2847f1b5441641a1954e17ac12b4079921a27d403c417388fe18aa03cc77d0b9501be6968ead000e15f464d82d705922cac3358a891da62a5477f8a91047e250444f8e99151a33b468180790b3e33ec3108c290ce2343c18b8293152e34943fe8a2f1a722c9c54c8cf706b626c469a83330efe05cc7238bbf05d21bb46dc8e07121e37040d085071bb61b3c60a8b250cf6373443986871c2a158c6ea868b1bd61b0c5978e1100dd05ce6968a95151208fc4a0889f151a167c6818c9b05ae0b245958ced19f6)) (q (ReplayFast.packedGroup 6 0xdc454983d7035e2a34282890d13f628843fe83e5037626e4114887316a6293431083830cb60da438b86010f32021c21e84950bc20e6c47388da87cb2a541b886b30ffa2a344398b53149a18841ba83e508d906d66968a89152a2a342cf8d0319360b5c1648ced19f6343c6928be30ef6002c338840506e2381c6568cb718260d24312838d19ee26c45d78dc10a0e376c203867b08a22a5469683711c0e391c2b186b11d321a2c3618a8515263bfc6e68dd517b606d47088e3f142e196c4cc8c2906b223cc1a28ea10a3218e2358c26f0d6118e64ec86351c7618e432044d98ffa2b7a1b4ca8d10161f2456f428985122a5422d4289952a2a4426c8675150a2a545468505121a1b7435987fd152a1b84546887316a60dd41b480ff0bea1b3c29e40ad8cee02b20d1c1b303460a221b8ca93066a10d423b837103311b865498335160d1b7e09482db0bf908a612782288dbb2a4c19a866a836b2a5419a8e2b1c22111c0da462b8b3618aa09ac13500e11b6618b85e88da7263446087ad04bd1b1e70380b08ceb001c58b45199a061462272ce3b129a2d94272863886af12fc33a42dd86ae0b72313ca93162e01bc19a86270d67124c29e4627951a2c5c54987fd000e21cc03783350cee111c11985fb121e10f423144d9962e01bc26c86270931136626c83648d6309cc171462795260cd43fa853c89b3391c5498b1700de0cd431384d9086a2c0a26cca8915262c5c0378a8d0b3e340c64d82d7059233b467d8d0f1a4a002c33884d91a5a2f8c1ad8dcd0ac619fc6568cb707222f8467b89b1175e1dfc6ec8def084a03b4003857d1da63a6470384070d161b0c35881f50f2e1ee461481ad035e0a4c4a186251b7211fc6e0862d1baa2b0c29686351c2218e471586411c7e38ec50b89d913323a8477f83588c4f2c5c0378a8d000e1ff443986268d630cd4405853c8c4f08cc48786b089b31ff41b28b17000e283c037826f0f16194c26c8a8d0cee189c358ca93066a08cc33582fb08c5189e1838232866701ec063420d951a189c5428505121a08343b485e507360ccc5434691950a05d4250858a8d0f021c4f946798d9214743c68b4709d61c622f2c5e5151917b61d685ec88af008422b40338a0a1da401942cf875a097c00184b704ba214416789948cef1e2c364859a815b189c1d6845f096e097c1cc846315a2251418380ac8cd710f4581465b923e1f4231bc59f15d518ce25e8a3e8c630eb42c5462b8f921772313c50311d1185e0d781ad0ded12d61d6872f096a0eba1bcce3b06f1184e08d83788c0f1d941d345ff8efe37622f6c4b710a1179628287690349166e30a87230b35178e52784288bbb0eb441b84b708bd12e63c5865109720b022e5cb1f0e39170e5278a010fc61c4c04382b68b6b0b6c0e981cc8b5f1b24403811c8b5714143b489b28b4f18ac11c435f8c4223021a7c34f06bd166e38e8b1f0f61165e4d88bae8b2b1ac43598aa08aef2a14486849b00fd158628185150bcd0dee1c1837b0bf9157657f84208aab098c4dc408b83a6047c045454f852618922a6cdd90a9737bc203454985b6073229fc6c914f114f622385fc8a5b2f6c14788350c6a180c5614519951a33b42cf8bba8a27102c714450f8102031a02ac0551525142e261869e816702cc54940859c5638fa032c08513e500d601a8064832f330c0cb8cc489f314c42b18bda80b7033406880cf00b513ce58c85e489e3150c5b444ef97ba330a272cbfb0c6913464dc81c6895f330c35a8cc489332a44189844a82db2a3c370816c840702ac0518202892730545484485927e1b44309447b8ffe14fc3a4435b8cee0d6a216ca9706b5109e33b8678880b2a5c33c4357880a0d5a1a7c405069d1096592868688172c9470b4407964a3852197c32f16550b261648b2a873f34ec54c438d999e2c9a199cb05151d0b861708a9080af015c548416782ce2a3a198c47d16b10a9e37a8a9482c3196c0b0428b8dda2a42134cb1d150909362128a948337066c544424581da29a210ac0a3093102e605c80e10b4d06de3be840a82b31b3c39f4155871a2a1208dcb31126d041650b8e25133238ec0aa40898906095c19686cb01fe2952037ca8d080e283c003806f02b2046c08280f30fc20f64402845f0112196c05580a301521d7c1948aab073e16c440a880f12820a9c45d8b1908f5046e0448063152502260ac806f020a101c507800702362a342038a0f000e01bc0ac81051512152432d80ab015208543af83ff157a0fa45488a0f0b622504044411b951a03cc3f083d9123a0ca4402845f149a02ac05180a915221b24555828b073e27d413487510361041603781590ebe01bc0ac8a0f000e06dc203811b0ffa04145488245049a16c44f2831712822aac153cae3087a0a9c4a288bb10390936037875d02b10916549810500c72a44458825500c504160828a8c836f120c25785b0820b001c5268a0f00de056436487fd0fc22e5458981250536041452e8a5f0e9e1f244978719075a06dc40e845f122e07c44f78bcb12c209145a24105800e01bc5078159149a1b24092829b0ffa04141378364820b093452686c905361ff43a0874b0f9224bc38c83ad0e421c9c40e845f122e247410389bf12c22d14082828903e213bc2e5424d93ca27d44f787510f921c641d6881d122e24740f84245820a) (ReplayFast.packedGroup 6 0x20e16c8a8480e32a4c0da8043010601c450e878b0ca62a443108317065604bc3e6871d0e26156450e8a9506ae301452486210f16194c35281ed04760e743fe820112ba25cc54688070e4a13ac3e38461110223dc27e88eb1025080632987fd15220c5c3c586a709861884352839d124e2b1411b89f504010cae0da804301061e2c1f28a1d152601c454a846d08b207fc24184b910f621f4195878b0c422a341ab851f0e261c94290446d9522194c18b8a930f161a9c26186210d4a0e740b087fd09061cc45e5822914be297411b8201180911663298a1d0f162a54114849318090d5e2498c04845b2a34676828906ad08064b886210f161a9454481bd0ebe07040dc85e90182255c546890f010e1f3438e84eb03e2201c39282010a461cbc0a6822d1536171a038ca91062e01c21cdc1770b550d5e6dc8bcd0735020e0418bc2845318841bf819b8e26066c38d4083836a2a541ab8043143a08a4544808303ea1162041c3e50582020a22cc4930f710f964698296810718840418a93180a251c389871b025e16840a8887b0a42116443f42299b7234b4546859f1a06326c16b82c919da33ec6878d2517c61dec0058671080a0d5c0218a1d036a32b465b8a891b9a25c42b18dd9185219f46f78293084a18941c68cf713622ebc6e08e4704523b4c3fe8eff15263a64546839b045638721cdc5631bde37346ea8bdb081638a436086f106aa36e47568a17176227c47608ec313b226a41d1811b04f611b41a34357977e32b40da804304523b4c50e835704de0d921abc6550c9e0e0470e8a911dfe0e6c3cb8c29062e0d5a1cdc6550c9e0e0477f8db91a5a340c64d82d70592002c546859f0ce210142b18dcd0cfe33b467d8d0f1a4a2f8c3bd8dd91bde10943fe8e1d1c8e2a4465b831706ae30a438f837b17c233dc4d88baf1b8237545ed840b1c521b043788a1706fa27c44ec811b068e146423f8625069230443dd86c686f70e443fb863086af36e46968d0319360b5c164800b151a167c33884050ac6373433f8ced19f6343c6928be30ef637646f784251c8e32dc1498625071a33dc4d88baf1b8237545ed840b1c521b043788a1706fa27c44ec811b068e146423f8a8307221fdc3dd849f0ddd0d1e6e68563170108a61db836483370544369413590c62192021cbbf0085022612587388087010c54a845b1525020e548831b0fea0faa038c3b705c5010e04180430d922a32021ca21152a08a40418653059e04d454681b5150a2a443c58447062e14f4300843d00e22a4c0e08a8903a6194c16787fd0f1600040ff81fd05b6249c4f087eb005e27ec3a3814d091e0d5c2d6890314c6010a038c071025e048c04489fb068e249a044c6530f160dd41a385b30e8e20e2038ca21152a08a40418653059e2a340da84470c0210f43fe822b0f1621ec43e832b00e227ec49389e50e8e0d5c2d68521068d01c6510808315261e2c03884bd0c4227fa038c08314422a5432982cf026a2a14548853d03820c5c3c582570c361a940cd8071011104d60418a8d0d922a3428280830ed206d43fe8a91152a288422383170a7a08ac30081c1037210f42f285ad0b922b7c07f89fb152604d441c436995220bd418885e884532a542238229035e06b41aeca910dee0d92041c0830d9e0dea16ac6cf12722a4a169c939152508a657e85fc8107020c5428229152a0b4c19a8a9285a720fc20f42cf866a2a4a114ce4719360b5c6568cb70106304c1a48625071a340c1648cfd1a1e1f94005866f1a5a2f8c1ad8db90ef6158c33e81b5152a288454482411b9a37646f784250ffa08a41db836484533b4c77f8a8d19da167c67b89b1175e37046ea8bdb081608ac70e8e290de23a641b886c1142e0d544cc8e0706b238447508e2504522762115c8c911a6233c46880a110a908a62728e3b01da039c24f408381062a4a050c4eb137618aa041c1b5152a020c5468a210ffa232446984471272233c46884930c56215459483e481072a2454a8a91066a2c5c22386011c8e158c21e89391c3a2a342cf8d0319360b5c1648ced19f6343c692800b0ce234b45f1835b0a0a0dc47038e991dfe3b4c6568cb7062e18342498db91b9a1dec33f8dd908a237bc2038e290d1a1b0c1cd8a951522111c0da8a21162e24e454483350c02124c6e6860d1b720c5c2f48e470ac61ff421e8a8d0b3e340c64d82d7059233b467d8d0f1a4a002c3388d2d17c60d6c1b88e071d323bfc769890d195a32dc44182d506ba18941498349185230443cb84bf014a020c000822b04520acc097890111fe15a44a98369059d020e54481d3066a111c30084310dbe071c0a680a101060b4a1cdce3315a238fc50b899906b20e1475082af13b2021c71d8e251c222f6c6ea8dc1175e26c467b8be1071a0e443fb84af0c4a201c2f3839b052512460fa87b888db11fc28c445b888e124c49c43e589d61c5a1cdc4c718510da64fd848e86bb387433f84510b3e340c6878d2517c61dec6ec8def080e38a434686c3071a33dc4d88baf1b820e146ea82b317b623fc70886f11c4a285c272835c85a71244169838505650a2667b89b084531cec1088256836b08a40da8a89152a0dc43134229962e01ba0daca8905122a5454983d71b72116c33a8b171da615f40da82290d9e14f2114ca9508b614f45448289152a2a4422d8675152a))))) (q (q (q (ReplayFast.packedGroup 6 0x19e58b8007141e00d44fd80711512010c54983d702ba33b45468a91141e3bfc769831700ce020a0aeca85121a2f2c49f81ff0f9e2a3436480f70f86120c097878b067a10bc5a8413b9bb2057a01ac7fd006904260f78ba8815b1d743af89e0806b2a3454a8a0f00e200d40218b17015a2a142828769121a283c549810901ee04ec241875d0ebe2782084c5c700fe09a4084816302ba18840a6819f12b206e421e84370b5e282c3eb8a0082d72a1425085bb0ae5057e70e820081ef2a142a28576811f0cd4584405b8e8e1d0c1fe4055919e234433c4035808600d41fd8a8d141e01c40568a91162e1ff418b8067152a00d402183f907ce016c0b54035952a02b45488369162e1ff45498a8900d6283c0388043151a1b241b2831702be1e340338abd07d20ffc133825504d6015457d89f7010205c422082bb05a20b34047870706c603f412e8389006901561a98055153e28ec0ed81e7041203dc065415f95220c5c54a828b06ca0da45498a8900d6010c0f08abd07d20ffc12a84e1161227dc2878ba9013a02640af8bd083c30d9405687fd141e01c454686c903c22d3c52688d3119220741d5829b09d6130c1d687190a06179c0fa822483c3183458b8eff00862a347698ced010503be52687c903620eb422f881d01de12c4194825f0ab217a43e3890f105d05c63fc8a9f03ce032a07bc72901e3021c19e40678d921e3438f80f1040e019c2ce80f680cf1b243c6871f14be297459b8067123616942d4842f075a2d1c2c587b303da2f2c4f781e080cf2cdc52e8a5f0d921e3438f8171025e16841ec884f0d8a07f40338bca840f088c48d85a5124610bc1d68b47067a081c4b989770e25088e38f8171096a021c2d081b117460f620f6c48312e625dc14f40839c3a340c64d859f1512222c61482930c522f847568e99152633dc4d8811f010507860f8833c81ef1e34364871f02e212d42c7848507b207f42a340ad81ee2a140218b17045a0f9c1fc8a9500b60fec5448a8d0dc22a4c3fe8a0f00e20cd4003866b015905c621784b481ef08b454a8a8d141e01c43648a93066a1da42828375107103ce17a830d0bd100ce0198a8c81e323443f08678816312842b940839512074c00c8a911b9a36e464d82d7059233ec6878d25073e1dec6ec8e47001619c421385630cfe30a418b81ef11e60a2c4568171082a18b4575820080eb2a146098ab880e3020c021807107f62a343fe807507060b54115407580e22a4c0218a95059e2a2454883f907ce111c2fd83850862123418b82b3039e17a403a80b281431b3c3dc4083808601c40788a8500860fbc5468007152a2a241fd87fd0a0a2a4c19a8375149a066421e8435128a14f445d88c30d9e2074050407180e209cc137844a80e337347238b171da608b46768a8d1512010c4458c9b17e218a45f08d0305ae0b2467e8d0f0fca002c3378d2d17c60d6c75680830ac63a6407b8a850a0a243477f8bbf1b7203cc23d816900e202c47608ec31c0e26ac4d48885091a131c0ef83a70ade164c2a840f3950a243454685050ac61ff4544888b19362fc43148be1185207bc24681df0f721b3c0f68a4d0fc205a424d85710ade03cc22f884b044613ac42e891d118e1c642fb81e1147222a20f6cd2d151a33b467b89b1175e36e46e08c11150a340c64d82d7059233f468787e517c61dfc005866f06b637346ec867b1bde10947238ead151207b403885191d823b0c4a589ab135214220b4c87710f229343f08b1281ef2a244894019803203da09ecb4f155903de00b801b10e903d66f7842481072a4c07a808310ee21e415240838086020c5448a95066a2a441fc83e7023e111c2468317167607542f480b300ea0e1415c40f59512010c54a8a8d01060fec1f783f907ce2a4408f800715260cd40788a8503de086c2468b3b0f5e075405987fd06222a144868a8d0a0a2a442f482f1088e03d421e860081eb1cac0d28945075a22ec45f885481e32a244894083810609cc13783ea81071ff4546822d00862a2409e887710f229343f08b1301ee03c407a884b143e244c246890f010504f66968a890086222c64d8bf10c522f845468bbf0ac61ff41168e47023e3bfc58b8ed302d20574342869307722a14608821b0f5e04f44fd8a85121a2a342828dcd1b7233b47568d0319360b5c1648cfd1a1e1f94005866f1a5a2f8c1ad8e471d3202c40388e071d823b0c449889113521eac141423b8a762a8211bcac30b3e2a32116cb1700dd086e0f78a26840336e42b18dc11bde10945d841ed9c3a36e40f684f90a261a320f6cdb909f20d1c205811b1c521bc410d413d951a14142cf8d0319360b5c1648ced19f6343c6928be319ee26c45d7877f001619c41ad8dcd1bb219ec6858db9145210942b18e1d1d322a4c75681ed01623b047618e07135626a44498509027a0cc44038dcd151a167c6818c9b05ae0b246768cfb1a1e34945f18cf713622ebc3bf8dd9151208b427584a706a2137c2dd8c28836b2f64544413d829a256452d408383be020a038cd0319360b5c1648cfd1a1e1f94005866f1a5a2f8c1ad8a8d19da33dc2cf8e4703da2efa021c07100861b245464043836a010c0388a890d9e124409e8a1d0c422a3436582010d9e04f450e8621054a1bcc6028a9284030b045498939149e1bcc25e825683db37346818db9146d) (q (ReplayFast.packedGroup 6 0x5fe3298a1113c100de384817f076a00dc0a643c9921a0f22208c4ff02a90fde1fb825e86e70dcc54a43a9886a0ea214cc21f0531100e3ee84030821139612b892b07cd08765498435174a08741ee84e181fa097210eca93043a2ffa26ec9d317b513462cf8ac28753111c1d44449888e11220a8c71b02a21c4a260ca850f461ddc2828b2103cd12e65448ae9091d0b061608b6f125d12c640383990ac2097a1dcc93d077112be38f81b105be162a255ca4d0fc2261a24dc7970c42178c3894289834e2a3467682888757186c3c58807075506d6544811f0369123e544863f115e20ea14aca8f05f60a52245c1f50f16071a206ca4f0c4224ba07cc1ad01f10d0e3e483ac86170d0c548804104b60c2c549434395220964020433b9a06167c576430b952a0b6c2094309886a2a52125c04501910576125815c84a30d0c1b241e186862a52020ca9108aa0c5a01fca95007e069c549844d127100fe54a87570e8a1d44095848f09362a4401f8a95067500fe542854117fa10340f783651002096412d82db03c207545498a85151e2a34282831706722c246028939084206c4222843d0b5a172456f80ff0ce6094403b895b061228ec185819f008200fa128c48b018a09440438623125d12a654882530931126e1e68a9286870d0c12c825b05b60f52247ca91152a0d9412c825b05b6104c549433b95220d9430b808a84a3094419d80f888f7187c52a86e90e35106642f841888db283c4f0446183ea07bc3a6445983be074c20d443b93b20b1471d44378c8e1cca211ca950aba1332088c62302221c4a132c4a704ca20ba20bc5cf0411103618b85e887ff0c5423440838882020a0bdca8901fa05ec0a5430386920c0a1fec93312962a221fdc1df0ed20712197c32f19860b2416b8c9b19322b746624309951e243c184412182422a420b6c6e902d9088e1118a8c8123024454743f98232238a15cc2ab057108e64a7823885b3253c16c422b81ca08aa1fbc7b715110e9e07285ec86eb16bc5464337874e2a12070c0e106e9028e0518336868f028c1a343e986722504508845283af06340eb40f381e62a421f3c6510c650f9643c841687ab14f454a43c78f1a14fa1dcc8770bd50eae2e5871a83fb07d40fe432190f213c200dc1ff0641005e00d801703250e9e2de86068287050c544439b949e13b2181c96f06050e1654489f9094a108a1baca890a6e27e41ba438390360eb440a816486a70d4c54643758be617321b8c4c315c10d8e50a8b0e86af0eb45a3435389fe0fda1a3c805055628fa19bca0f078d0ad615a89e48667250419c8a0f124d0cc60f886c906790cae57a8a9086230c5c5484303995a2a2464c85c517a50b9e52785fc85b308e45d742919c7a2762039c07305210b5605280a7028d0336066833285831e3449742b596aa278a026c7b9035e0b0201ec04d007a0ad2168ccf71a221f92160c1d309a1007600e801700f60ed415a42bb80f62ed406342b989822e5a11cc3490cc232dc5f08cf90a4e08e4546427397362a22137ca890c760c3a135c31b14f5054e4b48eac827f04fc0a98944827737343bf813a84cf0c5c37b808113e5090642f8a1a845b050419e422b81ce128458042238a5218da106c0cd173108262558ec08297052c5444207950a243424342019b720d1a0ffc3031249064e0c98a890b8907f604385a3018100c60a68059006107b61ea843a83cf2a1448684a50add06861c081a083c307bc2a441db88a21a220ebc1d70b961eb20b8c1f10e3505a635685da82c7225c44d811882bf17e42d7415d826e0f02077c49d0835034604382e68123118c1cc84f2811f1c5459e87168107111454f407d881a3b02038cced19ee169c546406f8b562a3202dcd21073d01561eb8a92808725044f04035931e2cb44c540078ffa001c58b803513f6283c0388043179601541fd806f127e0e0402d8a89006a283c58b89fb00e22f2c021805507f62a4c003806f10f224f415589e514ba297c49f838107aa2d3c1ff8abd00fa2a444a08a8d01061b24526878d0a3a1c7c2a384a915de0cf40d8825f12c225dc26e408386360da458484e080b703dc546405595262a2401a83d7000e016c43c8a0f162e27ec0388bcb151a1b240478a0f008601c401a807d000e016c54483d507ae2a3458b89fb01060fe45e58941087e0152047ca8501ee24343b4850502ee29cc4d9888d1061015654888cf119201541ec84c3062e0da42704083951a1b2443c88770556279452e8a5f02d2293407787810e7a234c464828b0536207442f885d10b6156c45440678ef6153202dcb17045a2a542238a0f00e200d44fd80071512010c1fc8bcb128201f454686c900ce2a4c548831707aa27ec5e5894105160bd4059817d03b603440f382090e52016a033c3710bf610f4106405b8d9229343f0897b0cf21a1c38b400784821ff45078071162e00d44fd800717962a544a08067088e17ec048843d151a01f4544804302ba2a2401a8a9307ae283c0388a95162e001c4fd8bcb1282019c22385fb011e024421e85fd0d9e2a3402183f900fa048c02d87230e4a1ca426c8a850ff20da404180b282bb057c54883171526023c4a084470bfa1b3c54683f90ff20da40598a3b03b6079c104872902b9057e54280f7073505761c2897b12ea295c157408394760cda02dc05b0bed) (ReplayFast.packedGroup 6 0x27c03289f3010e0cf4389839b0bca01bc54680ff0e4a050c4fd84d8804f1ff43f083b90769008619081a08023124c0088c1306920b2c1448653097e28645468791150a2a243678a91034e1c7c31086a70d52060c0e081b9107e08cc3fe81ff1526053401d802f00420b6c3cf84850002145c15c4021941e0eb4208882b0b4a246c49189ef13ea0cc2008ca8d0d9e2a2400886cf034e1e5c310800d151215043b48653038206e450c84bf12e21aa40c18a91062e17a40ff8a93029a129c052807f0ae62a3c2c2849a80230a241658bf1003e124c3cb8c9b05ae2a2416583491822074c32b81c7017e14fc1f588010021007e50c8970802b0d24312401380262a2400a8013059607041444015852630a432b8797097e047c3a64013951a004c1a48c1118260a4c6148a1519360b5c5448a91002a077c3b4877d0eea15b42b2856b091a28940e38289195a02fc0d681af097e32dc0108be10b4a246c4918609198633141c887f7155620043fa89430d7e01da00ac013052630a43cb8013069230445488c13052630a450a800d19360b5c54486cf004e004c54880150ffa2a245f883491822304c1498c29001a1b3c0dc844700a608cc55581ff151e1414115801e804f32b425f8cb7005a1b3c19485a5123e16342ce8609155620045478447046614142ac801b014e15ec2508027151e141440086cf003d009e51681c70f3e1fd40bf820b075a009a016c0210a821dac18b808d097e14742db855f005a21643ea87fd156100b62dd86cf098e201c016408d888e1ff424983d9109e1f8c1d685d5055e021c2b44077951e08ec30e402d899217c2010c28917c2074c0e380bd017e28b436781470ffa0e4425f89cd10960eb442c84eb05be14442dc84ff0bce09ec1c588bd0561007e2fd8077087a21643e3806f01fe0fe200aca890692304417f802d05b60924380401399360b2c038801f195a189400a8c291506004c1b28021051230a403888f3068a06f402f401385960b6c14480711936007c656862508fe2a3400a8c29150623cc1a28a89001e2854006801280ef17ec21e828280bf08cc00bc09f0191004e6618cc50d7e1ae40ce81970fee005c1b287fd1522000400986f700be2a443b486cf152601ac03b8a5d14be0da4059831f08862aac2fd8a8f087a141403040779526194c3b4878b0d9e1d844f281bd0aae1f3c4fd861b10720dc434e40618506012645488f715a100561658289003e1e2c329862109e1003e007801505b5007e5488077003e095412782da803f0b2c0388c9b1512222c23f8049150a304c55c84bf001a285414481a700ee194c400878b0d9e024c3a3875f151a01845468747037220043c58a890d9e007c05d83290b4a247c555879f151e111c2fd828b07c60da421e83010b5a0b844ca808d17da2a4a05dc4bf0f160f644e684eb12fe1dba030c2db00c2017c06581ad06d21d1c0de81af097e1e2c54486cf0652169448f8aab129217a43cf8a8f01760c0422385fb000e0f8c159843d011a16b451d83ad02f221444bf81108197273420c885909d61dbc1cd828309ce11bc1d686151501024e1658071051201dc64d8a89111611fc0248a8518262ae40d38a150ca620043c581ad035e2a3437b89e50e6227d44f780930b4a246c4918330812712fc4bc83d880ef2a4418b82e28093115c1658289034e2854006804908ae0b2c144800d0d9e1e2c0dc80870f3e2a343b48a91088e0d945df807b100217a40ff8601087a0d4c03b83ad00de136407f89fb00560fe203bca8f11fa2a4a024c78b15221b3c0d681af037206f454687690bd20fac3fe809303fe2a24024801f10d2032c2a085c1013e01dc2e38a8f05f22a4c23b843f029a110c51d409392920d5c546880b035e06b4292848906c614740494489900221cc546879f0d9e113c1b186990e26293c45b860104be10f45688477152500ae110802a88af0c5c548444f8ffa17721abc35307361f2219fc7fd106d0b86478825510020d5a0bfca8d06a60e6c3e5414795220c6c170413395be2a3a029c317152100461658c9b05ae2a241178133195a1c7c227400d82fe326c16b8a890d9e284422b8a91067e003402987fd00221bdc1b240118ca605fc3c88a11067e004400689411512279c4fd89b90372188425f84f10d52060c0a3801f06c9115e14481a705962a343cb87fd045e1c7c2498cad089f0dec29d417f951a2a4c614829305960a24038833f0d9e05fc31086530f1612b4614829319362a246618cc5111632b43128a8311e60d14548844f0e4a2a441b2828b062e027c063845701e1113e2918317019905fe23f8c291936188419c86530f1612b4508833512822a243fe817f13ce297452f89ef09122a446148293193618946568ab918260a2c18b809f089d12265428c11129630f461d84890ba61764521898d06be269412f433f85b60cfc549453f8d2a1a0c6568cc50a750a266968289175d14f654886f705c5055e0ab89ac8a7732dc5f0433b85120e7a038ca8d19da01c40d3833a8a5b1b64548452793122d544c34521894a233228cca95088e0cd421444dd8a621372289cd0f1a49141e30a87ec89e737342b18bee89bb137429644f1942a284a276c5050af50a8e50882a28893112454a44118ffa12d21c3c38715290f5e3b48410876b29341908b12806f2a241eb80371511))) (q (q (ReplayFast.packedGroup 6 0x24e4602826d088a06c4308818509b200143e388eb151227ec004811f0b8e01ac16a82f5175900c625a80ed090a10bc28b83750906095c0d983e4802f1a6c001801d0d922a443b4890d0202141426181ef062e075c061895708da2a2419e842f023e201c392800515261c1c5df801709b209a42e389fb0292037427040098b7e16042c4833114be2834004401d952a069c5648a9280072a545498a8f006201cc2338a4f06722a442a08317045e09240208bfd098607dc36487fd0a86151434d8a0f09060ec408386990646066c239801d00060872039c0310ffa150c2a28a0f090602b201ac6c9006900c625f8031152500d6392822d059500c6018869b15220c5c54784c3021211b415c842b035a0d72018ca91062e2a3c34d84c308da00c421982b88063093434d86c909862a4418b846d067a13ac0f7895701921ff45078a8f086a1da45e589fb13f22a2408f809700e60ae40588a0f0ffa2f2c4fc8a89023e27ec00287d7006a083c018806508fd00c61f984a7006206e426640b1900e02c448a85e8849b2a3c5498435034e09320fbc31703ed037e756886714da037a00ec01d0586170a083c76915120e144fc84a50a42041c403825f067a13fc0a0856e805b00b4562417982f23842163ccb7058d0bde52681b0848f1d643aa82b480e720940394107820e2e7a0fbc1f7109908861238498843f1c94286833c80e72a3c41182f7043e01cc2b8413d90720f74547890d044204f44724489941e1642240cbdb071511fe40a801b10a911be67682d0873f17fc1cf42959b82089204bc17b019e0a5404b80c8821f119408782ca80f3297403c43fd888e0cd42fd40618a0a23f4030422586d60ff20ebc4a5121a1e8c11281d6802f005c11943e58fba00d2081cbc107c90406081810103ad02c608180b088db021c43443bd9282195c1de89e08887173c23285d704110e7e2a58931073d0d36251834c87ef065467782d087af2a2405283f683af1da4276406389860f5a016cb6b137a00b43648a8c805b026c5498b6b128224fc2218a8f142218842558a4d0f1600b40318a92805b1ff425981d702a2120c032802c88872a4454a843515c612cc272831b088511ae3c582b88557095c1558a5488d307bc4b1445b8ade05044e24457950a271c27f856e83c70c5c0f1444395562a12137c26f151110fe31d8b9c84df1d9c137442582ca1202208cdc30a6110361a08bc113aa13ba08dce1d0235102e07a83e7070d101e18f807719350eae65683aa87fb152c1cf83e793a637521f2c11511390f8e54a844d18050f0619c83c0811f1c6434b808e8497033c125402d875a00b427e438d92820cd4235431f863e2f841c68a4b00290e4e0f781c2865b0e4c19643d9951a167c2ba438f92722a4a166cac303262f02163cbe1071e0a4a11ac707046a1c1c16382cd14750f5e027869c877713ac2c5416387c2058a128ca9104a22a521dcc015178104d609a8806876b342c02d429385262f841c68a4b0a9d0eae1578cb7071a01dc1d3cc9b0a9d01d6336807485430abc150439f9be2101a1c5cdf108150e1e6f8842486e337bc20540118efe00421b5c77f1bb50da63bd801086af348c1cf432f865e33ea1a4c32f19f9002e197800a85930b2467d4347859233f21a2c2c900150d061fe862c863f0d24314430386921982149c2930c510646074819082db1b9c0b642398da20eaa111c23904450b8622d8a9483f30c9c0fc408d811a2a42165c3d7150903e61a080f885731134206414381c60e9a070c143150902a640183b8814702a405140ab81560d1a05ac0b501c10ace3ff83e685631b341f240bb81ca02ea0c8c8af0bf21a0203ac66f00e9051e0a38d2d032233f42168be319da0b4203ac075085908564048214855f0a4c3304215897608520cacd030b3e144a0c8c00b19fa19ba0c7c195031e06445f4428f981e12ba13dc889111e14e211bc529046d01b6036836a83f307e4222846882970f4c0a5426595220be42f4424983fe17a2120c51511b20cfa11dc52b1d9108be548831705d1082e5fe8a90834317642e98184833b243c119419792820e1a0bfce1d126d059654284a502c900f6364878d0e3d00a603d803d13e50096014802482f32f6c14789d30c69056e486824082af0eb41d78a19096e1cba0a3c2c9065e0b5c3308cad045e32620a1c8ef098904465328b291405032e0ef8767039102fe18d82ee817b0c5c06240bb81da1cda059ce3111f638ca052c90d0a41024e1dd8364811b0c5c1f5407f887a178203bccad0b8a14ea03ac2d117c501c60e5818d0d45019654881ff0fe1017e0f28a6a80a70884132403b860618b2016c4971055004e54a842112820ce423640118cf619f44e98dd8801f33b4168400d802230a414982cb00e2326c01d8c9b00260044614829305960a240388a89111611fc50c8a9100ea0034608894b187a30ec2ec8a8d0f16188432987690d9e069c00781af038206e40de84570ffa0f9c029893d127e120c54987cf09ee17a40ff8571094e05340ad81570182001401640538bb2066c5218a4906ba249c4fa8abe807732b43128a83185201c447983450512194c3c586a7098606f402f402d810e201c19e400d802230a414982cb00e2326c544888b08fe01d4144800d0d9e00b418b8a90805b15645558a8f0f16188411980a7014a) (ReplayFast.packedGroup 6 0x2b65278938808b2a54022844d18062a4a045ce1d0159017e54a8a910626111c11884930fe209fc211404595262a2400c8a950926022c022878d0d922a5400c8493180a24e42238065150a1da42a0816b0c22017c00c8a9515221b24022878d09263014542854100ca1da40b58611001206c449c831307d620042e38a0f05be1f5c42b858308d5017e54784351416017a056c6f1009e38a203ece1d0d1a1a2471482c51c0e0a5202fca1106bd013e1b883e70715011600c8325009e21a40438a93152a124c49c846a806f133c05981c0806330f42ec8c3a803b243400e8b6c8033006454a844d18062a4a015c4d10401006654880190c921d9c50786c900621ff45df89f9079e249c3a9875f0866293c0d8802a80632a4400c8649141e2a3c5df89f9079e249c3a9875f02be27e43fe86c9062e07bc0ce8a710e3e1c9419e80870a1a030424184c3086d00ae0d4822f03fe2a14252842480332a4c0158a91003237340188db90ac63a6472385191d5a3824544811f152a0b14681859f19360b5c1a286711dfe3b4c70e8317035208bc1328ced05e23044164831f032a33dc2138d0b0cfe016c2288aaf0d12152c3618e291c7e285c4cc80c3047e2f6c2718dd51b82003449c805f010500c654a84351512047c14c8037037224e414e860a80572a4c6e68bbf0ac6340c2cf8c9b05ae0d143388db9152a2a440158505121a33b41648195084e19fc74c8009015600643fe85191d5a1da450786c91dfe3b4c18b8e470f7606a41328c1105e20a1c18f800719ee342c02d80450ea61d7c01a8b6d00620152022ca9503f207bc74c85191d5a10d477f8ed3008a129c13482070eba1222022c0450372282c56240459512047c0e6814d001a05f40224055875a2b0412f404588ea04ea015c01915222a1417d81a8803337345df85631a06167c64d82d7068a19c46dc8a9515222a2400c8a8f0a0a24345498ced05920654213867f00aa391c3a98b3714be002408f8e9900f21ff43b48a0f0d923bfc76981a9005600f4115807d095e2cb4602800d037202b4756813b06760c7c3548c11030602da015ca91062e381c6e68bbf0ac6340c2cf8c9b05ae0d143388db9152a2a2400c8a8f0a0a24345498ced05920654213867f08a20154723875f0ea63a643b4888b0d923bfc7698e1d185200ac1498cf71a16016c557854b1c521a34361804517b637546e0800d022a022c6028bc1182200d45b681b106a2127c4ea80de80ab006454880550d9202ba02ac3171c0e37345df85631a06167c64d82d7068a19c46dc8ced05920654213867f08a2391c00c8a95001202ac74c8a930ed22a3c77f8ed31c3a30a41498cf71a16016c557854b1c521a34361802b008a2f6c6ea8dc1001a24e4329846b02fe0494244402b95262a2408f8a950ffa14143b486c9088e0cd41fe83d5005210f40dc81a500de16b405684d901fe056c4fd802a808b3ab470e8e110de2389450b899913e208fc4ec8ec11d8638ec4d583a50d7900e63fe811d115227bc42e81a315bd005e02280dd002d00667038a8f15122a5477f8ed3150a304c08f81d30ffa00e46dc8a931d32391c00c8ced1c3a3734681859f19360b5c18f8347032a158c1a28671084e19fc22886890d8633dc02a8d0b1b82016c6ea822517b638a470886f10209006600c8a89110e2d945b385530e0e05ec42f814d13f60bf202aca89001a022a01cca91152a2a14544811f0072015413981b503022a4c0358a95107e15641868083127101f6761807d08ca217c20c8b471236259c4b581708383165435d41a9862e17a20afc76701ca03b40af411b9b9a17fc08d418d90a2263c4c2818d070503862ec80e082ff194c20041498ac62d7205dcd190176345a09ec0e301ca219a08dc5630a95042e64d862e8213167c6818bc71a1604546768bc0820f0bdc0fe829a8203046c4ec40c39dfe05fc4ec89f0812f0d1c007833a811f285c77f8ba680c3297c51540418d921454392808e803b056c3e087ce80132a4c2b18a0f041636e40018335012e150461482af068a002400e8c9b05260d1c3378a890d9215142a184831c8e3bfc54885050ed23a6402087fd141e082c00183350d92025c2a2854309062a4400485050d361da42618021149a02a43f08659090a187c155899101fe0e5c030854103ed01863e4847b15be27ec09e40419c3a0d941ea83fd11fa11bc006833b087a381c2138dc106d217942fb829506d6102c3948e2902161b0435e86c31c7e285c4cc806104ee187c0208dcd1baa2f6c7088e251c762764750835904a23b4a030c7fd0d920ff421e85e50ed20d4c56f89ef0a0a17dc39088fd00f215142a184830f9e1f043ee8aad02b6097c030821714920a8a058c8d31186251204bc00900061da422387fd121a04043648bbf012e07040dc8a93015b24342238505066a10a41fe843d0b920a0c07f87c715a2084c1fc409792722a4a039cac309b900265498a8f0006111c23b40038012000c00e8a89007e00242a185450906283c3fe80ac808321241368525140206a2018c0e903621194602800d027500762a18545094a27e44fe880304160f2200bc1ef0191002654a869b0006007436487690ffa283c4868101002e12ec588803d00621a6c001801709762434080801d007a2a4c3648a0f004e2a4403c87fd0626124c11084990fe2)) (q (ReplayFast.packedGroup 6 0x1bdc29e82e5062a0c04154400180820004302820b127208bc703820719da0b240ca859f1a0604ec6968be306b6060c22887fd1c8e3b4c01989f9177e051c033812d0d9a3a64059893d090614dc051849d042a387422c8c1302ba127c0fc86c3108a33dc02a40b393f2030c10d4055942e165c0b58045114900063fe820b006620fc1f486cf025a27e40a38a0f078a02cc0008601087a229c08e84fb04ae127425d87e700aa216c42e81fb051e292452183b2816727e40a381af0d9e283c1e282db026209840598601087a229c08e84fb0906095c08680c2825b27e40a38a0f149e12bc3c4879d16360a6c0b1812d0c9602ca0b1c9270c62140c0b1411d88fa26741dd410d914e27e45078b950fba2d1c27583ad08fa07ec4448669079502ce0a38a0f149e111c25787890f3a2c6c512829b03be02cc24184fb02c618c2059c79d0f1227e40a38a0f018606ac08680b3023a229c3328a39146622520b1c8a7041a28e451981628427098c28b81310581083628887250e3e24a42f389770b0d082e547822e83f30c7c0fc420785ae07e664c880c839b111c0e685fc83ef3b4c32241cd866a2a4a0dbc43507b502de29980b683470e6c2fa41478ffa1db205bc117036d017e17f894305dd00ce02f80328103228c1414033808207bc04081c3035a06bc1ae80411a5a30a44068c99052607bc6768cf701020fc42cb82af068e0b445f18dcd0bfe2efc02281f9039a06745448a93038e077c0e186cf03f6051c0c181f704963b4c3fe89f914e2038c2808e991c8e08bc7038e110065020602081ef049630a44068c990526051c69682af068e33b41688be3030633dc6e681cd151204dc09c8ed3141e1ff45498e990102032c5df8db9016e158c4fc8aaf0aa614044f3833301ea0bb444f841f1c0e165c756854b008a1a2c708808506aa1b5408d834f020e19147658ac71c8e285a047c5ff1b8201f46ea86c317b61b5404581a28103010409b87fd027220345448bbf13f230a464c8293051234b4157834703de33b41688be31b9a17fc02281f9034e167c6818147030607dc3678e9915263b4c12581cd11e62a44723822f0102381c708803301ca17e42a985cd0d16021460986c3142e0d040b58ac313d208043204033833a29c401980e31d5a127c3458085011d07ee3918b8c83f3158c1b841f78ac603d20f1c3270785075e4fc848e839b2a3c54882fb051505ae74c816a81ab035405e41c19d32057431e86c3052205aa0dcc10714da26ba0d4c11b035106de083834e827b389409e8bb882d73a840b541b58d122114047c6c3011d06a60d4834e8347046c50b81a3069d06a63228106834720cc083416b9d322a4c0b588ab0c8a041c1a7847102e31b6c0b88191881e3ab20c4cea102d5060e6e685630cfd06062978e3d048505f671d836e82f7198c764417193321b5a0b5c9991d75057e7158e4082bb38a4346415b9c52390209dc3450ce1002e0058670826b0d143374121801619ba08dceff0c99045e77f865e820f3bfc21c410583fe17a207cc0ed032103860d48a9081bf0ff454a40dd824e03e206bc39f0235010654a80408187283c49340b793f2045a059c7fd0166097a046c8a70309010654983e300820234548831b03de047c0e98120811b001450787fd009619dc439824080832efc54489f9011a001452687fd033a057c538804081670eb43f440af949a041a019c19d00660ff2046ca91151e0bec119407b85422f82036c4510d1501166dc804480c3293417b8342807f2914528403d9a06167c1da4039882e17442214009950a128407040058012001454a83391525007654882590119001654983e3000a0072019ca71087a229a00ec009152a2a4449086c9026e07bc1b2852d045e200412c825b060e2a3c2da82db151210840af843d002f27e44538a70800b1b240048a850ed2001400e815f0a0a130400b401d952a00245498a8f06e606b40d7835c802f2a545488a85177e0d940d4880104b2096c0ff84a503ce0b6c0d085990842099c21e8277003a2b4a002ca8500122a4c544803f006614140028753152a00242548a91150a1da4364825106ca06a4001880104b2096c0ff8a0f006a0b6c5b68c0503620152002c009150a00141e389df000a00245498a89079a2a442548a85078e005c1f7803d0006283c3c68505007e1da436483b707be18244e485c7066e2db41d78061177e06dc2df81350071005e3c68a850a0a1da43648009152a04dc1e0815d1002096412d8659139e0b6c00e801680672a545498a8f06e606b40d7835c802f30142574005950a14145488009151200fc54983cd0ed204dc0d481ff02aa09a45b680051512005c0f7831100f62aec12e40058a0a1da4364800506ea0a0c40380ff087a01b4019407b80f6035c06240679b7237342b1806681030c5c1068ec11d86105453683a3074a092c39281e303ea03c2022cdc109e500665f48642801301143248a95001200645488b8b00ca0c4c171880113f20ad43a987bb151e2a4c1f18247092624e452781b100be00f4538405f95220c4c171824f0fe211a413581ef013a020409881208013006402286490ece2a545428a9109260c4c110800907d6019405588010a4227e425282b5105620a43af87850f4605942b88a8f04be13dc02f84850bf2120c12b868103f606240e58a931312) (ReplayFast.packedGroup 6 0x6c43fe8005150a2a3c15980b314322b7c3c586210ca627045db40b38ed22b14059817e807b2a4401e880106c900f60a2803d15122a345498413151e130402e8155143202dc3f08a850eee14140f3814308262a3c48684a50b3228643f0850506721ddc49c842100fe0ae4173843d018a2ca4403898709aa06cc0d040c592720c5c15682b903ea03120aac14515260ce41ea4145807a2a241e840b79c3a2a4c0a2833906e6381c02e803d15122a145468a8f0982210c2e28c99182232b400a8d2d19da0c7c67b817307b201147088e251b9a158c6dc8303068e04d4202867f08a20b445f1806702ba3a646e08aaf01160d54614890d0a0a108421e84a50eee0f8c1ea8d031d5a1ff42cf89b3178216642fc8ac30a1208040c086131d42183c4558eb50db6051c05b849f1c8e08ea0a2c03d15120f4201ec145152600f40958339150a2a342098a8f0a0a243441e84910c422934497807f8842234c461807e807b2a14546805d1526051409583390ffa28540aa8ead06e6381c6e685631a5a36e4608830319da06e4202867f08a22a3c28282c9084210c421e8e1d1d320f8c49c82151a0606542cb803d149e11142cf84911b82011403e8aaf01160d5442181c503be073c4d9818b1852066c56182010c7a184c56386db1c8e006675681011d4222ac75a80b71d8e006432e418b8c4224bc25f8a7f0b4a062c53e419b950a2434608803b035230f461d85f90341055619c83d4828b05545498939088e066c549893902aa01743fe8a8d0f7207d415c85150a362364101814483372a3c21a8a0b16d505563fe8a85151a2a4c1f18939149e111c5078221086a2b2c5058013077a1ee41fd81f5039a0ae431089350caa1f744db8b7b09ee04940cd8ad902a9088602e8dcd0ac634b46dc8a8d15260f8c2cf8c110606340c09d84050cfe24e42238ead1c3a3b4c70384510f7207bc051834707ee2f8c10e85971c8e058a10ecc11014633b467b41639b9a058a023ce1d058a011a10acc1119ee210c05141dd9c8e023a0acca89094a02d44fc81dd04ad017602e83e31525051605482a5035502c607c850880bb12a45468a8502b208845468a8500ba05643d18a89028a0ac454985050f722934054862114220e5451189411596108421e80b082b30174546815901ee194c5428145064206aa0acca8d00ba051410a87b90922056210aca8913f218fc3fe82b482b307bc52680a90c422844511851b072a24fc3964145951a2a1410e822115222a4c49c844700ba2a3410e87a31512293c72384910572021c3f8832b04aa0514703821514221884542890d0a0a1ea439d85850a2e120c0d581550336195c0ac421598520852110c76902fd0876548831300ba2a3454283eb0fe2095410e80f70a86120c562421d8ffa08745498939088e391c54687b903ea0ae40438593185205147038214843b2a244fc82b50c7d08566818c1106062a342cf813b1b7234b420287b903de028c1a383f717c60da47698e9919da33dc2cb8dc106d6102c03e86c3052a081c27c8ac307a206a2103ce1d040d051621a828d0289017602e8a9083af2a24252852103ad084e097817683f32a1427f872508b5017602e831303f1017602e8a89151e18fc5498435141616ca02eca91042607ac1098a8f152610d410a83a9141628442d8863f1936195c7568e9906260b1470e8ed3151a12443108c05130a24bc3f180870cce0adc22282bd05860afc0c98e091a5a36e46088303063e0d1c09a840507ee2f8c1b484510d122a342cf8d03038a01740ea8ced08ea33dc2cb8dc1052a21141aa86d502360b7408386451d962b1c1bc8e251c2213e45618bc1002a0734656421b950a12943bb845708d105d612f84ff02e9085e2908508842b2a3c5498acb128216cc5478213152610d42118939149e2b2c4a08a8d0cae2cd4310809b03860e541b341cd83de0e4c3dc81cd1511084e5468a850ca61da4562893f127a1f3c200420f8c8210ea106c2c50109082e162868a84131e2c3108a190335030e4fc80c280530c5c01442079c22022c712803282c701140cb40339d5a3a645498a17158e1b6c0b1803283f3094c22a401989c600620f4c2550289077640183c883a338942b18bb882fb2a244fc8b7307ad036e0c083611c0e0b140be40d99d823b0c27184150742036406d41cd93f21ff447c41b9859204d20d5c4830b65036e06d8a9e80c707d40314149995a05220d4ccad18222a2464d8015023900de24f80370631065e74c8a93151e381c06b8e1102ba3894361815f142e05ac56389e90db6058e7188e33110e046c48281b9069d04c64438130823b2f04483811c82932a2464c85c5077104de50a863f022104c65b28192825b07742a9411d98222a145e08391068210340758508823337340a4410d950a082401c89090ae503ce3108a19097e1e5c1f640ef841e0462059c5430905028e181840680ab0cbc0ca400180022a52020c9f904f50006020800115122032019c68b13d21b0c75086db1d6a3b340d44001808200044fc81a703d2065c31f80c280032a4c0008055141e01041058033152222c40e68b8b180a2004127860500ca051c0ef81d313f202cc30c821301461bcc5ca40b389fa29fa051c9f90a6e03bc4fe4055835a06bc02b40018082000419c813703a22c244218a9101e60ce409b81ad035e)))) (q (q (q (ReplayFast.packedGroup 6 0x2a34415885f006101d6282890d0eee28240528080807b00f4001406f894a1ddc4fc863f01f1011e15284831666095a013ca93066a10d40d782db054e0864013403d801a27e42e28a8d00063044542800d051212943bb863f0a4202c403d40399522000c54a87f50931004e547801304163824708804706fa3874179816a804f0ddc0cc402198222a1400a8951042e326a009ce1d058a2112004ca850ed200e400484a1096e217c26f86b7021900260878a8480072a545498003151a00240098a850d922b2c0138a8e8027000c549800900262a344a08b3700422b2433b402195920082013c03d0841000e5498ac9151a004c0048003152601bc2098a8f01ee2a14486850506721da43c58027096e12845b6856f0eb6044c3108a190d5101be00283390d922a143b48413159224e42248421151e293c21e8505121a03dc2d6806f0f16147c0398a1900ea18843c585430eb60dfc5db817716bd01d65b6816d04260822001c00315922a4a010c78b004100b65428a89094a1da448680f7090e0562010c6c9000a24e452784470159000e0048a8d0d92004c54287690ea61d7c549800312822b2c5478505121a03dc2e38b6d128224e4210816f057204bc241400380122a4c009875f0ea62a343648b37150a1da40108acb086a0cd42668a4f015a001400180b7166e1b243a980ad000a00b2010ca93002600243af8753151a2a143b48a8f0a0a24342e38b6d00ea10f40048a8d01ee2a1449c84210846293c05a838d004102de19a87fd0666283c3f0818c816b002454686c900262cdc00280ad942208a203ac6c900ea201c12f8141015a1c6203acad1040a24e456b401980ca006c50a844e801300245498019151a2a1454487770026104c547850503ce01d40fa81c3077e0d9203ac413151e2434544877713ba276c0be814100e70ae449c4019801204ac6968a8d150a071441e8ced03aa073c3dc82150922165c549841306722a3c282890d00321884526807f125d00665468a850012104c54785051c0e0ce4608830319da0b246968393014601d46dc82d117c60da46e0836b081607cc41e859f1a0607140ef8e471c3a01f41b28251127212a421088011d5a293c022843d1432022c4d9818b142e30a41be819b15860804080863d0c1e1b6c00c8e98801300245448a85151a1ddc3fe8a91152601cc31f88c507d22b2c5478505121a13040f3817d03420504062407380e6283c7568a85151a00245488a931c8e34b46dc8c110606326418f8347026a101454484a50eee02d43fe8ed31c3a2b2418b8939032a04145278be30a420da405b8009151227e43fe8a85094a2a4418b81051056217c6968db918220c0c64c831f068e04d42028a8d15262b240ca8be306d238740398ead1c8e1ddc769839319da04e467b841b0666165c01883ad1596086c703845102c502de65680f303ae114c2e288c507d218840fc8c2902ca115c49e850915961b3416c8e070e5a114422e827102c501ce549833507a900c654284a50eee14840ba4009952600243fe8013151a2a143dc81f503de28540188a93066a0f52018cb6b149a18844a089bd13a212ac5118acb0d4a072c28a8132801338742b18ed31a5a2a346dc8c1106062a44723831703d6038468187b90b3e04ec0fa81ef03ca07cc20280a3068e06545f1836902863ab454989390572021c10e85971b820dac07a8e9900120b1421a80bf05e2282c23a8ad7011e06d43f18dcd052a0adc05b8e0880132a1454881eb0f7207bc5468c11014634b41818347032a2f8c6dc859f1a0604ec20283691c8e0d94549893903ea0ae40048a150e76084428b8483028a095a004cc29043a165c2b18dc106d603d403e8317020a050c74c86c30012158c6968db9151a2a440f5859f18220c0c681813b080a1ee40f780a3068e06545f1836903ca07cc72380e1152608742cb8dc106d603d40fa8939057228540a18ead0c423b4c0928e99006210d405f82f1141611d456b808f0fba373442489fe80631ee40f78a85151a07ac60880a31a5a0c0c1a3819517c636e42cf8d03027610141b48e47152624e40fa82b9024a3a6410e85970ac637041b580f500fa1b0c2c98c29010e050c6568ed3151e381c096829501ce00c43fb8137040e042c0394009810e3ab470e8ed3151e381c0b1829504e209b4127820709f22b0c06382bb001203642aa812c828b1f7456b412d9a5a36e41818a9103d6340c09d840506d2381c2288a8f1d3230a449c8ead0f7207bc0fa831706ca391c70e8dc1052a058c03e836b04e209b436180c70576081c27c8ac301b2195c3a684bd1092120c56b40d98f7207cc0f781eb1a0607140ea8ced01b200ec09681b48287111c49c8a92817f0be40ea81ec816f10d4140828503d202fa055c91501c1017628a8725138900f621e85e480271ff401e80b715262a340098ac90ced004e05b805d0fc228640a1803d150a004c5498413151e2a3407b83391592009a048cead06ae04540b14027951e0e640138381084208e421e8ad0804f2a3c282890d048a19dc11c832101221f042724013816e00f402e8a8d150a2a4c49c8ac9088e004c00181610165004e50787e10d9224e452787fd150a1da4055845f004e018454783090026282c3a5818d13d502de5498a8d007a2a1415989391592293c22380b308261884364878b02a2) (ReplayFast.packedGroup 6 0x373455780f50d9e1e2c3d8807d1b82013c0458a931d32039407484650026381c7088e25151e14141aa87691c8e006419a8016803300cc76983390736179200bc39b0349004e52785631b9a119c47e8ed31d5a0772004ca91152a000c0d38013150a0024547890d0072158c6e68db918220c0c5468007000a028c1a3813507ee109c33f8003152a0cec55780f50b3e340c6568e1d035e06b467687fd0ca633dc18b801f1c8e342c1f58c290dee008408e8ed30121004e5468a8500122a3c2828007000a1e2c00182b30ed21b3c54980df087a0d4c2fb8721002e078400940178166194c1ce807909b2297c14189ef0091004e18b83ea80132a3400380050f162a141598cad00263ab474c830b1da602cc3fe86530d4e297452f8317003e130c7238c29020a008401c85631b9a36e46088303151a001c00280a3068e04d41fb84270cfe000c54a833b155e03d43c581bd0ebe255c01a800909de04240474013952a111c23b8a92800f2a340098a85004a001c0018a95034e293400986cf151a0a6c28d808700721f84542880b0f2e07d430a8a150ffa125400b803900062a540d38013000e2a344058a4d0d9e0a6c34d88d908f1005e00c885d10b6069c52686cf0536146c40587870f32185450a80ed01d214140548b83008e0a9426d801680332a3c00c8a93066a1ff40d3880b0f2e2934367829b010e07d450a84950a361f843c387990c2a009c21a847704c2232c1bb8047090606644c880b9134a1e9446383e108f227d411e868f13d9006604d852716260a9400c402595121ddc4624019897a01c200bc4bd0d45004e00380130072000c54a8a8d034e2a1400b83ad09b227d44f787fd0d9e293440e891d122e07c446c89c480272a4401c8d2d151a000c54a81a718220c0c67682c9032a2f8c7048067151e005c74c87fd000e158c6e68db90372101433f8aaf01ea167c68181ad035e1b3c54280251da6391c4398a1506c612fc12f833f098600646148521065200f40228e110026080456181a90d3621a40438296804b0eb43fe86f7146a207200bc0030d9e2a3454a81a7000e293402e4013841a285c1058355041e05aa003c003151a1b3c542800715121ddc54980130afe07ec27b8a8f11fa0092009c00715122a340098a85121a34b40018a95034e30441818ced059206545f180390ac637346dc81b9080a19fc55780f519320c7c144807d008a37040458e9906aa2a4c02781ad035e1b3c3fe8147002e391c1ae8075087a3b4c70380df040d009607480e5151212944fc88d7141e24f4201401380062a546dc80391b9a34b454681a718220c0c67682c9032a2f8c557800719320c7c14480451b82013c2b181b9080a19fc07a801300062a540d681af06b9004e7698e470025001e6dc80391b9a34b45468003152a069c608830319da0b240ca8be3155e001c0518289008a3704027808b0ac606e4202867f01ea32b454280310a0a01ec7698e1d0b3e340c3678a9300520e442bf8c9b002a2f0456182011c26184c71280251d5a23f47038e4703810096723802480532a4c54a8db9007237346968a8d0006069c608830319da0b240ca8be3155e001c0518289008a3704027808b0ac606e4202867f01ea01f46568a850062243403d8ed31c3a167c68186cf1c8e285c1be80251d5a23f406f8e07087a38447128017193600540b581c113d208044438b650599005e3fe8016804b36e401c8dcd1a5a2a340018a95034e30441818ced059206545f18aaf01460a240228dc10116158c0dc84050cfe03d403e8a1706fa285465687fd0b3e340c367816b020208045618025151a2a14282890d00721ff470e85631b9a34b46dc8c110606000c54a8ced0372101433f81a7059206545f18aaf01ea1b3c3bb85211412079c0a3816311462b4a012cc9b035200546148bc10f2e1c7c1bd400795222a5401c8003005200340228db9007237346968a8d00062a540d38c11060633b4164819517c62abc014800d004a3ab403d8ed31c3a158c0dc84050cfe03d402980390ac636e46e68d2d151a000c54a81a718220c0c67682c9032a2f8c557837100520094756848d03aa07bc08f8b3b00623a64549807b1da638740dc84050cfe03d41628e4701c206d4178828709c611d4041800707fd014e7238196805300947568a8500061b3c5468039152a069c018890d00f63b4c3fe8e1d0ac637346968db918220c0c67681b9080a19fc164819517c62abc07a84c1028e30a47238075007a058a012ca95091a0754546800303de2a143d78039141e1b3c0188a93023e141448687fd088e078c06f843d0b5a06942e48adf075a1a4407f89fb13f200a411a819f004a014c19640318072000c54a8a8f141e2a14055807b1da61ff40d38a8d0d9e0204614803101ca0a3c5278433014a01140068452814b2a3401c8003152a069c03d8ed31a5a30441818ced059206545f18e0900ce158c6e68db90372101433f8aaf01ea391c0094031807234b45468003152a069c608830319da0b240ca8be31c12019c2b18dcd1b7206e4202867f155e03d4018800d008a391c0094081952a00e40018d2d151a069c608830319da0b240ca8be31c12019c2b18dcd1b7206e4202867f155e03d454280ab00f63b4c01e80451c8e004a01ec7fd152a00f203dc003152a06b40d7835c80631ff44fc8a85094a)) (q (ReplayFast.packedGroup 6 0x10146e685630cfe2a4454a800f03a6001427a853503920b4c0948a4f0572111c22280871d5a188418b801f0d4e0e745498e991852130c054806b001207941d58035018e11d45478e070a26033c6768be30aa61fbc033857500da22745dc808506aa1b54012834f020e00a45638e47142d009e54882ff046500864a08a15066a24e45278ad70d4e08a43ee8060802f2a540d3844d05a500565f480fd0295004e0a8809a801f2a540098493001e0004544863f0155004e0008cad1512326416b807706921714007806f1826005400b808b04de34b45f1835b0c7e07644fc85070e4602ec13e8a911b9a060c50a80ab011e21042b180710d9e30a40fa848b098623cc16c80510bfe2a4c54a8333034e06bc6818ced023215e401c8013008e00840008a89001e1aac31f80ab108218543fe8507142a01c42618a95034e1e6436788c50ee61de42fc804f0fc202bc1f08ad48043387418b80c9004238940fe805f0712057c4e28db916ca293c0a980db06f210a4307837d1c0e1b6c1a58026801f2a24548800f14222a545c589f90ffa00cc5478a9307d212a4249806508a6108421e803d00a600f40008a89001e2a545488b8b0ffa28440198a8f15260fa424983d51d5a12a4229893d0c7e3a641c787f300ca391c6dc8cad19320b5c03b808b06920f8c0ca84270b3e340c67687ef00b60da44fc807d093e381c31083130b8a2aa45bd857514b2242c0208295185201b42a786c317822b0c03f802d1c3a09d4258807501a9014e45384b90f8e242c4a984830246135a01ec0011512003c54a8a9117161ff40198a8f15260fa42498421087a18fc25487f300ca1fc47238cad19320b5c03b834907c606542cf8d0319da1fbc02d8e0713f201f40c380a108c6059c09f8e1d0d922aa4039805303ea304c05381c880670c4c17440119d3200440ed803c801f00046568a8919320b5c03b808b069218fc2e28a911b9a28543fe859f02220c5c0798c2911e6153c00b80330d9e003c5488317152a06b40d7853c801f2a545498e99034e04240d681af0676340c2ff805f06b6060c6dc856307d2227408284811c8e0ba4547808d003206141cd86c30e4a017428f8d2d001d00ce0008cad1512326416b80770692171454887fd01e630a42a7801711e6285431f83170222167c6e6808b00f6340c019805b06b6060c03c800115122a443fe80f30c7e285418b8111152a022404e8a91062e0ba204eca8f1526067419c8c05030a1c94210843d011a1b242258233077e070c0e282eb08c2027454e40799d3208bc5478e07093e0e3c7238233177e07fc6dc8067030a158c06183d100da03ac49e8a0b0d8610f4676808d17822dec5548115097a01e4007846104ea2a2c25840a181422dda05bc6cf0eaa14d205ac4c3097e1c42015c02b14ea27a2055ca89061e02ac420402b852200ac31e40a3824e028a059ca95089a069c49c40b18cae2fcc152400f99da38742e28e07151e32b42a78bc115862ef45dc80b11c4a285c0078048807b1b0c03c402d9d322a4c5088e2502be285c0248ac713d21b6c7188e33004a24141a7802d007902c670e8e0703a2056a03cc0d700f102ae0fa80ca8153130c25f80d3018d028e06e80fb0c46053c35786a4801f32b44f4800f0146127a01bc037093e29243d840a59c0e0a5444e8e07151e21140ad813d093d028654484a30d5a132c05040a380de304a050ca89094605a202acd2d17c633b402a408f8f2e2102029cdb9195a023c202836901461fbc74c807d0292127c30181151586014a04dc3ad09fa1f9c25b8a6e80c7033403188ac812f2934310851500ba288c05040459d32219c23280448123296424140279d32009c549407d869a2a22004c7b9001203445114033875632b45448c990b8a153c113402d94da119445680cd0d5a07d42854027804e00cc1a7810700fa00b2007cced151a27a4098800e811f0cbc090408b8692048201ac0350691020e329801e810321140ad8e311c66221c712890509de040c5dc4053852a076c422841102f21b0c02940479b9a2ef40234003977e000a03fc41102f1006600c8a75004101f6763819102f501ee1f18a92801f3874148863d0b3e003a03cc89d108a285c02489e91c4a158c5dc4075952a18845268a2300fe23744a0833515e5014e7128a1700a500c60c48171004a00c416e4061897a2dea029c9e900932a4c74c8048809f1cd44d285de80971e5c38f8a7f0d9e3012024c18902e200941a78031820e00a4018840f1d5a214a023c563090101162a586d5108a009450b834f158e00f601481068073088c11b8dc3060900d61d582af058d00ce766811680633b340fb402d9d9a14ca014cecb03ed009e75086e2804b3b4c08d4021870e057200dc45102b900661c3868a802f2f1c2b3401397b6384a007c279023100260db8a94800b1e2c2484003800a000c0d38a94800f1ff442e8a0708bd00163fe8007007200143c58a8d00061b3c02587e100c223642044005952a000c0d38a8d000e0024548800f151a001c002800915262a5421a803900061b3c544878b0c7609bc47e8a190c420dfc3fe83e90bf6293c28f815109d6201c0ab87d7003603bc4c3400f805a2a3a004c003152a069c70e803900062a540038009151a001421f800d008a2a146dc8c110606028c04b8563068e04d4007842706d2) (ReplayFast.packedGroup 5 0x1e2c3648653142a279402183f515263a644fa8c9b0a9e33b43f7805b155e019c00a8e1d003602043618a17006200647038a8f07aa003444e8bb91c4a0e7401b89e880333ab40b0839d006e06ac10f8044802f127c35d86a0802b28544398241057201cc2fd843d08c6234402e80248027000400280090f161b2454887fd0ca62a5450a892104660d941178093003a07fc12d8a8f05b609442fe8a4f0c420e7410489c10025002654a844d034e0b4a003c39b02a1001654a8a91000200143d081af002e003c0e98657091602dc31f8a151526001c07480ed04fa1c8c30a859b0f621e7c5278087016a132434f86b5029a00bc16d80b113ee13a40d14007801e2a545488a9300d63a640008cad002e001432b80551b9a1e8431f800d0bfe001c2b18db9113a12043fe8d2d0b3e340c005842d030606bc0d681d3038e00245478e0700322ee472386c303e607941ae819d002a038c24f8085142e01244f48e25012e387200ac015151e193c32a887307021e9a00ace1d014a389450b804913d21af40c7801480132a4417d80e0800f2a54002883f0f41001600b8a950002003c0e98a910ffa001436781af000e2504167841d16d6188418b801f001207d40dd8461063a130c0668a9313ee0ccc1f4802f13f6053402c85230e161c940784009809a0db2003c0271b72373469680171a06167c0008cad152a0014676832f0a262f8c55781af035a1b3c00584050ac619fc3fe800f000e00245478e0700ce391c0118e9900523a647238e07151e34b4681859f195a06bc0d686cf0016101433f80e901c6127c03686c306ba007c61483ab051222745dc8085142e01244f48e251c3a23443e4402991e606741ae801f18520eac144889d00322ee436180251c3a38940af8a17009227a40158e33110e00ec44184ef18262f0450483a6804b2854439880b11920cfa004ca91062e0ba2003c0271b72373469680171a06167c0008cad152a0014676832f0a262f8c557800b080a158c33f8a910ffa003c0fa8797116a30a44798317075622b4144889d0902001c548831705d1001e5478e07033a00645dc8e4700122a5400b80010f2e08cc7238dcd004e36e40028c2907560a2444e85631c0e2ee4656859f1a06002c69684050cfe33b4197851317c62abc2408a8f00322a4418b88f3001e07d445a8b290f0e1e6436787fd142a15f40428a1706fa01244f4864104022b0c01d8c130a0a027c22e80bd0986021c22f8007007e13ac42d8b830bdd002670e8e2502be285c1be804913d200ac7188e3316ca00ec482819318262f042a78c9b028e01bc0c24005800232b400b859f1a06002c69680271b72))) (q (q (ReplayFast.packedGroup 3 0x9f4436867709a61ec43e684c3149e021c3884007800232b4004859f1a06002c002878b0d92391c54887fd0ca62a5450a8dcd001e004c4798bbf046608bc6dc81ff151e381c003800101060012003cc29075600d40ca84270032297452f87471526005c0038941059e0fa40108b6b0676003470e8010800f3a6454985631b9a36e4656859f1a06002c01a8195084e19fc1d58e07151e00546768e1d0fde016c557806700361b0c4228a17009227a47128bb9113a045401d8c13000e0f5406f800d087a051c04640079d5a18841ce8045000e0d4a00cc5631b9a36e4656859f1a06002c01a8195084e19fc1d58e07151e) (ReplayFast.packedGroup 2 0x5344cd83d30146015a005c6211422194c14f809080131e2c003ca95000a124c5498a91000a0c4c00781d300021e8449d81c903ea001c3f8805704c6002400282e1152500265088c050d4e1884261892f010e01a404a850f009629642418bb6800f02cc5494005800200143298a1515220024364878b000e)) (q (ReplayFast.packedGroup 1 0x74c54887f106022844189849315262b24170893900e6293c2208445010e1b243538621015a130c35281510016018c06080c70a4606fc04c80950ff2) (ReplayFast.packedGroup 0 0x151a000c0048001000e194c54a8005001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408900400a000008080000000000004000000008400000810000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408900400a000008080000000000004000000008400000810000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408900400a000008080000000000004000000008400000810000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 52, 59, 82, 87, 122, 175, 183, 205, 207, 218, 228, 231, 235, 242] 0x408900400a000008080000000000004000000008400000810000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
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
