import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc658523e)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1dc33857) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe25bd24e)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x12223c46889) (leaf 0x63e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x113e2026a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ce19c31847) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd5da4246)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x7a0d416825)) (.fork (leaf 0x13224444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10960b264)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1e61dc39863) (leaf 0x1488e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee5d53a8)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xb5d64234)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x139842)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 17 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 1 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021842c851) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xcdd94242)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x104a07) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x102dfe260)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xde19c2782f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe75c738c)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6a8d3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x118e2a26c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde1b435863) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdcdb224a)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x20230440841)) (.fork (leaf 0x15a2744888d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x10e615266)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023fc6f8bf)) (.fork (leaf 0xfa1d439835) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12d82a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x11d88a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13b846)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 26 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xbe15c2781f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1620c417811) (leaf 0xc9d8c240)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x14620c11803)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xffdf825e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1bc35867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x128820)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c578a7)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13683c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13e675282))) (.fork (.fork (leaf 0x720d412815) (leaf 0xd95ab248)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15623c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1338b6)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf25dd256)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb9d6c236)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13a8c4)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 26 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe61ac31843) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x760d419813) (leaf 0xd1d9c244)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xbe15c0f817)) (.fork (leaf 0x2022043e841) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x105603262)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e634c59873)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xeadce252)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb1d5c2b6)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11c63126e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61bc3582b) (leaf 0x144681286))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdfdb824c)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x20238440861)) (.fork (leaf 0x15e27c4788b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x110e1a432)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x5602c)) (.fork (leaf 0xf21dc39837) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12e8ac)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc2d7e23c)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13c8c8)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c237c6d89f)) (.fork (leaf 0xc217c2b84f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1620c417829) (leaf 0xc7d8830e)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfedf625e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da394668ad)) (.fork (leaf 0xe21bc35867) (leaf 0x148689510))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe35bf37c)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2d44e895)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x114e2226a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x141852))) (.fork (.fork (leaf 0x720d419825) (leaf 0x124898)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x620bc1682b)) (.fork (leaf 0x19226444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10a60d264)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf05d9256)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb7d68236)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x12263d272)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0xd619c31823) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x122814)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xba1540e815)) (.fork (leaf 0x1021fc3d85f) (leaf 0x150870))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x103e00260)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021c436851) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1298a2)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc728e3)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11a62d26e)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61b43584b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x12689c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xde1ac2784b)) (.fork (leaf 0x19a2744680d) (leaf 0x15787e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x10fe18268)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x7)) (.fork (leaf 0xfa1d42a835) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf85e925a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xc0d7a2f2)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12964b276)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 30 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe17c2781f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820c416811) (leaf 0xcbd9031e)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x15222414809)) (.fork (leaf 0xfe1ec3986b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1308b0)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xe65c5388)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x17a2ec5a8b3)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11762744c)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21a433849) (leaf 0x142854))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdbdb024a)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x19a2444688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10d613266)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf45e1258)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xbcd722e2)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x125e44274)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 26 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x103163) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x123896)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14622c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x106e06262)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf61d439833) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xecdd2254)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x11a804)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e635270)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x145683504))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe0dba24c)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x2023c440871)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x111e1c436)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x6a054)) (.fork (leaf 0xee1cc33857) (leaf 0x14c868))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfbdf025c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc4581300)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d653278)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746689d)) (.fork (leaf 0x10815d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820c417829) (leaf 0xc758723e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2402803004003004)) (.fork (leaf 0xee19c2b837) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12f8ae)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21b43582d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe2dbe37a)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3345688d)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11462126a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd65a5348)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x7e0dc17827)) (.fork (leaf 0x19224444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12b826)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb6d66234)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12163b272)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce39471863)) (.fork (leaf 0xe61ac33863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0xced96242)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xde13c1780f)) (.fork (leaf 0x1021f43685d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1035ff260)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x108a0f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe7dc838e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be36c6b8d3)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13783e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61b435863) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdd5b324a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde19c27847)) (.fork (leaf 0x19a2b44888d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x134838)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x5)) (.fork (leaf 0x1ea1d439835) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf75e725a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbfd782ee)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x128649276)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 15 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x116a2b)) (.fork (leaf 0xfe17c2b81f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820c416829) (leaf 0xcad8e240)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x12222408809)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1005f93f0)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3bc738af)) (.fork (leaf 0xde1ac3382f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe5dc4250)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec568ab)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xae15429813) (leaf 0x116e2626c)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee39c638a7)) (.fork (leaf 0xe21a433849) (leaf 0x13f677282))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x12589a)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1622bc1882f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ce12266)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12c8a8)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbbd702de)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x125643274)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1c61cc35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xd2d9e33a)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xee15c1b817)) (.fork (leaf 0x20220430841) (leaf 0x1518f2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x105e04406)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1478de))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12a824)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb2d5e2ba)) (leaf 0x114197)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1388c0)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d239c54869)) (.fork (leaf 0xf61ac2582b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b924c)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xee1cc33863)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11161b434)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x5d03a)) (.fork (leaf 0xfe1dc39857) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xfb5ef25c)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12c651278)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xc217c2781f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x120810)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x11620c05803)) (.fork (leaf 0x1021e43a859) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xff5f725e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3945686d)) (.fork (leaf 0xe21bc3582f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xe45c124e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394568a5)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11562326a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c71867)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13de74282))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd85a9248)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xda1ac1682b)) (.fork (leaf 0x11e23445883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ae0e264)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1498e2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf15db256)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb8d6a236)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12363f272)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 14 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 28 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 25 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0xe619c31843) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd0d9a244)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xea1541a815)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x103145) (leaf 0x131832)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021c434851) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe9dcc252)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb0d5a2b2)) (leaf 0x115195)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11b62f26e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c72869)) (.fork (leaf 0xf61bc35863) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdf5b724c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2444788b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x110619430)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x4e01c)) (.fork (leaf 0xf21dc39867) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf95eb25a)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11e80c)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12a64d276)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 30 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 20 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021842e859) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x121892)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1025fd260)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1161ef)) (.fork (leaf 0x1de1bc3584f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe6dc638a)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3946a8c5)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11862926c)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1d21a433849) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdc5b124a)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10de14266)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2023fc778df)) (.fork (leaf 0xf21d439835) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xf55e3258)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xbdd742e6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x126e46274)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 15 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 26 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ce1bc33863) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xd4da2246)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1422741081d)) (.fork (leaf 0x14624c41803) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1328b4)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e61d439863) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeddd4254)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb4d62234)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11f637270)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239464869)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12781e)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023f44087d)) (.fork (leaf 0x11518f) (leaf 0x2bd))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1358ba)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11f80e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13d84a)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 4 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 17 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc6d8623e)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x610a212422843084)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x12f82e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x144858))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3344e88d)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe214427849) (leaf 0x113e2043e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd5da4346)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15a29416825)) (.fork (leaf 0x15224444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x10960b414)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeedd63aa)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb6565234)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1398c2)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1621c418811) (leaf 0xce595242)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1021f43d85d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x102dfe3fa)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe7dc8250)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x118e2a452)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61bc3686b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdcdb2362)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2744888d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x10e615428)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xea1cc2a835) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12d8aa)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbf57723a)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13b8c6)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 15 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 29 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1101df)) (.fork (leaf 0x1be17c2b84f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0xca58d240)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x18620c21803)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xffdf83ee)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e23bc738af)) (.fork (leaf 0xde1ac3384f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1288a0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1622bc568ab)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1368bc)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xd9dac248)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1622b41882d)) (.fork (leaf 0x19623c45883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10c611266)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12c828)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba56d236)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x124e42274)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xe61ac31823) (leaf 0x140850))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd259d338)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x13e25c0f817)) (.fork (leaf 0x2022043c841) (leaf 0x151872))) (.fork (.fork (leaf 0xce12423843) (leaf 0x105e04262)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61dc3a873) (leaf 0x14785e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xeb5cf252)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb255d2b8)) (leaf 0x32c3585b09812e24843016)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x138840)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c64869)) (.fork (leaf 0xf61ac3184b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdfdb836e)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xde1ac33863)) (.fork (leaf 0x15e27c4780f) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11161b268)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5702e)) (.fork (leaf 0xf21dc2b837) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xfadee25c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc357f23c)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12be50278)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 0 5 (by decide))⟩,(low h 75 [76, 73, 67, 91, 107, 11] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 13 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6b89f)) (.fork (leaf 0xc217c2b81f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820c417811) (leaf 0xc8589310)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1021e43b839) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da3946686d)) (.fork (leaf 0xe21bc3584f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe3dc037e)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544e895)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xe214427811) (leaf 0x114e22442)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c63867)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xd7da8248)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1922a444809) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10a60d418)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x149862))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf0dda256)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb8569236)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x122e3e272)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e639471863)) (.fork (leaf 0x1c61ac33863) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x122894)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x103e003fe)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021c436831) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe95cb252)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc738e3)) (leaf 0x10f195)) (.fork (.fork (leaf 0xb215422815) (leaf 0x11ae2e26e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61b43582b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdedb624c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb215c2a853)) (.fork (leaf 0x19a2b44680d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x110619268)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x87)) (.fork (leaf 0x1ea1d42a835) (leaf 0x160eba296))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf8dea25a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xc157b2f4)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x129e4c276)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 30 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 20 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846f8a1)) (.fork (leaf 0x10aa13) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x121812)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19222424809)) (.fork (leaf 0xfe1ec3983b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x101dfc260)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x114a27)) (.fork (leaf 0xde1ac2782f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe6dc6250)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da394668c5)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x117e2826c)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d21e434867) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdbdb035e)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xea1cc1a833)) (.fork (leaf 0x19a2744688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10d613424)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xf21d439855) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf4de2258)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xbd5732e4)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x126645274)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 15 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10a163) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xd45a1246)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x18622c41803) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x107607262)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xed5d3254)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xb4561234)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11ee36270)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a472869)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x145e84286))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe0dba372)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e440879)) (.fork (leaf 0x11018f) (leaf 0x2bb))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13583a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x73066)) (.fork (leaf 0xee1cc33837) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfbdf03de)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc4d82302)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12de54278)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10c15d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0xc758730c)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee1dc33857) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfe5f525e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1b43582d) (leaf 0x148689288))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe35bf24e)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17e2bc4f88f)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x114621440)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x124818)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xee19c1b827)) (.fork (leaf 0x15226444809) (leaf 0x153876))) (.fork (.fork (leaf 0x107147) (leaf 0x109e0c416)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12b8a6)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x11b806)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x121e3c272)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xd619c31843) (leaf 0x13766727e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcf597242)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7a0d40e815)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1035ff3fc)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021c436869) (leaf 0x14685c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x129822)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c728e3)) (leaf 0x3283505a09812a24842014)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1378be)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xda1ac3184b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12681c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xee19c2b847)) (.fork (leaf 0x19a2b44e88d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1348b8)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x85)) (.fork (leaf 0xf21d42a835) (leaf 0x14b866))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf7de825a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xc05792f0)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x128e4a276)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1181df)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0xcb58f240)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x130830)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de39c5786f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14585a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xe65c5250)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x17e2ec578ab)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11762726c)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21a433829) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xdb5af24a)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x720dc1a833)) (.fork (leaf 0x13a2444688b) (leaf 0x15587a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ce12422)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x110a1f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf3de0258)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xbc5712e0)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x125643484)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 29 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x123816)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x4207c0e81b)) (.fork (leaf 0x12622c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x106605262)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61d439853) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12a8a4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb355f2bc)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11de34270)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x145683286))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xf61cc35863)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x111e1c268)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x6704e)) (.fork (leaf 0xfe1dc39837) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xfb5ef3dc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc3d802fe)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12ce52278)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 21 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x120890)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x12620c09803)) (.fork (leaf 0x1021e43a839) (leaf 0x168eca592))) (.fork (.fork (leaf 0x10ca17) (leaf 0xff5f73ec)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe45c1380)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3945a8a5)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x115623444)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xd8daa248)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15623445883) (leaf 0x154878))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ae0e41a)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x159eac292))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf1ddc256)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb956b236)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a844)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 14 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0xe619c31823) (leaf 0x13866927e))) (.fork (.fork (leaf 0x760d419823) (leaf 0xd159b244)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2022043f87d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1318b2)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e638c69873)) (.fork (leaf 0x1021c434831) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xea5cd252)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb155b2b4)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11be3026e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf61bc3584b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xdf5b736c)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e27c4888f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x110e1a268)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x4f01e)) (.fork (leaf 0xf21dc39857) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12e82c)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11e88c)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13c848)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021842e851) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xcd593242)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x13a2340e80d)) (.fork (leaf 0xf61cc3583b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1025fd3f8)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4778e9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe75c7250)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c668cb)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x118629450)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21a433829) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdc5b1360)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2344580d) (leaf 0x185703604))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10de14426)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023fc778bf)) (.fork (leaf 0xfa1d439855) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xf5de4258)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x11d80a)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x126e4648a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 29 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 26 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 33 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd55a3246)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x14227c1081f)) (.fork (leaf 0x18628c41803) (leaf 0x152874))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x108e0a264)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148860))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee5d5254)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb5563234)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11fe38270)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239454869)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x146685286))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12789e)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023fc4087f)) (.fork (leaf 0x11718f) (leaf 0x2bf))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11361f26a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x79072)) (.fork (leaf 0x1ee1dc39837) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xfcdf225c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11f88e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13d8ca)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 1 4 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xde61bc88f688832c74599443d96ca0a545b3443b8c02180c1e0443991fa109424984368297052c0b38186857f0afc47a443788ee23f221acd29038a34aa1f1cc8307c63212210ccf919f621cc43a818a883f0c14090441d925e046a20dcc5518d5104e65f81bb19810f1e6a583c6880f109426643f192da13521a3c4a5068d0f2e38688f4879323dc24d8378838f071c6aa43c7838e354a1e2c86710ca242a1e1c41311ed0f0646888cf12150efe26b895b09990ef647d8859135621721d7c4e30456134a1d5c6dd0c4d0ea6479849b06990e9e11584d8838f353c0e38d50874b1ba4373818683ef07dc47942c1858223d215ec2bd11e90e8e39f870a87331f3c0c3437d86fa23da163c8f505fe0b1a1b5c2c711e90d9e26888fe86b723b43fc85d486b323cc0b7849504290d5e0b7844886ab058c1444353844a0b1a1a8c2c712be0b021a7c3e107ba06221a6c1f111e50d2e47f88b7119e0d2645988fe868b176447643438bba23b2199c647105e189a196c8f30d8a264435f432b824a049c0c4432589fa1332191c86910750c86266831f873e0e740c2431d87360e640c2431b9ae23602124c24917990c5e1248bca862b09245e4431384922f1a188c2491789075e0eb8ade861f075c56e430b83ae2b6a181c1d715b10c060eb8ad682e705cc56842d782e62b3a169c17315990ace0b98aca854705cc56441e183c22aca150c1e115610a7e0f08aae85370784556429983c22aaa13ec00b1545088e1118a5084f7088c52742798446293213bc2231495050e0a18a308423084451042758422287a109c2131425078e1098a1083bf280c0ef81e313e909ce0ef89f084df239c31e426d91ce16a2134c8e90689096605282578822045a12ac8f709260d041ba424d97c22f8c125c34311ed09265e08001178508560f688f28057045c015811c841b020c03d420987220f7419883d483cb28a451580938b4a024c47c41e1954e06845544173958a2b1c0b8c1710c9205cc47d417182e223ca0ebcad303662b520eaca931522299c49e8a68820b041453f400b94aa002c0f58223151a07545208a5114c2002c1118143151a07545478a7514ee299c5348a5d149e092451f41d594fe28dc4998a388017092c126822314a607ac5228215146a0844513820d03ae07840f2820903aa002c6bf8d7d136d002e00589c483ab07544e94209841227720f2c1e513d507860f089fa83af075c505420d841a2862126ca5514c9092e11181eb028629e453d8a6714d229545308a51148609265188a29125628aa0efc1df13be06344f041df83be278a111ca47035e29220f5c143042a28ca0a1c223049207ac0f181df140a281c4ff89f313ea27bc4f1814313c109261098a14844708445114215842a084c1068a16842b08445124213941a000c50742119436066450e420d83ae07ac50441d783c2075c4fc41e183ca07844f441e5841207944ed4209841208346be8d7b1369083600589c2841307544e841eb83ae078c4fb41d783c2075c4f341e183ca07844ec41e583ca07ac6bd8d79136507ae00589c083cb07544e741e383ae077c4f241d783c2075c4eb41e183c2078c6bc8d771361078e00589be83c307544e641df83ae27540ef81e11aea35cc4d641e1801626ea0efc1d51391075e0eb81df1aee35d44d741df801626f20ebc9cb03ab23a44e3400b91ca26e2004c00912fe002a0e4c00912fa002a0e3c00912f6002a0e2c00912f2002a0ddc00912e2002a003c00912c2002a002c0051236001a0d9c0051232001a0d7c005122e001a001c005122a001a000c0011226000a0d0c0011222000a0ccc001121e000a0c6c001121a000a0c5c8eb11ce241a0c4c8e911ca24120c3c8e711d6240a0c2c8e511d224020c1c8df001506063c5800682ff1e1c003417d8f02001a0bdc77f000d05e63be800682ef1dec00341758ec2000a0b3c61f0005053e30e8002829b16f4003414b8b26000a0a4c58f000d051e2c58006828b153c00141438a9a000a0a0c0070a96001209fc0070a92001209ec0070a8e001209cc0070a8a001209bc0070a860012097c0030a7e0002089c0030a7a0002088c0030a720002086c0030a6e0002084c52b001103fe292800881f7143400440f18a160022076c4a7001103a620e800881cf0d6400240e586aa0012071c3510009037e1a7800481bb0d3400240db8696001206cc3490009035e192800081ab0c8c00040d386420002068c31f0001033e18e8000819b0c6c00040bb862a002205cc313001102de0c48004816b061400240b383060012058c181000902be0bf8004815b05f400240ab82f60012054c14f000101fe0a6800080f3051c00040778286000203ac0bb000901ce05c800480e302dc002406d816a0012035c0b3000901a6058800480cf02bc0024065815a0012031c0ab00090186054800480bf01e4000405d80ee000202dc07500010166036800480af01ac002405580d20012029c067000900de03280048067018c002402f80c20012016c05f000900ae02e80048053016c0024027805e0002012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2a5c0f141a58a62069418082a315722a5414c41a5834a2b92298ca810637295c53540a793de029a13dc9ed014d088e18d822304f6359a111c2231add0c6e18d853104f63592298c2231ad910d621a8d270a62347221ac4351a610c5e18b8d250a62346a18bc4351a5d0c5618a8d230a62346218ac4351a590c4e189853319790c4e2098cc886170c2c2998cba8617104c663430386060c2c1268bec861714dc5fd43038a6a3022169c2d3060609345f543038a6e2fe2169c535180d0ace15982d3049a2fa2169c53717ed0ace29a8c0485370a6c159824d17cd0ace29b8bf4853714d4601424984920a6c2a38bb0853714e45df4277862e09dc2a38bae84ef14e45de4275862a09d42a38bac84eb14e45dd4273862609cc2a38baa84e714e45dc41e583ca0c2c1098abd05a507960d28ae883c7078c18182b305362aea0f1c1a515cd029e13b80a703ca09d40f182730a7510ae215882511f5163e68f849d1a41163641486310dc60c62221c2fd08850c8647f84f90641162e47f84fd064105460d081a902d205422c4c8f5033e091a2c3c199010201ea291c8f50e7e1c1a228c8fb09f21142000c0010a4516160cc80bf013e01ea257c28f02b212bc25544a78332028c03d446d8332129a230c86510ce11b423043a191fe0e84192458391ea0b441a9433383420cca2c0c3d312ce0f52292c0c9033202841ca82310a490b0e1eb893107a1073e47a82bf129e0b0a0e6c8f1039a25040e7441d883a047a05ec1af0179135626a88fe899b133447f4449889223ea1d9c3b311f115fe43088fa8afb216c47d457b90ae23ea293c85f11f507260e485268af3175447645778bae23b22bac70d11e915ce38488f4864f00041934423834205421d8c3b111f10ed61da88f8876f0edc47c43bb877623e20ddc1bb08450ee61dc88f88963066403d40f981f223b2080c10111d903f607e88ec8063063401841f383e623ca0e2c1c5096107be0f788f283a7074c478406f839a23c2001c00300dd15be0e788f083a30744478447f88fe23f223cc47911f911f623e88fc88f711ec47e43198342189a003c00706310dde1bb88f68903120447e456b839223621bfc37f11ed0dd61ba88f68acf22cc47f44cf899e23fa296c2c311e90b1616288f4853f1c2c47a42798e0e23d2004c0090a5900f601e88f084270a7c13c8a9b15262a442b38279153607545488a93153a181453f8a8314da2954109456791da04b213cc2790ace15ac13c8a55042629bc52b8277014e079413a81e30a7609cc4f6891f13dd15ae13c8a6914da2954109456794ce29b452a82128acb08942b0c2f90591157e47a8709132e1c322aec3d3069e0f7c1ed820b041e24220e5c1cb11e1155e1ae835f030909f647d850511f605bc13e455591e606a40b482148a7714ec500452f8a5e35122a9c52f1a8509e613c8a8883cb079451640a7814e28ea2a8c2030dae23ca2a7c0a5060a09fa2a6cc830fbe321220bc2fd082e17c408c454b8daa087c0c58549800a06222a3cba705fa2e922a2cb7516a22d622a1c73f0e0d150600083910a45127624e88f688a30d0422841f583ea23ca29fc8bb116e242a29ec50504fd0c3647a819f059e0b1217ec2fd061a1d0c47942fd85fa23d2123c8f505aa0afa122c247048a06121dfc3bf11fd13fe0cf82be86f70dec47b427d894213fa0f5c18d0aa9056e0ad88f083c31f0c3df81868237046c498812083af0f7c1ed890882e730cc1c78c34828726843f6400b8a7a14fc0eb817304222b0c0f0800b14aa050c52e827d03aa29c2005c27d03aa07ac53a8a8b00162a9229fc1a515d914f657f8af0854306945754211854214f413c8a8b042207ac53b453d954209e45438a7f153e2a4c49f8a9084f308445398a550427077c52c421183be050c52f41df84f214f429f8211042614ec0ef453f83ca28ba29ec0a7147914ee4fe805113fd14e65d98007176914de5f7800517e114d65fe836117fd14ce65983c3196914c668b888b1a2914be6a084e51a7d09ee6b081c91ac5088e6b480091ad507ae0a18a630446029c0f58a40828709ec29781e5028514be0538a3e83cb28a40f288ed011e28aa0d2cae111e22b8c0d288fc82cb05940fd81f48a5723cc0ff80430699029e51b80a7147114a65488a930c32184c0c54525810a01ea0f8c7910ff2156c3d141ed91e607b405681f08a470cec1ae83268a431f0447f451b91f2268c28ac7d511f1144611089088a1f11dc286c09d0311134e26988fe8a170f3406e83d289ff0d0422444ed80960dd2272c8c109ca23fa275c5ff0315135e11382290309134617188f0897b2424179828d050912e62ed88ec895f24b413144ad91e20654478815903f60742255c28f02b20992254c4e705260982253c22900f5129606280c70309128e21984310309127e24284871211124647b83c306fd123e3d887bb031512263e088f886c323f41b088f688ef09fc14280af08e70a440c4446d8c2a185c485446190d6219c43288690316183c308890a88bb33e44368cfa88b7097c493826288b30d8423e44578d7623ca1e4c8fd08fe25a423c435191ea0bfc0c8835080a3014447b43a789fa0e9a06dc8f311ee0f2424d83a906ea07b406d8455815a06221ccc7d1073100d601a88f0889f1e3c0c3444d9a8e14246a4444b928a07ca221c2b10e19)) (q (ReplayFast.packedGroup 6 0x29c15141a58b1e029c0d242998b1e029c14c41d58b1e029c0ea45b1801616c2299c27b0a6510d613d84348b4f09ec2d3431784f60c5a2e6c65f0b99172e32f85ca8617100418543138802329418946938cbe3342348c65f19a5160e0b68422835723d417c8582806f072c01b81d0834f069c0d581848a87150c47a468f88fa2544240468d887a2dca2cdc8f105aa067c0e5453787ce038c0c443ef91fa126c0d8843687cf0f9c1f7890884ef1924200865f04f62d4421e84bd16de14c45c582770b360b4c29b8c170b7a30ac20d8c410b82314c2e48c670b9631ec2ea8c8f0a66327c0e3830b0cf6334c1e38cdf0b4a33c46808316839f23d416881ce8d172a4c3028a9083bf23e462d83e303bd1a2640f85e7107d1a1e47a81ad05ee0b12296c8f505f2030c296468588f225cc23d4683810e0a44132436b85ee0daa340cc1f188619fe6138c0b182519e60e385a5078e19ea22fc86d08be23ea2d7c3c306e9084e24d88fc8017163c2d78213160619f433c800a8427084c005467d84062bba32fc8fd199610ac666458f956a056c55b427b8b1e23f2053c0a70cbe23b42b4827a880332a46538401100e23b233dcd5f044519e60f282108cef23ec1a08493089119d645788ab0af501060208035006119ce1fe83ff12110d4647a80c306a119ae1e1880b07ad19a62b881ea8ccf0ce41ee82c28ccb2a4c0968a908cc7012c313c039006117c60c585f10eda06043d545ff91da17fc2b186270cc326242bb46278c4e23b204bc09700f90b0647a82d5033e0b0231cc3850311078e47a82f70c71077e6318c77191507560ef81d503c5197e13d803d014d19766098c268cb733e443f8cfa84072c5c1018b188cb3320c1f98c848caf336c6764655814a045a329c11f0a160caa328c23b047a0612327c22f04620612326c0990179192e58b86cf163119265e7877317a1100665384011951191618c81868c830bfc08b463d98ce18ee63d8c8e80fb01f42584639835a0af231ac631030d18ce66f862f99e23402316c533062e071c2d282a1078e0c3a1a8c8f505aa0d420a4cb4516b1051e47685630f4a051c0a48989097118a647a82bd129614b22acc55903d5189e2b185ff0971189647f823309c6133a311c8fd035a126c21b46218a0a05bc2a7461f85f2045a0a3c149028e15da30ec8ed0bfa16741a2461b8bce17c230bc283128a0a1230ac1870c0e07aa308c5e103e90efe47f84fd077d183e338819f04f118362ad81ea8c17134416785748c130a3c0b185e28c0f19bc33681868c07066c0c2460185ee0b222fdc15702d6108a2fcc157031e108a2fbc291013a0a0a2fac8ed0e3a17f42ce87f9068917ce4668771107517c6420883f0eda18dc0c545ed8fde1fdc1e245eb9042208c0c34205840a082c1a745e9847605422f3c86910d6062a048c0910127024c47645e585fa0bdc2ba45e3850e24d4144444b91e6112c1a645e185e20c1c48443af875e23fa2efc243048206122eec73b0e2a15d22edc1fb03fe0d3a175c2d505d615d22d6c42f085a06122d5c1fb03fe0622236c2f705aa064416440818146020423645a191e20b840ab81ca8803100440088f88b3f023447c4599904e20a40c34237846e055c12e4597991e32441f18c7718b2318a2cac8f50cde09e207ec8ed020224a407e459391f614140b684488b2330e4626454b981e308a29ccc0f185114d629c85348a772dac5c0453196d62e1a25ecb4116a90c465a08b5a85470a8c599429b95ea2c3a139caf51611093612685a118750936126859f18490936126827305360c445eb424d849a3042139c4bd04e616645cc44bd897a165c5c144bd897a16545b644bd897a164c5ab44bd897a16445a144bd854614ec59a430192b6138426e84bc854706941808b1e834b06941518b0a841b0664009831d0419069614c81a515ed01ee0cc80c5010608f403d452f8d9e085c2a543ab8cda208c0d086470c620eaa18dc8150b59077e0ef85aa83c7077c54181e30a622a6214cc1df05320c6c5424435886a14ba2d3c4350b4d14ce29985a68bb333d468345d799ee34122eaccf51a09173666a8ce48b97335467145c999460c4a2e3cc811929171663f8c948b87320464945c198fe324a2dfcc5518d916f66178c448b7730c462345b98606306a29bc537183509265c682488b6f2e3c124459b971e166a2dacb6116ed16ce5b18b788b632cec5a6400b80162caa2d7c00b165116ae541829883bf16ac0ef8a5a8b57295c53742239ab2088a187cd5704450b5e6ac8d5c8543355c6ae421184222c4a109c2111621002e108800b162907960f28af8842316ac150830f05ae084c1088ac08b57079457e45a983ca2bea111cd5b0445071e6a681c68a5f34f429745a79a7614ba2a9cd390aa5169669b8552886b344c21a45339a2210d218bcd0d062d0c566858314862732c4189430b995e0c2a209ccad082614cc65c4413882633122d0cc210b3f0934606430397ba0c0a29bcbdf06050b4e5ed82d285672f64159453597aa0a6a126c3110a6a14dc5e9824d17c914de29b8bf28a6b14d46004249974209222cdcba3049109de5cf82768a8f2e7413b4275973609d229ccb9704e50c462cc83110a722e542a38ba88a7314e45db459996fe165e5b4859596a6164e59f8591966214ee58d8301960e0a8e0d28af28533) (ReplayFast.packedGroup 6 0x1a4036806101791c16578829b11e22c845918203160609ca381c39303ae0f52300c2250c010afe47a82d1094a0afa380c08d04b91bfe1cb87c111f11be62b487a28def098c107c92d04c9081e103820f069d13a627481c88de723d415f893b058916ce2d98b5116b91bb628f84a309991b6e45f8838829b15dc0a685788d230b44308c23305910dae47a81ad06d5173661987b918690fe624c83f88b9723cc1ef83db0bb61842189c3130b990ace18985ca84eb09d4159464984222c9a2e6c6910b990c0e3488ce085a70b4c324830318391b661698c188daf0b4c60b46d3893a23f2171c2e311e1036e20e80da8d8f04dc363464d80421932331c0c10cc517762ee88f48bf7063c2fd420d801a0832151c04905450af615e88f48d1f1a3c47e426d811e09b214dc5a90535047e08f893b02311b46213842903090b36166849e8d9b109447d430b993e0c2a365c04d00611b1e2f386371075189e1688260880303240658184871310042e542a38182064c31341a587121b1c4844121834a0a8c22082031605047608e892302410186030806504c11a4e64584138d26326c209406d80da01d4130406980d201c413046138c26105a364c021003e0064239864c82632a4c54881308d8f30cc3638c34871330d4619838911ed0e361c4838d12111b1e1c688f68d8b1f141c988f8889f1e442274613809e23ca26ac8ff099e25bc26a412d825a184c47646658cca29540ea8a7f0d16030c53382988ccb23b45348a550cc91b0e17c811c8d8303940c446bf84ba01ac13146bd96b22dba35dc8ed14d21992319c3170d2218ca2c7c41b18a61704633840118f6163a0b2c16511e51936195864c88e70a3c23946b989c6136235bc7c70f96061a15ec2c512720af235ac8fb103e179c29346b1844a12a22cfc8f706f6258c1bc44f385f20a4c27980a505090e8e1d188f488d723c416a806e843b11ac231834c8433086410e890889630284258457d817e03040c2448d8d22337a0c1c0a50d5d02460c18091097612fc262848d03420e643c887c90fda0f0c1e980a48ad70cd41eb44c38e3e22142b5448d8fe6167c3594461811a12220c1c57d0122147c25d84c3097e131c26288b111da1fe416e86b511da0b7447a848d084605c40d0871d0e561ca412e808f0d6e05b447d87c907321ae423081830d611ae6476855b09711ade35b81a10b2a0e6235bc15111e51ac635886748d6b157c0a888f28afb22bc2be4117822e24dc08c46b38ff61fcc1db46b184960b0a357c3d312c60f42356c1d1006e1152353c33503110eee47c83bb12520ed22bec091097e131c26284c311e2066c0ab842302e21f24455816d0afa092c161457f91f615fc4c8857c89a302941e9409181221f0447c448d833623c220ec8f711e6011c24d837900b20ea216fc04508390b760ab88f081271c742d18578811f023c0494287808a0622133c16b089102ee125869a81230a1c23882670122147c28985190976130c26382df017623d437088f1091a157c38e88ed00760b72246c8f3093623da05dc48d00ee097412f84d101760fe447988b10abd1236211815711e10fe624681d685bf0d3c1fc842302a623c216ec8f511e2197c355806f0dc21a8c16e855f03ae1234479428784ce024428f85130a3212ec26184bf098e1a9c23a82df11e10a0e143892f05051a7647981f3124207d216fc6af0d5a23d437083dd0e3a1a742af834f11e616ac0b482de8d5b1ab432f88f50dc20b7c476803b00ee15ba356c6ad07f2108a357c1570846097c12e80af017613441a781d7043a15bc01488b10d3d1aae0ab82e104b91a9e23e819b11e1197e10c821d03ad0b7e47a865f0aea1c7416f86a285cf0b9c12e43f585fa0fd2133c0910a26146425d84c704ce23c232fc2fd07e90fe60af834e84cf12140ab81d705b20a3413343f5814a09fa16fc03b11d9024628f85130a3212ec26184bf098e0244235846311e222c41fa83f905be055c21143f9811a23b432f834e85bf121447a807703ae086416f81d3007623b438e828d04c50fd61e5855f05fa23cc1fa816903e90fd60fe85ab07f20fd424f4197860a0852048c51f0976130c25f84c70d5e147c04888f103361a9a048c8b101220234476835b0abe15a42b988f311e2065c35546af811a23b432f834e8d5b054c1a746a791e2134435346ab83fe0732354c55f0aea0bf40fb46a782ae00da352c15b0add1a8e390806e8d43029408c469f8796157c17e834c8cbf23d435086e102aa0544147815f11e6098c21186710cbe1a7a350c69d11e11a7e268829e8d3b23d40cd8153084602bc0ae88f30abe1c743958262864b0c94015850b03110c96092809b0239087e47f823f0649085e58b8b19042e087c0c4469b88221a6605283cc89d717f42754697839602cc037469584ba02d41304129825204ac484416182aa0584211467b81ce06220cec19d0395199614c86648cbf0bf414343b191f20ec44b583b28c5b23e41c985c989c60eca2c7cc8f0b96327c2ea830b0a661a440e38cdf0cf633c41e38d01062e16920f2c58f160a23cc4788af1040607945868b2084f709ec31644018802172218ac27b0629104e20084128b53163c2d445358c9214d2159c64905650b4e32482d28b7319242dc424d8b1e0792108c58f0421029e053858f0c92093462642a38b1e))) (q (q (ReplayFast.packedGroup 6 0x14a23cac39f0f291ebe0ab85828a5f14bc58c476b873e1daa3d6cc3d0c4d1ea618282588f4f09cc2204239846a08e40c242f185e2001a3cfc06500ea1aba3cec15903a506ae47a80c303551e5605083cc8503255c140479382d2153a12fc25f12820982134c24b04d11e3622084bc8f170d3c28645cd986630d42e687b512151e2663b8c3d0c4e318a1c2cc33070a30d23c3c07307a91b3e58b8b19042e06bc3674779891a34d43bc467b98ee1a4a286c3d707a60cd42864275970a09d2033c3d700ce19ea3c2c0a50e551dee18585d5091a1de66788d01062e03fa386c70d031118be27784dd09a509ee2ea848d0c5e09ea33cc67903091dde05281168adb030c16885648ab315b42ac47758e7e150c4cc829e814f302c05345918a961642287c6090a1d1c9e20d872685df23d4345875885970bbc16582c48e4f17041c446d58cb206241f6cc8307da3212344caf10241057e0af87768c6f04dc09e86370d111b3e36786d503151c2e0ab870a854b2d941528b668e2f055c211416d806a05b21f4cc8307d23212376c55b0af119e618f80008b4b16941e3458f85c60b3c2b9444d8eea163a090c77514aa048213bc717089a09da13dc44d04f5164638b85908b7f1c5c2df441b8e2e106a0eaca5503a911063ba84408b631dd42d8400b8eea002c59d8b4e838f11340e343c7889a0f1a313c71718a1169e3ba8b388b271dd459b43b18e2e314a0b6c03f0061029e3ba871714aa307c05340ff889a169c33c40ed8a0a0ae415d88f70ef223f424982b5018a031c37687c1086e155c1e48341055e1df42c988f911160d0440f816d0e4e108c43680ed02b61e1441e84e5117e1dec3b98627076203fc1fe87208f0b1c9c211886d0f07056c0fe4781869e23e23bcc77911f91dee45e808d11f114c629882748ddb23fc37684f90ef623e23bfc74f0f820ee2376c8ff09f20e4c37646c180e6015c360477d881e00223bdc7c10d8a13323bcc429084e12923bbc153084515165af8544840f0bf41578574840b081410381d68687181c39f871285530d144c18342854b0aa415281888eeb2cb41168b2e8d1b2d445ae868c8b3f04d408c417780a2167a0b3c48d19e1052e0bb8167029623fa3b3c34f07691d8e43488408c07068c30146bb895e05e22cdc53b0a6901ee051839500f50c8e47a82f9080218a214cc185094a0c7c25341818ff21e443f6417988e60624045826482cf06040bc817711f623b43b1839902ce0c8a0c0c7c111f2023452a8c0b0f9e05e41168b2d02ee0a6447d817711fa08b4002832310d2056c1688841111623c42cd803b0de2060214cc8f516f61b841d28b3d16a21d8c21e85b10d7616d42d48249042216e459c8b4916ba2dcc5c485470dae22c46998d0905311c961ea893507ad0606239826482f305e40c0857e8c7f0d84306458f94aa23c410b81310241145659e843d168a1af2210c2f9033e0b54061851f05910a663e088f907c6325c6a4813f027223ec2108ce719ae21a42bf8179183e30d42de8c2b18820a6218dc88b08f50a6637f87c90f8231246378c5b0b1d0a261b0862311ed09be239828884db295414c86ba82ff2d1c5ac873082ef05dc0bf857e82fb0294392417b8dae30aa0a5c13f11f604e40a585e70afd052e3b3822d11f605e43ba817d02f623f445883af0a2a04fc0a0883b02b6059c137814b0c7e0c6c13643af89fa0e4c271836712ee0eba3b5c0a307991d9e0be86f110751d963fc88ec8d171b7436f818684db04343b1826d0a2b23e44d0851485330a640ea868b14fd1d8e2ad87910ff21ea23b0c1ad0c01099e47d85ad0682099a3afc15b107113fe47a82cf11ea08cc27f419d91e200e40ce475d91da049c3a846998a0a1a623adc3410a0a1a6a3acc8f50e3a157a3abc0a5079d1d5613a8b6f17091d4e1c881848c9302dc0c4441380fe09fa1e7c3cd12d60f3a1a9c8f5059e0d4a0efc1df082516de1a7866707a6026c0c442758c9209d229ac6490a69151e324854689bf19242db42498c920922053c649014d136e282809d07a10cc61c88331064d04ce2058133024502b605680ab03a1112626d84df00d102c647d834108a202c422441c989be0722361c0a50d851d46476803b01f91d3e1cb87c511f119ae1e1866b00ce1b023a6c8f50cda148a3a5c8fd084a11f202ec05b00ba09fa229c16f08a5017e02d805f07991d26057818880cf0f5c03383cc8a0f13e428385668e8f0b3c3004745985a1a023a1c7c111fd1cf63e488fe8b0f08e41cf80a10b0d1cde2a68c6e8237013c08d442b885623f239ac5710c19078e47a86871272078a398c43d16dd1cbe6198c3502e618e2395c2f9050a02bc13f47278926114a364c0870d911c9617c827e80e301c4142472382e20a0a390c293051a2422372c09902390dee47b837f12460dea371c6e30dca061a247cc33091e30d238fc8f70942013c1ba435791f612841ab464997260b8c5c842118c92084438d8b0c84230844592471b962e2c64582895516051c5e62483970f8a23e2388c5990c891c3e41b89a710711c3647b833507ae03941be46d38da610da25ac4e5096a159a385c2270852160a359c0d901ba0ee21d9c7f30ff61acc07183b286af23ec27d83568ab31e442ac47098346198a383c57d041907f641d899b107d01a610081fd121101860c484730116) (ReplayFast.packedGroup 6 0x1e2c1a783730d5e155405185568547155c1c240fd83f6172a07bc0f70ee6147c14e897711da1ff4479819501fa22bc3e487f905460d841af87ed0786147c47a86e10e3a0f2c17e87fd11e6126c26284bf0a261464027864d0ad6216a151c49b032a11f44458801054515ae0f6855c85471b6c318839881fb1f0447c40f791ee131425d84bf098e147c3e087c911f210443c3809101fa1f0447c84bf0f92131447b84110f0e024428f81950936013c07b88ed10b616ac2ed856a81fb23cc3fe88ed077612c42ab80fc81ef23e414e84c50976131c1dd82a306be137a07ac0f501ee01ba2e5c16303e90256479849b032a210c47985cb069d01f604a807c8c9b026c050864c89bf131c25883e10c9903f614e84c70a3e1ff447684b10c0623d437085130a320f841ef80910afa061401c816d069e157c34b82e3090a03f2258c0a109bd0a8e2be82a309620612326c09103090a764bb829d002e004400a867911ed0a7626284bf019a23dc3e4869a852f193414b829d1211172e0b185ca90bb222c23e485b91ea1b8438e869e90b323d43038522908723cc0ca849b1085215e47b804510ae0e2c1c3485786f2122c390469791ea1b842af82e30d2d215616c82628af71274249849b0af6191c47948538c8e191227bc8f30936013c27b46138aea157c30946cb88620002039c07300c60f4a0d3c1a70d9521460b8827e8f0f007c00c809b069e0f4a08fc09b0f0e047a3fac8ed0b461fd41a2406b80ea01ac1da40bd87c2026c09280bc81ff0c5c07f484f8f8223fa426c48508f5189e31388f086fb23dc1bb896906f9212e3e188f890930e2c0e24217842e23c22a7c1630a9d211e28480a50a15211637f83dd0775210e0ff80470895189647f851f0c4914b647a82d1044a14b241fc4f906821e542ab48378822095229ec16f0a7918e61c78638906b207c47d477d88361702278c7c107410a4e11584f105260a123bdc16303110e1e23983870e4114be0ca85ab03f10e16384818482e71eb4297838502e60a942cd44f7860a155220cc4f7083200223a2c5030ef9114e282834108a506c60d88185009a0d622e3cc130e8a30b42d385bb18f60ec42e3877a905f02442ab482b8f3e06223aec30506b106c60d8882a8517058c14545fb846a17ea058c8fb09f202c20ddc04f060a1dda095c12b037519de684831689eb13d4484466b91f613e433b400f8786126c47d800f04a9162e05186ae84a708ac26a858b02d2054412985e28b0b1d7436b85848923233427f400f91f6013402384f90682003c0588491063e19aa35ecb450d7a09d2416c8fb09f2003a372c1250dc91dde2088776905706a40c2481b96de151a360c6c10b01161661585848fff23b43ff881a893b127447e482998820ec2413c51f0f8223fa412c88b10431dc43d1481d80a2161a160c0c30581206e37681e09033128c1e448178cde07820d7c72f035e123a111c64f057d071e0e38222902b156c2f5481387261892408c88110ca2102407c15702a1115e479873f08ad202e36c8c2a8c7b00ec0e64585988218f229dc53b091d0ba6121858483930ba40e44807894619e2322c6070c89198e3318331030920160cd8716900723c413a8b7b061d200644581f08e17066c38543a789c60e4c1d347d78b1e0972297cc15181614ba3c9c5a70fad134627e84d089ff061c2f5863110710b1647a819f09fe24ec162462b89ca22f426a456189fa09043c943198c560c62187c2cf0ac10a86150830e8ffb23d4370871d0abd1dae27e876a8ac310042b047d588021f523f8c43d15e209341088b3d16922d445ae8b73161a23c43da854716f61454167859304e619942b247e98ab6061a049c8ed0ffe156c04947e592ea133a3f1c1d504e51f8662085a68fbf138c04682608fbb302c29747af8c0e1d1a383c39303ae0f4a2dfcc7d191d086e58b821b163114be29c8435183e152a18accfd062911de010809908ed099e2978b16801f004c007826689bf004c00a870685a7137c169424984920b4a2dcc4df0b710b5e12485b8838f071c16b42a1838e0a821d8c3b10b7d19461d88c688b4f0ec463342118422169a2a3cb8b0a8d164e59185928533194414c466b901619aa3bac2270f5d18be31788fe8e8f1dd447a46ed8dda23b2210c23f08410ebe1d788fe8e6b19bc39a46c7827a1b1a326c01f0c990aa615488ec8b0f1e443064331817e161a197c32906610b7e09382de864f0cbc193419383221d1a0c7c193031e06123edcc2b1881022e04580bc8e531ca438c83c48ef70e24647877a8fb30bf417c82788b1b2dbc2984093812623b2030c4af09c60182162c8f5059e08cc16241298c8e163207ec12901f91f5e2e08c7b0712323c185875d99ce23ec66b845d04f51c1622083108c5323d417c823f0c51115e2b884568c7b0ec431e830a8d4b1d741a7462783a224742b741e583ca164a2a9c7050b2510d661f8626878f16ac3524315886a0c540e3855305ae0f1c111479588221e523eac2ff05911f4e04481888a7706cc39745358a7614d2258c08309611eee0e9815b10711ec61818cf08a771e3429d444d94ce2bc43d88441000a11323d3caf111e223cc58282030f4d091e47a84a5048d0d4e17c83528f73131c25d825c8f6f00ec0e947b59712151a3d9cb210b251ec653388ed15e223c422081210c96)) (q (ReplayFast.packedGroup 6 0x211a07ec0fd11e5100e250845287f319b440b41c987fe07221f8c227101d0f3621782410b050e6e47f83f10999093e12788f481070e6c04140598cda016203ec0bf00f902f604480bc876b0e74365438586be1c221c0c01d0032085a1b7c023003e085a0f9c8f306e20dbc19a85ab03e50dfe052861e805f0dfc017837486e723f421b894d09010d3640f88bf0c3502a60548412868f1a24478425183ea0944324434591ee06541b0849b086d0cde0ad863104c50cce47d864710a620cc293431f890e13a217ac3fb00d10ba637786eb05510b660ca88f0853f1b8445f8566853b011c1a6428b91e606b424d82f704d10a0e115872104c505b60b688fa84d3112c0fa80470ef509460fa802d0429093e14f899904f107be4a481ee843b1c742bb83450ac616742f341cb845a1b84255408381060ba20bbc411023105b619b8356829f065423d410789ca138c2b340f7844a0b3c25740f5802e004418f84fd079903a6445847881b71cac0c440bb886210cc26582468163155c21c409585a2138c1198700812308cc2718694811f23b43fc85fe80d711cc0c4845b01560a0a02cc6e7066501360b181f5016e178a024c28f0515003e00788f0807f016422a400f8fa2003a01ac3810e4100c604686ab0545003e28f8489001e03dc14e84c5097612fc26385130a3225dc22787910b3223d43c783a511ee1f2445580350f9223dc1b08493007e23d447b844f0f2216643c783a506c200c441b403f8162013201ac8fb007e012422c88f5074a029401a86ae809b23dc2088837008a16da024c0bb0af500c60d0804b009e00c40c2403f8c060654018c08511e600c4429403587b60f7c242849f012a1c84429815b10a900c60ad814f0fad003e00787730f921f0447c84c5009a1fe43f683c300620f742684031897e1f0447c84c50f92003c3b9804d0ff2147c3f683c30f0e024445880f7053a12ec263851300620b8c17089410c16157c17e88f3032a16ac01a88f30b56065416c88f9049e0ed41fc852b01b500d612f808f010a15e40c28569009208742b740318f8223e40078773009a1fe43f683c301ee131c0748061097e1f0447c84c50f921e1c048829d010a06140c686030fa2147c45887cf115e131c2898519006a00fc018865f09a100c60e981cd02b609442428469006201ac479821d05ea041c38340e98f821f240078773009a1f4428f88f511621f3c25f88f9098a1fe43f683c30f0e024407488f901ee0a7426284bb098e144c28c808d06620eec258857d0d2a18b430183df07b60d3c10c816d08d203d2074c0f70976131c289851904be1ee434a862d076a056c0c480e90cbe072c23a819508e223cc303860f07ea1c840b887110ab607ac47b838b02ed072e0c483c30a3e23d43fc829d098a12fc2898519080610141a381cb090a1c820e5c1cd005200d4019864d079a105c13c860711e61d74421826881b71d2434e406b91ea1c8c322404d8f8223e407b84c50976131c47682e1011a1f7c422869500d60dca007c8f7009a222c06d804d111612fc3e088f9098a1f242088787114e22bc07b829d0976131c2898519070a056c0ac81fd001e180c23a87950142021419a86af04be06241ed8856801f147c47a800f009a222c25f87c111f213143e484110f0e024445888af01ee0a7425d84c70a2614644bb81cb0c9a061435783cd0a1602141ef83db069e0d0412f8219008a23ec0e6886d0066046442b80b908de21240eb4385897e1f0447c84c50f9210443c3809101ee0a7425d84c704ba098c2e580850c06061401b81d1009602dc38640db8a3e0a743e484bf0f8223e426284111162144c28c897705c6182c2af82fd11e6065424d804f01b611f2106c3310545072e3e887cf031a0d7c1cc885d0936124c479885311f5013625f87c111f213143e484110f0e024445388b1115e03dc14e84bb098e1d7c2aa88ed0ff220e4026858f029e07c41cc404d84ba098c2e5804d010a253423181850f461eac02585690f760de405b863881b71a7c0f6835f0c9a1572026c55511da097404286030df2072a007c8f7041a147c3e788b10fa22164479819511ea1f243e088f9114e22bc07b84c5097612fc263875f1082155447687f911ee1fb41e1800f05c6110c30483850839003e404880d078623dc26384bb01ee1f0447c855511da147c3e788b10fa221644798195053a23d44bb825d0d7e02140488557030a003c02687290886036a106c88b0a3e1f3c45887d110b223cc07b84c7097e13143e487c111f215ac25688851102065445388af097625dc24d885d0b96056c0ab81fd0aae021412f879f0cf2147c3e788b10fa22164479849b11ea1f243e088f912ee203440484510e7615d438c820d11d919e63f687f9076623b42d5863d8c7a0622228c90b078a21ec22845cb8976131c12e86bf010a20ba2b5c8f305c2182c47682fd0c121fe447b87ed10860f0c3c5441d883a1e2a2aac2e10e0103de07b88f689bf0d843f644b18c9a131425d84bf098e12c426f818507a602441e180890fda050c3fd83b681ef1f2407b437386560a7404881890afa1d4207bc7c101ee0a7426284bf098e23e420884b10f0e0244151420d8936065426284bf098e144c28c8385128a155435783e1040a02440f9855706e20dcc02f820c8aab028c04e882e870b210c24d819501fa) (ReplayFast.packedGroup 6 0x23fc2168320804b017c47984a1068204a41e182b5055e009415782b900be23cc250812907860ad415d801311fa0954478816b07910096012818500b614f2012c0270049017e02f818105720aec47e816109a21f3c3e8811f08010586249843680bf05842bd834102520f0c21f805f04aa23f20c0c8ff0302109447e418191fe13e415a82bb0d8a13320b0c2b505760ccc0b088ff09f21b1426641618302167c15d82b90666009c1a088fd0792222c3e787d10b6e047e30386ff0af603b447687f906c20d0415c82b5034205841cc87350c7e156c028811f0f4916de2bd812907860614282805e8b3f167c24988fc8b3f0ccc15c82bb086d166607a85de8aab1f2437f875a885f10bc2fd452b8b76307c61543bb86de0e0447c808d07260d3c1db83bb0aaa0ffc22187870a55160e027849b06e915de47e849b09d103d620880a5067603d22a2c26d04e514ae06c821687ef23e404483f707fa0ee2092c1250136048a0cbc8f302de065a27fc76d10d215aa277c73104e9036606c80e307ad137e58687b2896b23e40eb83ba896322fc28288fb103e132a176c2ed05f624221c8c8ff06760e44208869b0e4a14241a7829f01ed0f4e11088f0877b23ec250882c866f2d745b94181857223f415a82af030223da03ac06500ea0f4a199c57b11f604a41e188f70682141402f825511f90096012837484ab23dc21486d10aae009412a412991fa04a447f8333086610c42004333856a0aec09483a0841f212c27f4129825223b4061412991fa04a20bac15b041e0cda094c7c111f204a4125857b014a0ccc0ba86e90dce14aa199c8fb0a0a0f3c20888f682eb15ec05280c90f8223e41de812904960ad415581750a120f3c20888f682eb029412586ff096205d420888f682eb1f0447c83dd0dfe207c052824b079e1a6425a84cb02ea1f4429588f70342104c1998557066e1274017847289630f5420888f6880f128c1d343bd91e604a412582bb05720ad415780c911ee084c20384ee86b3160c476418191f623cc13e88f30a7a016c0c0416b82d623ca0c0c6d1004a0d62094c8fd030223ec0948429084e1002129ccd7168e15142dc82530b7a1c9a056c0b5015a178a00fc09d003d0606094818101a610040d088fd0196032425188ff0186137c4764181818604a447e88ed0196032436884a311fe0ef42158509096215fc0c080c311fa032c09480c9094623fc47684b10c8e137a0c0c7cf03020e943e886451066132a26fc181073112c647e88f30962126c47b44b18252032415c82af080f23cc47b8411009e101c1ba43bd825215ec15a83bd0802035c069869b11ed101e2bb80d4877b01fc0be432f881e242218cc4f90d7109de20388fe825323dc47e82bb0572137c47e82bb057216dc21b849309622c0c20b800b0cca154c5a585b30b321f3c67382b9057616dc2cf881f08ba302c68488f30af631bc66b82b50b961e4460f83a5192e1f043e8839911f2316c30381a102520c6432383e311e22bc459e80f7077a19d4139868d168a06bc4348d3316a21fc42dc8b590a2a1b5c13b85c708821b3c19788028b97172c3f644df91f603b424988ed086e1fe426f45cb8ff223b406145b786c21fb43fc88ed0185167e15d82b90da60d843f687f911da030a2ccc2bb056a0e822c7c33b079d12c615d82b5096213c447c44b1896223c22c2c81311fd12c647b82b505760ca447e84b10c450df638a837c873723fc10f896f0735132e28484fd0acd0a060b181fb03ed094e6998281099507d612988fe82d705ac0fa81bf0845160e1a685fd071d13be47e84ef093605a427440b78f2219a205ac0b5016e07421c7c71d071d04e609f81390c36222c1e444ef89de108c16e457d91e6013c479816b09420852194c1690bf10c9e19483268633190c18c457b8afa1f242bd457d8f7a23e22bdc8fd056a0eba128c6bf04a2098a2bcc5ab11e115de03f8214816702cc13280af016e07da2bac8f7183e1cbc2de456f91ee307c39787da8ad721044c7883c8abf26943f6452b8ff214aa2aec88b0c350d561478354896b142425a40d581aa009c0c2438f8b3a0aa2021c0430b3d08161028268816702cc05581f6853b23cc0ff829c86fb1cec389411f8822047c31c837c86f301141c7837888d706242d5803b08d515561dd840b07fa04ac1db80df0fa514b647c8c5b07c6171a295c44f0fd90c7e1ff831e8a4f23cc2ed81f687b30e4c1a783d889eb1cfc17e8258858b23d428f82c4880f13e420344ef91fa155c31144e991fa155c21b41f791e607d449281f6829f2104445814f11e1134644583c88997151c2c244c783420e62202c6950ecd0246046809081b71424202878701b51316052826e897f23dc20883410e3d12ee3f9882085032d440bf427f850209fa258c3610aae1fb403d87648117027404541ab91ea14b44a881aa895723fc3f284d2890313f405283050a160464039818888df0b3c30843ef91fa0d7c1f7445b8dc21c742f241f9860a013c0fc4455825e044c0ad871088a71d341cc4451873223fa221c4ef09e9090e27e850c84830904121855688730894168868282430484478401f803e006437f87c10f021aba20ec1870ae21852199c1110665105e108824d15e109a613488f28827044442941b1836223ca187c225061d069e00881a682e705cc47b440591a6)))) (q (q (q (ReplayFast.packedGroup 6 0x23f410d836f0702038420888fd073a10c419d83b506e60dd42898519021e14dc1ea40e181d20cd410b80e106e610cc10640e9882223f41368a6706f60dd408a810f01d210cc10640e9882223f41368a670ba2174c1b985130a321c0c47c83310c0611f444587710f420a4c1c6403191fa125c478826d14ce0e1410d803104da299c219820c806300c428f851301c211c423188f5042e1c7419a820d0472168407986ab09ba12cc25b890907ca0b0a018c26d14ce23f41c285d100621c7447a80c3048a1622018c8fd070a0cc410682390c06068407480eb0062122426a40eb89c623e43e1844f0975038604d826d14ce0e1428f85130a3223d41f3871d0d8a083411c80870d5e12cc355406f91fa01bc47b8411009e0cec24d807986ba0dd2037c8f704da299c47883510e3a0cc447e81950ba2174c1718385041a08e425181a105ba20140ed81d103a603cc17384e311f21f0c2278824805b07943e488ff0f8e23f42a987cb00de1cfc30380790a3e09e411684fd005901be47e855304da299c47a851f00de23c206ac1bf03f101e63de88f90f9223fc38e84e304da299c04688f10e7e1f3417180790f9223fc1368a67084101e613c822d046e133c2188083054623da037c8fd11ea0be4160405b8d1a1ed2016c7bd0f9a23e4271802589a625dc1b34017805a1f0447c802505760e9c33285a90422002c07085b3181610f45a8814d002e23ec01280d500b600b447e82bb05720f2444580eb087a34cc62d88f90cca03846058d09192e15ec63782b505562d745b988f115e2154c07b85150a8e1b5c295806f083601e408f8b17070206fc0bc80210add047e2208273023e2c0a0a6cb5d16e616e208fc62307e203242ab40eb8ff2207c15a812905761c741d581610c6e0e643f5866f0ab2156c2f880c3029903862d482111696154a037cd3318b600b46058d09002e23ec64b845d19ce335c2bd8c6f056a0aec295852d083614c403c84bd167a1b84258801f0f0a15ba016c025057600b401282bb056a13c2016c58511f100a6014802d00dd02ce2ff835880b723cc01282af057623f41f780eb183e0abc15582b5057215ec07088f311fa126c478805b004a0aec311874f02520f0c05983710e4903ae47c87c103e902ce15c88f311fa126c15788f1053a0aac15a857b01c2016c33287a70576009431185850e9e1f0462d83e31816325c1e48d09082e002c2a98b4b0b66005c09483c318de07b41d481bf0e4a0cd41b1818918661afc271825280b70a741a7805b125a02ca070c8fd05760ad40128161002e23ec01280d505760ae426882b5020e05ac01282bb056a005c47d80d505721344083811f0ee6150447982890ff21c74155817d004a0aec15a801711f6035415c84d1020e047c3b988f309360abc07080eb0efe23c41f085db07ba09a20bec147069a16743ea86ed098d05ae47f83930c49058627288bf09a9047e00b88fb004a035415d82b5020e07c438786310732009415d8584820f23e431587710f7e07c410740d7868e12f206ac8ed0185009601288ff11fa10c4219840080f3335c03c40d3850201fa05ac3dd11f101fe27e807e8153027403a828480ff0e4c3c5405f850223ca012c0c30cca16a4108802504262c0c2a98b4b0d1a2d444798af104e601fc53f844d02fe151c02f843d167a12f429886d9001616cc16988fd019603242518d33192e15ec00b88fb1a1211746738cd718de213c605852c80bf15ec052812907861b84258811f0b1e017a03fc8ed004a084c47987cf00fe1b8438e87d1068501fe4768665004a10ac1098b0315e209cc478855311e623f45a8857b05720ad409482bb167a145421e807f0a6212f42208381019603242f784a30a4223e41c8880303420e6433787910c1901fe64b86650b520844005802504262c0c2a98b4b0b661a3415c82bb0fe20b4c60f88fd1a12005c66b857b18de1b642958c2b0d020ec406580c9094634cc290807991f2316c1f1879280bf0abc05280a90801009601280c8809b01344794025804a0cd4125842b002e0ae415a82ab055e0aec02f888b11fa11ec06a8371034201fc03c8433042a00dc0b084e5117e02d202fc025066a092c215801705720ad415582af02fa017c06a8371034201fc03c821511fa10cc233816109ca22fc13186bf02d5017e15c82bb08f623f4012833501a6092c2158017056a0aac15780cb0186100425188ed034201fc3e780d7053e23c402f81290786030c47687f903420ad415786e9074a113c262855b06f21e9202fc567020e017c1cc857f106207c20bec7c111f102d613186bf016905ae01b80b5816a06220b0c8fb056a0e643378559018623b43fc855b01ae159c2bf86fb029a179a08fc7c111f1035e284817c80bf07dc0df825080b70a74293834f015e02ac131402580b6142421584c1053e148447c857b126a04a41e182b505560abc08f8935078601fc138840101aa035c104872507c2017c02280250311047e2f1828f02c201e408f8045069e1bfc1ea41618786100406a8209005e09ba08fc4c10a4223e42bd893502520f0c08f812905720aac1a785af11fa119c01b411f8dfe0f5202fc3c306e9016e2bd82b502fa1a6c03f80d7080100960558263075a099200bc017092623f200bc025002e109c47e40178576009400b8015057213a2013c0170022) (ReplayFast.packedGroup 6 0x17d42f3815307260f8423b845b0316017c2a44477882a23f20a9c8ed11f2168c0a687fe82a3013c208830503da076c2404073830a128c0a9815080bb13f4104804f08220c1407a807300b911b640487ef0fd902fe63780be86c707fc1b141f383e61daa04ec09d00ea185a1b1c3630a19063e1e1814280bb029418284fd0a1612042d581630a9e0174116818f0d5102fe2cb80bf18f50b9663785c50b8231ec1f18c59075902fe05f82e487c302741f086ae88d718640b0437d8dc20df214acb67052a2d92011c02300420f220a0c13f0282123a233c01900360f22224cc0b0fba14e417243fb91f201a422485ab01120fec1db42698fee09a2231c393069e1aba13dc30b1a6a09ea22bc01708d911562f6826907890536411814c834f069c6314387961a0e1a226c23f0af611b206ac16901aa108a220c083054510de37088fe803f23fc37084b1003d10d628c8744885b1dc4248441f87921eb220bc80b05cd0eb660983ac836706cc1e443ad85860eb2138c12d04e109ce47f881f04e5105611583ae826f04dc09e81410315104e5be801716f5101600c847687e71d645348af104d90fc65a8843d0a690b9e33f82e687df10f435e43eb887a1d52038c09900e10dce2a68c6f18ed0cce04685c885730bf414240f7962e2c6410d80f7042d011e47b84930665000e0ff8047000504be47e849b06e5047660982b88223044c08885eb025d01c6038811c82370bfc08d43e7982a14e21cac3950ea50f661b087ec845308a425343d585361e34098826687931cbc47b43bb817e0b721dac26d15e10ec61a0850508221d5a188cb0306210eb617380bf983e309a04fc09f009e0cac05f841e805702940154041836e01021d0c7f90fd907363e081db04ed00ce2d5818900660732136c26d0f66164c38d854487231e342c64205840a23ca1c7c59b042e1e321c6c705087a1d521c3c7b30cfa0752102c3e107ba08121c1c53f0782159a1bdc3050d410de647b8557097d0d9e41f84be86c716ac1f283eb00d10d462278238868f13e41a08794867b23cc33784568593005c1644333868210441994035806a0e2c239432990460ca419e87c3089d0cf6194833c806b00d41c3433d91ee1fcc2af81db0eb50ca640f88ff11f20e4c194433785561a32199c8f70aae13b40c24329903e23f447c81d111fd0c9647a866f0e8d074627d822b03a103be20a80ee84af013c12b431f892a14ba18ccb51087a2d6440d41d583aa1ecc2c9871b0fc50c461288b0d0b262bc43f1405b8b62016a124c29f055616cc346824881a7034c47940db91a6036a173cc430b4d0b96621865085bb310c1d842c78db214aa161c6d918590b0636b852a85731b5c616427596e209d215ac41716910abe20b8b4a8017105c005421184222d22155c21116950a7e108800a82430484188429b824212f2148c121168d09b6136829a851f09b42d441d583aa0a6a140c40511f1087610e88ec848b064423541a982221152058c0b111f904be09784128337091447a415583520552018c7c9006103ce07988fc82ff05fc479406f8f9201ba0bec19b02f905d63188174803f1f2400f4273853e23fa138c38f11d909a646484c284c70b9418f42558f8223fa0b0c16111d9009601288fe844f089c194405b8b66016a124c7b50491016e02d824884a72d4421e85b484a307542d4424b96a210f419b41198996141441a4073813601cc08c42458cda150a11cc7f90abd08de2c188f6844302342718215846a1aaa107c08d0d55002624c8008821f008c0874209809e1ea20fac0a505f21e1419241f18f820e820f7c0c305f21b920aec8f3094205bc0cb8305009e07ba0aac15502ba10cc211418b917e207c1a6818b13361b1a045c29107c2022a0edc6c50dfe23fa0e8c4e3004a003c21284d8834f10d460f854a832f23cc02784a1032d060647d833d06ad05fe02783a882fb10cc38b41798d9a19aa0b5c08d0951058633084b8829b18c42f94125802e09e208fc393063104562958c0b0dad043e00e833507b103de11083e681e7122c42640ef86120022075c127008a048a016c02d15e100e60c285570072069a070c5e308e602de1c18034816b1e4439a402d805a23f2037c74f0f8202d439240318e9e1f041ea83e111f100b60f2802d0aa600c412680eb11fe09b453385d1016e23dc24d88f1032a013c20888ff04da299c2e882e301860bfc07786fd00de0dd41b087c10fa219a43e788f9030e149407040ef91ee10441368a670186013c24d807911e206541c282e30c9e0b1a05bc8f50fa203bc33780b681df23fc3e780e881d72c0c58687b301de2c5c58c83d311e2086c47b88ff04da299c2e887d101d61f3c47f40eb81d603cc19a841104da299c0cf856d044a147428b84f312120f943a7872481e703a433780b681d709b453385cf0ba603ac47840ef84da06ac53340eb8702085c36784730d9202f41f988f90ede146a074c8f5074a2162070c1a10aad01be208804f00de23c41368a67066a16ac052812301de1e74195407991ee0cec03c406f84da299c0924031805a154c12681e500de2c0c58687b311ee23c4018826d14ce23f41c2841116322c5c1e9821b06c20d740708735041a06840f088f909c60eea070c26d14ce23d406182450a3e1622018cb19162e0f4c47880e101ea00c2070c26d14ce)) (q (ReplayFast.packedGroup 6 0x3f663d85c481f716c42da40ef853e16ca076cd330a65039e69985a481ab34d429940cd9a6a169202ac05511e500ce01988f080130c1c00440b7892e10d2059c33311f100d605b8034813b144c04e40ad882a23fa020c35f0081028e28180ee81431a1447e409f846a055204cc0890241025e11a817c811309b41484067812e061202fc41b0b85010e47e804311e2000403387c9075623fc02f8089037623da044c3250d6d019e02188f10002019c3e488ff0f8e1f2c02f87ae80cf23c447b806700021f2447f406791f612540b7819503f207ec182804f070a10941ab816d03020c7c04f85df01320a8c08b80d506da1d2a02fc51f0899010e47e8001014223c40ca830500021f2447f808311ee210c02f838509ee05fc2ab82a309460c74100832703120cac0448043068a146428987bd00ce0bd414b40438472157c24d81950fe61fec02184830a32144c03383fa81431ef447c4067881a0fdc06682368087070c0e080f88073107c631401f91da158c235400191fa000400f84250e8623e402188f100ce03b4213842900f600e447b406780ce23b4478804311fa000400f842511fe1b843e8871d0f9e0d0c215874311f21bfc45f8507084e10a447b81ad05ee05bc0d885270b15019e47e8001003e10a4021842708020bfc033401f8142007c3e088f8803f23dc02188f1002e064c02188fd0166028c00f80a100021b840ed84b105ee23c416a81ad056e11940568245066a0f741e880a48167028c07388ed11f60284000842b0ff217d404780b3117e09cc13485e7110210ec3e887cf03fa058431887e881cf010c47b80170411028e02180a311fa02840078043032623c2051c01711ed028647888ff0086000447e897711ee23fc17b81ad002e11ba02ec88b08fd0006000827d11ed00a63e088f88003017401488f111ee010c47e8001035a028411e823b0aed028602188fd000206b422b84d1011e0d6202ec8ff0002010c10f823f072607c447c402991e200a400088fd068a01740dd88f680bb23b43fc88f7103e22fc00088fd008606b400b84d1023604e40a3805c8053000447e88f1008606b447f821f073a089c1874001800209f447b4001808623f4478851f11fe1bfc13985090e8623e428b851d056206b447b849b014223f4021851f11fe00a40dd87cf0fa21b841a183ab0e2a0004227846c800323f4021851f11fe1b843a188f9005201ec37f827311a2207c13488bf05760e0c22a881103fa1dcc0ad80010bd200e2050c8f7040a060a014c8fd0086147c47f87cf0fa21bfc13985090dc21d0c47c82bb05620ab40d688ed0e3a1fe447888f7093608241f0861d0166023c1a1818b111603f4002802880cf23dc033837880fb1f443e7860680cf028412b402991e206242d580290895010e47b804303b61d6a005c00b04a5010e66b806711f6028c37085dd0f8223e41f18c5b04d2117440f8b7b18162bc4126829f02a60aac2d982d719ce31bc60f8c9701ce23c447b88fd00ce010c3e088f900f9039e699827306960cdc46885cd0f6a16f40bd841b0fc2170463d8389191e1754185848d19e2340468480fe8147010c0dd88f680e7102c095406791fa23fc039806711f20e4c0e8406791fe01cc02188f70ee223f421284f9092a23c40ca834104fa100c194886d0be615ac0ad888b079a189c22c81fb031e1f143b580670aae00ba039c8ff11fa01cc20a88f8813b121c0e4407d89fa0e4c0c180f50bb6126c0ca844102d207e2039c8f700e623ec47e88f1032a126c03e83610f1e1e4418d87c3085901f603988fd09361fcc0a88771119a23ec4788195013a039c478815100e6027447e88ff08661f140c7849b09fa065402182410aae1f0c3df80a30ed6142c1b887af00f9039e215814f0636050c23688210f861efc406842d08aa051439d824e813b23fc3e288fd09fa1334120812e80fb23c422585ab00f901ce47d88fd11e2065447f897711ee126c03983610f1e1e4442e87c3085901ce47e88ff11f6054447b84fd0936144c28c897711e206540c787c50f7e03ec116868b004a02740c6832500e61dc4466888b0de21c3a039c47d01ce0d7403940fb91fe23f40a887f30f7e1f0c0a1880d0f8a11b447b818f11f613f424d82690a2614644bb877111e206542ee8859078a05340f0818d01f6233444588250e1e051437a857281f711f41ae8241004a0274073807382c607cc03940e7908613f424d8195048606241b180fb066a03641f280e701ca1dac40381c502d217840fb415387e607920a8c043037623da004c5030011010e47b88ed008623c40a986e10e3a0f2c17e87fd11fa065447d849502ca1fe42be815082a7010c47f88f711fa23ec212827c82a310440278341092a12fc1bb837907b2028430986ff0d81010e02188f680bb09c40c5404391da05443ac86dd0e3a01740a888ed0eb208b43fe88fd11fe13f436f86c5004a13943fc88f1032a1c741f0815300860e8c05a808f0bea181c2f585e70ed207f42ae86c70dde13ac1ad80050ad20f1a0a9c6df11da0ba410e8161102a07f202ec8f90b461ffa021c05d08220c14052804280ab126c0278411060a07b41d4837b00aa1e2a0a8c8fd093623b438e88f1032a054447f86e107961d0c17e88f9053a017c1a784b10dfe060a0a8c8f111fa065424d88ed0e3a13f44218151011e) (ReplayFast.packedGroup 6 0x325c01088f7117e00a41d888fb0f9e34245a8845d026e339c20880a505f229fc66b8b7d1816299c14787d10f82316c37f80470ab6058409a80db009a14a4578826d01120cdc1248b5909de1ed409e4047876223ec20880a505f223fc45f86e3030e12c41a481a10d36036c19d818480432df460f88ed0ff223fc64b802919ae302c533828f0f82316c01088ff005223dc1d8402191f6339c09b845d008e3424578826d066e09243da82c102f6106c09c87e1186a05043cd8020809b052c1a44047811e22fc476861b008e028c1d0404790122034047813711da1fe445f84ff0c3613ac02387d102c21cb4399855b078a07f402a856a804f007c01387c911fd009e47b801f11fe029c47d813711ea23cc04982f7042601340d78b7d1816299c1478b05029a0aac07782d702ca1ed4160845d19ce00a466b88fd1a12325c05284f7009e104403c802708020b8c1b5402791da307c03c817b080220a432081230272181401387e0814f23d447b88f3032e024e0c888f0808f011c47640558ed218d2023c59d02d9009e3fa8c5a803f007c47b402189d6058200fc047003e0084013809311da015447987bd000101563df82ee808f007c01080270f7a024c47e851f000223cc0e688fb07560782013c8f1003e1f0447a80270a3e23f2013c8f511da007c01088fd033e073447d802711fa10cc2188322804f0e6c2688106803f23f4023800f11da23e401080550ffa23c400f87c9004d028e47687f90fa217f422781610c621e643cb86da804f13f41c9819f05f2060c31486f30196032405b83db07be0b3440c401f91da003c02a87fd11e2067c3fc86e1002e12c43e4839301321d6c20882f90d36029447d86c30caa00ac42880db04e2007c1b8802681331b84476871d0f9e1f441a1405591e6003c47687f900aa23cc3e4800080ab23d434381ad05c61f241c984fd00aa0f84047861d0132062c00285790515026647d816f02f1011e47e80ad11f1009e47d834d0d6a127418d402191ee299c1478b3d0366302c01388fd0a3e2dec16b821104961ed4160800f014e0ebc62c841b087a2d4468488f1183e05ec0238c0b004e23f428f8b7b14ce0a3c59e821104961ed460f817b03660b5c160800f014e0ebc62c841b09fa31bc21e8b51192e25dc68488f1013209f40108af119ce117466b826d168a2d643aa81931826051c6138c630f5a0742023c8f316060ed45a28af116b215143aa81931826309c0c08c6318de325c007804719ae028a053c7bd004e23f400780ad11f1028e47d8ce708ba051a023c0f5068e1c2c023409991fa10bc0eb404987c616fa019c1290ec1009e01988f111fa1094024802704ee0e7c30188f70eea02c2024c8fd084a1f0408f88f88067302c533828f167a06cc10888fd1a1200cc0248b7b05ae10f45a8824b0f6a0b0405180a7015a316420d80990eaa2d645a2826d15e1029e3de80a3806623f41d788f88133335c63788fb08ba339c64b8c0b075a23dc0a28c83190a19643f3853b183e050a024c8fd11e2067c167817311ee005c2b24033809223b40b988f111fa00cc0cf819511e61f240d187cf080e02640cc80b501d101263e088f8806712240b988fd11e21f240e28049006623dc42183050822034a024c8ed11e205cc47e87c9038a1f3c4798099016a1f44074403391da1f3c01980b50fa203a2019c4fd014a0c141428293009209fc202828d03d2079c05188f7060a029427e83930822060c0bb810f07b6127c019409994ce0a3c59e81b318162dec16b8211076a1a343da82c1160623cc5788545168a23dc66b83e318de342447d845d19ce325c4788a7f0132304c16183bb16a204bc3ee8449017e0c2c0a88c7718ca307c05341c5874e10c4219830e82e723c447e82c48043006401085f7128a143a0aac2cb11e904f616083ad02a904c660f8c0b038a304c6138a7f167a299c0b9813d02620a6a09ecb3d14ce09b45a28b59181623dc47681c90f5a0a6c0a0813c83db0b3c0c881d283af0d9c47b41d18a9e0f220e4cc1f04ea19740b941c5967a29fc0e1c1d5168a2d6414a875483830cd403740dd81ba0dda0d9c21101dd06c605a8398825b105c09687e0826b011409a817681af307c61380d6827b04f429d4181967a1f743d680230282060209ec13d0a51029e58180a711e5064e3f082e70046119c1528754830b100401540d7967a299c47687ad02e6050406b8529026206ca0c0c6cf07e105fe34981af0f1105f659e865907da0a541c7412d967a008c2338141054a1b3c1c840a78b22008c23381410d9e0a940538a93152204c4096853a813329fc1c6809915262a44098812d04cd04fe1a988f4825f10f45a88b3d14ce23b41f8859b0c960a6c1ea813f0a5104ae095812e81330fac5788098824304842ec845d19d105b62fe82a882d31f3c47f4165855e1a320aac41b027331bc1f185c10271054e1de832082a3059c68083170b861a4c1c48cdb025633b418a414f91f2075c33983b8829b053413641439016304c1728c2707121eb42ea80bf028504e61c48138825f03b4097414d8cfa137a0a3c0fd18ee0e2407f85d506161de20a2c5c10c760e2413d414381aa0c2c1508633019904e631d81388237336c08d41398baa0c2c0768167025f071c680831701cd04ae18185d6824312342eb411b891a33ca07fcc7d1921))) (q (q (ReplayFast.packedGroup 6 0x23cc47882cf04362c6458b83d304660884271809500da056c0dc83ff07fa23f428f844309a6136405d805900ca06341cc406588620a62031c1db014e000447e806511f6018c47888f900960e041b7834f011a0edc27382170772037c1c0836f069e199c2808073000d018e00088f100f62c5c03181bd0871018e47d88fd11e21c2c47888fb0002029c03288fd11f202341c0836f069e0edc273804b059e2c6458b83d300c6129419f84da80c70e041b7834f0436040c0318581016223da032c8fd11f200041c0836f014e0d3c03d88fb03b6028447c88fb014e23c4000838106de0d3c10d8b19162e0f4c03280c9042d028605088f9011a23c4167821b16322c5c1e9851d0d6219ca050c0a101660d0447b40a191f223c40cf808d059e086c58c8b1707a619cc273808304c2096c11881bf0142155c47b40c9867223e41fe83ff0e4202ce28083d7081e23da032c2a700ca19cc2c0840f11ed029e3e480a711f20e4c47f40a791f623e43e488ff014e147c47e406d91f2138c04680b3076e038c0368216818722d447f40bf8f9223fa05cc20311e102c6204832e80cf12941ca8066815f127c313400d801a005411140ab82a623ea019c2d10066078a054c0b901e20424484409d815e02ac37b404380860002041c07b045e083a033c64f00cd012e28b8262808b302c1d6404380f6010c47a403f91fa01ec47a804311e602a4336866f03c201ec47a803f0dc202b447c403f80f623d402188f3015219b433781e111f200fc27e80a900f623d402188f311e223dc04e83850106128c1c9818307be0f6c338859901ea11040af834f0076012c3ac804505d61a9408580bf0432055c0e940458076011420880a500f623d4329877706120bcc1038219093e1a8a054c07b0096093a01fc0a90f7a23e201bc1670bb200d40e380cd006e00fc67c8cfb0cb6195c22f817e81531f24056404b80f623d402188f305fa1cfc47b80a901ea13f4052841100961ddc2ef804507ea0ae405784fd0572076c05840a981521ef447c40a991ee01ec47a804311e61cfc06180f509fa0294208804b0726177c08780a8804719fc01140c38f9202b205fc519092e1062054c411014a0bf415c83f50eee02a40578286809701ec47a804311e6012c06084f480ab302c02a4081873e020205bc3e501ed02c6285882a812700dc01f845d19d2195a03dc07b11f21f0447e88ff11e2108203dc07b0f9202b447e407b816201ec04988fd016e23fc06186e10962076c47882d5033e02fc47988ff103e0eac1cc866f0f2223c43e8827311a205a413488bf0e7e15c420e846d06fa0cb401e83c1078a15443c181d2817f02fc47b40c391fa06aa05fc0c3082202fc11d81f4817f1a6c19d82a2816f23f44788420816323dc47d83b0814f23fc27182330955028e63783e30cf5026e2df837301fd026604684b509ce053a049c8fd008606aa047c7e1183e05ea044c2cf033e0b241864031813600c203cc167006d01c60b1835504fe08b408c405587ce069a023c31104a20e1a01fcd030ced00de6808676806b342406a402b9a1203b2013c41b01f9008e16e85c0803f07b44784007962e2c6410d8510800300041158006800323b400f800111fe1ff411280068003007c479800111ea0894003402198de0f8c31d4001806e000200fc01f11fe08ac003401f91ee1f0401188fb1a121174673801f11f2316c533828f167a06cc605802116f60b5c108800715e209b434687b50582106c60f817b168a08ac5a88b590326325c66b81388047007c1d888f880430894003401f800e08ac3e488fe800f23f401188ed000e007c47f80350042026401b86e10eb212c447b80a505f2104400b802b004d008600f8021006900de3e488fe806b122447f402191ee302c533828f167a06cc108824b0b722d4464b88f10046007c47f800711da008401a801f0f9223fa01ac3b111f6339c22e82551a12316c60f803f076223ec20887cf033e005c16782f909e6159428e87d10c0e070401a80a50c8e04440d481750d7600dc14680450266127a01ac1b1030e207401a403f96f61ed457882c102f609b420d8b4516b2064c66b8138804323b4003801f11fe10446058a67051e2cf40d98211049616e45a887cf192e008c37486e7074a181c0d887c106a215542c38c1f14fe316c63788fb19ce014422e8d09006a2dec3da8af1058205ec0e181310836304c1728020806b005c1bf4023803e001c011803511f200fc47980010c4223c41018c5b1816299c1478b05029a0aac07781650b722cf45a283190582106c5a88b59087a339c22e8c9715e215143c6858d075a342466b8138807f1f2447f40358f8223fa014c113021a0e62011c8f711f623c40ae4007800e23c2010c0bf0051001e47b801f11fe1f246058021087a2df459e8a67076a2d145a88b590eaa304c14782110d1a1ed41618c9719ae007c47f88fd0aaa339c023845d11ea0b3c0cf86f3027e34240d982d705820eec17283890baa03b40e380e7062e34040b3830b017e0be4279851d0a2e307c06b8c27020a1eb4619802308ce069401a80e1000e1224045803e808f007c47f855511f500a618581df005100be1a0802e80530c4c3d8812a804f10443c280710d4e0f3a010c01f11fe1f2400f88ff0052008440f88fb11ee0ec2010c8ed0ff223d4013801f11fe) (ReplayFast.packedGroup 6 0x1ed460582c105b223c40008c6f11fa335c00288f3007e325c013804f0092088462c804500a90036000800d11fa001447980c505a21d82006c00511e623d4119800111fa147c0d688f70936073c0aa800d057a031c251805d0512003c3b884bb007a01c403f862b09ba138438788f102b6007c02681d903ba025c2ab805106760dd2007c8f511fa147c00288f3000206b40068233039e031c251800f11f101c600288f311f616b40544053967a2d4421e80b2800b23f400287bd013223e2028c8f5033e0afa002c8f1000a23f4162404f885e009a024c8f100020cc41c28027094608d404f85f900ee01e436a402991e216ac029402789360004198804f0822155c151833b06e9001647b800503b623c447e80710866026a002c8fd12ee00fc04c88f909fa08ac00088f70196001447e88f70936012447e847111ee25dc53f88fd0936127404c88f9045623c404d81a10e2e05c419e81e0800b00141b0855708d211d40c781a10f8a0fe40f088f10b420b8438b815702be01d401e803b0d5a14340f580510159001606588fd012623dc5a8803f167a10f407d851f010e08441258b7b0f6a0b4c04c88f9022a009c05c802907f20012013c8fd11ee147c5bd803f167a021c108824b0f6a25dc2898519004e23c202ac77d018100a607a88fd00020b642b0866311e1009e07a80a5007e026462c88f909fa335c0008c6f192e0b8404d860302ae11f46058485075a009c1c48029061618ec1f483010505012658188fd0a3e2dec01f8b3d010e084412587b516a210f407d82d3013223e404980c901720b1c62c8cd718de325c60f8417004e0e24014830b009218ec02a817d0fc62bc2065c0010661032657881d4812723f4478870b11ee026a015c11b0242024c015409b800203d410640498136012447c4087849a2bc203ac2e1010e055c10a8265096601d202fc30b18de1b5431d4027804e1cdc02f40c5802e23da060c3890c760c2c01440bd99ae0c2c159802999ce23ec66b845d005102ee62d88f907c6017a05ccb5107dd02ce0a480b2816f0f0c3f640059606004400284de81671d542c68b7b000a1e32056c0e501b901e617081ff0f6d00d614682f08053175403c802a802713f401488fe801b004c00688f4805702b401a802a80a7014c478406391ea018c47f405991ea016447f40b1807e12c447f400f801e1612056c0ad038d02be4798043167a0ad203dc07b000102b6073800f019902ae3e088fe80af015c47f40a9801e02aa01bc00f006d00c601888fe806b003c01a40a7838223fa050c39911fd026600780ac812b1f2447f409181d223fa046c46111fd02263e888fe810b155447f4083839623fa040c7c911fd01fe00784d480e71f0447f4071801e0efa036c7cf11fd01ae3e788fe80d31f0447f4067903e23fa030c8b911fd010637388fe805b0a3c19b83b4802323cc1da831114d229fc01683a2801f23f447b800111e200fc3e088f9011a138c008822b05c2210c11084af00c2003c1b0835f063a0ecc1ec855f0081003e01f822b0f8223e404684e304be0a341708011108605ac257800f04c623cc0ca87c900fe03cc0584041878601fa008c041002223d4337866d073101063e4803f001e010403387c111f1019e2088331014a13f411584e30726043c203878701820b7c0354041802222c42a140118022000200ac01711ed0046008800f074e1f0447c4011802206d40db84310f82132425184a511f20214114401185a200fc119800f0f9213f4008801500ce10cc3e084a3094a23e447b8691008202443ef826b08c5019e00783a70f8223e200ac0c50101004600780150022101c3e088f8807f00fc0004065874a23fa031c6e7033500be47b8493005d016639f859508a5015e052830500860b840468473017a06240ac807109ca096a029c2e1032a12b431e4033844a147400483c3006501364788409081e01a4057404b80a6015c0814025844a09ba002c8fd11ee089400288270f821ef40ed88ff09fa23fc31788f1011200942708b19162e0f4c478821b01620dbc1c082fb0a1a02dc176400782d619ca002c001044a019400287c911fd001647e88f111f2086c58c8b1707a60164273806d000a140c339400580da142402c84e5017223cc478819f070223e41b7834f00ca23fc031881f03b6023416783b90ee6001c0028869009a1d8c10b883b088e10fc222888b02b6108c0ce8067019e1a3a003c1db11f202341c0836f069e01b402c84e7017223cc478804b0d9e1acc28187250816001a036c8f900b2139c27280b911e623c4025838106de0d3c03288ff00c601ec40f81db011a0b3c10d8b19162e0f4c03988f111f2012c0ed821b16322c5c1e9808311e2016447c84e70096076c10d8b19162e0f4c03680b111ed020e04c851d11e2067c2b640738dee056c03984e711e2012c10d8b19162e0f4c1fe86730a3a0bb404488f680e70ee43b9883b10d21b3c06c80b111ed016647888f900960e041b7834f00ca076c046807b00c60b3c58c8b1707a6020c13083b704ba0a041fe87fb02b606fc02c851d0e41016605c88f311e2067c039819f11fe0634008824700b20e62039c073017223cc478804b11fe2c6458b83d300b21f4422787ed078601b4054808911ed01ce11180cf01a211e2036c0d900ea085a032c1db11f2023403d80630172)) (q (ReplayFast.packedGroup 5 0x31bc6058c1f002e104c3ec85230022325c16b8117055e1a341b487b5186604540bd877d0fc201b2007c00311e619b43378044801b000400280a5000e23dc20880710656022c0c487d901d5002602d88f6800f00dc47c400591e2001c0078003160623cc0378a69000a151457840058002335c64b800700ce31bc0248c5b11f20f8c001800b001a2cf415a824b11ee302c2dc843d16a223cc007806f14d20ed40a4881b05821df41c48c1f02f608b417084af00a604b432e8021061602f401580050072028a003c0490002000c581800b001a2cf415a824b087a2d4453f80470292206c1698c0b05820b8402f804f18b623dc60f817b000e02ec64b80090002003459e8b5100062c0c53f804702920b8402f804f18b623dc60f8c0b087a0ad4125881b02f6001c47c803d0041002602d80bc800f00043f08193079207bc5bd4003800600dc47c4003800e000400188f100ad001e47b833500c223dc20840058a0a0e5c1f04003800223dc0dd88f1000201346378043192e01d447b805f08ce006c00c8b51167a10f407d8c0b11fa0b8401d8009000629a408080f9005a104c3fd85b90f6a15d40028791009202dc47c8c5b005e0f8c3be808f00d90016000800311ee0b8401d807500be040447e8843002a018c034400391ee23f442180b5000a010402c800111ee01d401d8003071623f402182e100be00d400a82250066012c003805111f1002600088f711fa210c39f819505c2007400c800900d602d402e8005008200a4032812508d21802004c00100860b8447e807311f223dc1af835d09ae05ac03a803b00060d941c5805f006a007400c80f90ce60024234802880eb0004093403580020b6c105813b006901b601080bc800b00140364073800a02aa038c005014d015e002805680c700140314059800a0162018c005006101be00281b111fd01ae002807d11fd01a600280a080cf001404a4065800a0242030c00500de23fa02fc00501190176002808880b700140424055800a1cf2028c00504a9013e0028082809b00140404049800a01ca022c00508a101060028064807f0014035403d800a02fa01bc00500d1009e00280c280470014033401f800a0182007c0050081003621b8005800a23e404c88fc800b1ef4007803f167a001405788fd001a147c5bd805b0d1a1ed416388f311e206540008c6f19ae325c605811d11ee307c32e801f11e223f400288f311ee013a00fcce7004e012404f822102ae008c62c807907120eb402f8036801f001447e800d0a3e2dec01f8b3d03ca02e2006c005007e2cf40068b7b03ca02e401f8b3d000a02bc0068b7b11e623f447b805b0d1a) (q (ReplayFast.packedGroup 3 0xc47e81aa8007001c47b8005000623cc02a8411014a003c1e780b100262cf401f80310c0e0ad4125800d000a23dc00488fb00aa104400188f3014a001c00783cf01622cf415a824b004601c401f80130c0e132c00f80270fb2006413c800b0e721d042e6400d801a0f2400b800a801f001400787d911ee00140078015001a000c47980a5000e104403880190a46004412c82af0d1a0da4619800a8033000400d807b05a2089404e8024801700240288c5b000e01541f18c6f183e002c60585b90b7a1df45bd87b502f61f840108c970179005600088f70012001402a800f0006002c47980a5000e0f8c208805118b6) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000420080860000040100004000000000000100480100000a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000420080860000040100004000000000000100480100000a0000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000420080860000040100004000000000000100480100000a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 76, 87, 90, 100, 154, 172, 182, 205, 206, 211, 219, 229, 234, 250] 0x4000420080860000040100004000000000000100480100000a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
