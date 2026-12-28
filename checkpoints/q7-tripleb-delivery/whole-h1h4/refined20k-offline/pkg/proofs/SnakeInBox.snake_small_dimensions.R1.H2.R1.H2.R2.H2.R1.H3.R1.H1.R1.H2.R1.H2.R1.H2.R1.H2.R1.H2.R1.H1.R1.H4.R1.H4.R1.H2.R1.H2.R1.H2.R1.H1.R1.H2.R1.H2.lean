import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0xd619431843) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1cc32835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xced96242)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1a433847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5b036)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbfd782ee)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be36c6985b)) (.fork (leaf 0xde1ac3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12689c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a23344684d)) (.fork (leaf 0xd219422825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x125643274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x20230440841)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x124818)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x11e23445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc758723e)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1141dd)) (.fork (leaf 0x1e61dc39833) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe45c124e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1121cb)) (.fork (leaf 0xe61ac31843) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844f899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb2d5e2ba)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae34c63897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x12223c46889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c63867)) (.fork (leaf 0x18624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x108a0f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee35c5b897)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12781e)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021e434859) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbbd702de)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023c4778d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233464851)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba15429845) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe6dc638a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x112a23)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d432835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb0d5a2b2)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2582b) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd0d9a244)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1bc33847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x72064)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f636c6985b)) (.fork (leaf 0xde1ac2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdfdb824c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xda19422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646b859)) (.fork (leaf 0xda1ac3282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16625c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1722dc5a8b3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe5dc4250)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a23346288d)) (.fork (leaf 0xea1b434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639471863)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2c45782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce38c63867)) (.fork (leaf 0x19224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f80e)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da394568a5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe2dbe37a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de344678c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea394628a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbdd742e6)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21bc35867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda1ac32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b1360)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b45282d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121892)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x129822)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e3346584b)) (.fork (leaf 0x1c61ac32863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ea1d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728e3)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c69853)) (.fork (leaf 0xde1b43582b) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1941a825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x122814)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ce1a433827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x20220438861) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683504))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1a432825) (leaf 0x12c828))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239471865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda19426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de39c678af)) (.fork (leaf 0x13625449883) (leaf 0x142854))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd7da8248)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc7d8830e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec568ab)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x128820)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822844f891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11a804)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee35c63897)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3946686d)) (.fork (leaf 0x16224447889) (leaf 0x141852))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x13224444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc4581300)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11462126a))) (.fork (.fork (leaf 0x107147) (leaf 0x1f636c5d89b)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x148689510))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe25bd24e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1b43282d) (leaf 0x134838))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a25449815) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d439855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be35c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c738c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c63897)) (.fork (leaf 0xde1ac2582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c244)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce1bc33827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x79072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc2d7e23c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de33c5788f)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f63cc71873)) (.fork (leaf 0x110197) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe05b9370)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b432825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e43a869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb9d6c236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x114a27)) (.fork (leaf 0x16626c49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd9dac248)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe65c5388)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1a432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c66851)) (.fork (leaf 0xe21a433865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c63867)) (.fork (leaf 0x19226444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc658523e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10f1dd)) (.fork (leaf 0x1e61dc39863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2dc578a7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf37c)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3446788f)) (.fork (leaf 0xd219c31847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea39452865)) (.fork (leaf 0x1021fc3785f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d88a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63746d85b)) (.fork (leaf 0xe21bc3582f) (leaf 0x110619430))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45288d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ba36c668cb)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe95cb252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e3346588b)) (.fork (leaf 0xd619431823) (leaf 0xeadce252))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcf597242)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c658c7)) (.fork (leaf 0xde1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc05792f0)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdedb624c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x110a1f)) (.fork (leaf 0x16629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d2394718a5)) (.fork (leaf 0xee1cc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11b806)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xba15426845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x124898)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce31c53867)) (.fork (leaf 0x13623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc758730c)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1622bc568ab)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4d893) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe45c1380)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19a32c6288d)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4c821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1942a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb355f2bc)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x14224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123816)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a453889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c718a7)) (.fork (leaf 0x18628c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc3d802fe)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436869) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x17e2ec4f89b)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12789e)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x20238460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbc5712e0)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba16c2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcb58f240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21d439865) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da394668c5)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f89b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe75c7250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb155b2b4)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd159b244)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e88c)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13583a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63cc718d3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe05b924c)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ca1b432845) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43b859) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb956b236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1da1b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a625c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd95ab248)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c728c9)) (.fork (leaf 0x15626c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x120890)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10815f) (leaf 0xe65c5250)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3345686d)) (.fork (leaf 0x16224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd55a3246)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c53867)) (.fork (leaf 0x15226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11f88e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc29833) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3945a8a5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe35bf24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11d80a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63746d89b)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x143856))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdcdb224a)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2c45682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcd593242)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1a233c668cb)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1298a2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d432855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc738e3)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x122894)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x20220430841) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc157b2f4)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x107145) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a3144684d)) (.fork (leaf 0x1ca1d436865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023f46e8bd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da39471865)) (.fork (leaf 0xfe1dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb8569236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646b899)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c6786f)) (.fork (leaf 0x13625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd85a9248)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0xe21a433849) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec578ab)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19431845) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1de2fc588af) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224447889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x104159) (leaf 0xd45a1246)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c71867)) (.fork (leaf 0x15224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc4d82302)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d4568a5)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbd5732e4)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6985b)) (.fork (leaf 0xda1942682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0xe21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1541a815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121812)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de39c678c7)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc838e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xe619c31823) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb255d2b8)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c69897)) (.fork (leaf 0xd618c2582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc5388f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd259d338)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1dc33847) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc53827) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0x14624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc357f23c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be35c4f897)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe0dba24c)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca19422825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xba56d236)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12581a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45588b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c72869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4d897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe6dc6250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc39867) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b435865) (leaf 0x133836))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2bc558a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c53867)) (.fork (leaf 0x1922a444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc6d8623e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1121dd)) (.fork (leaf 0x1e61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c578a7)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de3446784f)) (.fork (leaf 0xd219c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x4f01e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbf57723a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdd5b324a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21e434865) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xce595242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x138840))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be36c678cb)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe9dcc252)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba2121ca4304862a5c11f42c185821f2452441218d0604843404347864a225a1a1c50309d50cbe502832e86830dfc5538380867f199c3c486bf0d6d0cee0f5833a867b390c2328e448677127c22e84b909a90ce674485151d150cde4288acd109d0cd6522882f15f620b20f7ce9903de3a6a199c2d913ad0cc64fe832f8c9a1c52192c88306490cb607881c686571be437a81a8865303440d44327948606ec11f4325910206a2191c6af15c61ac2190c85710b2296218fc0ef038d0c763408ae30cfd0c6e21a8aa7086d0c6644f8b011131060e0c181c6862f212457d8846862b090c52143138f8620ba11fc23f14850c463cb876c860f1bc44fe87148603221c0d442fb8de2293208ec11d0c762922179c1c705ae1f6c42742f1949210c421c804908c20712165c2ff05950bbe2bb86c10d110bb644b814b11390bae4ff871485d3073c374862d0c4d0b9e51e825500da02c2172c6490d5d0b8e33282c885c328544f5899914510b7e3c1878514b10b764258af7109d0b6e51e807904aa02c216cc91b123a06a216bc85b10aa071a169c36106ba225c168c9fb149904fe09f81a9123e24744898a4d149213fc27442cf948a15dc42d8832859b0d9c1b481988567291415982cb85ee0662164c649123a189a161c0e301ca071215bc35f06b60662159ca3d079a0ac603780ac855f0d941b18198855b3aec7654215842a3462155c2151a2d0aa610a8d14854f085468942a5842a34420fac1f518610a8e0fa8c2e854307d4616429f83ea30aa14ec1f5185107fe0ff8c22853707fc610429983fe307a14bc1ff18390a560ff8c1a841b08346024293841a300a148c20d18010a261068bfe84fb08345fe422384462eaa13ac223175109ce1118ba684cb088c5d2420b84162e32108c21116f9095e1088b7a8427084c5b741fd84262db20fccb5f03f207f45a8424f83f22d32126ca3905a5092651a82c284771ae456686b68467190c35b422f8d7a18cc343422b8c2a185c52c422581b628fa10acd0d0002343a107c06f00c908365fc81cf17f507fe60b8c190c9d07ee6038a83181107de619866b186907d661281e5184d002e5d7800b042e088c5f081f5173a2eac5dd800b17c62f045e541f597a62f445c98a7b1729002e112822b04462eb410b8b9f042a2e441088b83041e07dc0fd81ff041a07d40058ec91d8e2c4a005c00b164107d60fa8b2e841b083459c41ff83fe2d1a0fdc1fb16ad07de0fb8b66841f083c5ba422b975e2efa112cbc1179d07e60fc8b3b03922cf20fcc1f9167d088e5d081d11745085e1058215171d082e10b8223041607f40fc8b6116c62d6c5a78b5116962cfc04d8b3c8447084c5b8421784222dfa10ac2150426083c5b9421584222e02109cb6900062daa108cb77039a2de2107c1f704162d920fbc1fb03ee2d520fdc1ff03f62d120ffc20d03fe2cda106c20d041e3b1c7628b10841f002c58f420d83ea2cb2105c1f703fa2d4a0fbc1fb03ee2d0a0fdc1ff03f62cd20ffc1ff04163b147618b0e8417002c58e41ff83ea2caa0fec1f703f22d020fbc1fb03ee2cca0fdc1fb03fa3b0c7608b0c83fb002c58d41fb83ea2ca20fcc1f7166207e40fd8ebf1d7a2c220fdc00b162d07e60fa8b2483ef07dc0fc8ec11d7e2c2a0fcc00b163107de59381f594722c8a005ca35162900260048ac5001507c60048ac3001507be0048ac1001507ae0048abf0015079e0048ab70015001e0048aa1001500160028a69000d07960028a67000d07460028a65000d000e0028a63000d00060008a610005073e0008a5f000507360008a5d000507260008a5b0005071e51d8a3714a9071651c8a3514a506a651b8a3b14a1066651a8a39149d06560058a2d00110626509800a830f26c40054185935e002a0c1c7fd000d05be3fc800682db1fdc00341678fea001a0a5c7ef000d050e3f6800682831fac003413f8f76000a09ec7b9000504ee3db800282731ecc00141378f52002a09ac661000d04ce32f8006824b197400341218cb2001a083c657000d041632a80068207194c00341018c4a000a07fc621000503de30f800281e3177400340ef8bb6001a076c5d9000d03762eb800681af175400340d58ba6001a069c5cf000d03462d78002819f169c00140cb8b4a000a064c5a1000d03162ce80068183166c00340bf8b32001a05cc597000d02a62ca8006814f164c00340a58b22001a051c56d000502862b38002813b158c001409b8ac2000a04cc0070abe001204bc0070aba001204ac0070ab60012049c0070ab20012048c0070aae0012047c0070aaa0012046c0030aa60002045c0030aa20002042c0030a9e0002035c0030a9a0002031c0030a960002030c0030a92000202fc53f00110176295800880b70fcc004405987e2002202bc2e900090156171800480a70b84002405185ba0012027c2db0009013616b80048097050c0024049827e0012023c13d0009011609a80048087027400240418136001201dc099000900d604b8004805f024c002402d81220012015c08d000900a60458004804f0174002402580b20012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x381a155c1e71c250aa615483e51c050aa60f38e0e854f0a9c154843b1a6d0aa62238d44854f11046a942a185420a9c21d8d34854f111c6a142a18882354214fc29f054210ec69942a1888e350214fc4411a9d0a6614c829f087634c214fc4471a7d0a662208d4c842b085414c848319f90a662248d0a852f0aac14b848319f50a5e2248d0885130aa4144848319f10a262248d0684cb0a9c132848319ed09962248d0484af095c1508213181e0a6212bc1f71875093e127829f052e0a24606424f83ee30e20fec265084210f412b81fd049e112a2a9c03f1479154673484c51cd5153e48b86310dd214a21eec513148d04ae0e6808307b904260e7815b025604222a6c00110161f8c3de454b948605542274549839a01b40324547839a020c0324545836e09e40b1824a88d707341ee41179492118c08b4159839e056409681088593073c16442e3839e0b8a122c46b1495037e5218241151a091206dc0db01bd0c6e18d8a48869324741a4409f83a2027a276c4ed1499139e2738a4c89df13bc5264007800e1eaa1bdc37b148d150e00087bc8a83250c524453983e214e2058c0b1147914fe3b78a428a7b1dac521453b83a2177a043c5c91472021a29ac0030b4514ce41b8a448a6320d4522443188622922297c1cf02110de61bc8a4686ff0dfc52343838706291a1c0c381148d14b60f286628a57073403240ab815628f205ac0b5147902b60568a3c815f02bc51e40b3816628f221cc439149110d621a8a48886710cc5244437886e29220a2c1e50289126624c8a4a8a53073c3134525928a2922290c9471491146e4a48a488a2b20bc522450990662912282c9db149913f64ef8a4c8013002451544f993ae2932279c771148513ae4f08a4c89d3277452644e393b2293206cc0d9147d137e2748a4c89bb09145214247848e290a26dc607147d13660e685b089af180451f44d58c1228fa269c603147d133e3b98a42899b1db452144cb8ed2290a148c0090a8109ce524899307e60f1a01fc03f0af22912109c29104e62fbc5f88be717ca2f0451e80eb17a22f5c5e28baf042509ce1398bc1178a2ebc10944c98342131e13c824a8977373c1d48dd0896f0c0c1848198895b31943628c668957100c0cc44a18392200c2c5856e893b28f407480ae84671af4119449b8932292a225c44b16b90ce619c8e8e892f0ce4746427384e62f7221ec43d171110862108b96892b0be4525449390622912248c1ad083d078e0ef8a8503c50d166bf83451b01107e0e6835f083d122e65a872b196d121e52584a9098a0fdc24c44858f2e160435c419f8d96067c0e380050389120e679828519e112066618cb5196e2a7a23fcd7f10ba360223ec0ad147911ee3cb876888f3292c20584c308d511de42782dd0fd2115a237c9eb13ce2962236c5b5148e28f41df80ac88d712645554469947a02d453680b088cf171417542858f36290c14287a3147d113e5218259048111360e181c10331085e2e28600841b1934357420b823a07820ffc38d148d07ee52483ff094e10c20fac1c90add002e0fd844d03ea07fc1088c15041a002c5d7820b176e2f045e4400b9782085c5e58bdf00162fda226c1f7187d07ee6288c4f089a07ec620444d8422304414d82a3052707dc61e4211852611341398bdf0422085c5e6444d97ea09cc5ed8bd117a62fcc5f38a7d17c909ce1088bc11791084e0fc8bb2842307e41058bb883f309cc226844f0422084c22581f8889f10f45c5444d88422e62225cb590b1e2d6a224ccff000e3402223cd39000a34ea220c44105fa3522220ca45100a35221f2c441147e37fc1f28e00888337fc47e8e00887f10fc5248e5f132e398221fce5f076e398219cc3391d160fcc74443398672292213aceab03e23ab2111ceb300123ad210bc20b177a088c21082171739082e13a843f087a082a21fc421173510f65c28a3d00f62e1a21dcd2b0fd234b2216ca4907ee0bc2212c64d0f221c72210cb930b922e52183c64d0f220c1a20fc07100c910765228831106e15dc0a081c688371c9c39282d686af0d5c42e8a44883328fc2dc860301da1c6a20bce4308d63912064c6b306b203240e34415947e035c077860286b31abc08186b2869f0d641a781c488231e7c32386ae83bb010c01a81dc880b0fcc52443f589d629321f9c9ef0a0a29321f8c1a3034a06621f7c2c3007202ba1f3c7e711410f86285821f03bd0f760d2806487b7086c0d1810d03c50f5e230846303890f5625184af14ad0f2e27f83ff09e10f1e4a08a48830722840c18896843b08740e243c180f202b21ddce4312de39120f0c1dd14e607821dbc4ab1495045e08b831a8767292c24c8aae876329242318117086d0ebe36b86d314b10c06444830086730ce452343ab94861e4c378876e875322cc45681c6874f144c1bd43a38e6a29621d0c97112ee29621cec32513ad0e6e6358c80872332d41108cb6871f16e438d40df81be28fa1c4ca430cce1dca1c3c7e7134a0c5a1bec8a115a2227a120c24114850dde336862f0c4d07ae73981eb1ce90d9e54d82408307035c0c143478fce27ec1a340e181c228fa06dca3f14f2036a1b1c9db15e227821aacda31b6d079e70581e71c190d2e74a834a86a32ad4276434d87fe13a216ac4d105a907be0f78e9e869707bc74e43418682291a1a4c6650c92)) (q (ReplayFast.packedGroup 6 0x14e21c7c2d708360e3a0fccbc103f11d7e1ac858d147e09e44ff873e8ea700fc05647519abe35ca3a7ce43130e3912012c0b1004a02b20c9cc650326319a3a5c0c90cf616140e347459c5238e23a1c07307ad089e039822703c51b2e106864d0d951ade6458c92824b190435b81250e3d1cfe320871d024a1ada39ec11b03b51cee0728a3e8e7332d439b8cb68e6b046c21b47318e36041438a472b84e20a0c22f41b7836e06e40cc4713835606b40cc409f8102027a384c84b15ea2132383c58310951c165258a43035606b42d847019c6a0cf42ce8e3b1c96197237fcd1b05823472373cdf307a637d232dc5bd113a03c438d445f88be196a36bc8a101ae225a36ac25d04a2295a369c6290a511b364ff85c508ce041438d46cb81521ada355c7230d551b2656385308d8f163451f46078e4a181a358cbe717ca03ce07980f903891abe29481a88d5b28fc13f80d88d571ca452c46a19b661a4e6e38dda8d1f019c295468d9bb637aa33ecd1b057e347205fc15d047d029605f80a509a519ee3ed88a102de2142193c279064d19de16b81c70fb6214233ac7c70a1119ce521861f148d030634080c10d0d198e4c982ce8cc32b5c341465f83fe071232ec5a5087a07bc2b082930696088a32dc45d14ad19663ed83368caf1c9c0e346558502295a329c3ad155919463328669035119266498ca88c7f16341c3431f947e171444e82ed063e136a31dc7270e35189e39385bd0e35189651f88f7147e17142c684d68c470efc1d645738ae607d2310c6410e4a1c7209ac135020e1c721d9ca4b02aa292c25483b28c3f29340d7861d8a06137a28bca4304a209b426e44058a2e10122ebca490b6e175a30bc77b07110afe15f8a468c2b1f142a6460b818a19fa304c1a90bfa07d20dec1bf037a16c2303c6450e3918163bd86038cce1dd2260c4c50982211a2d6c2d70e6216b2300c4cb15ca14fa2ffc1b5036616c22fec6730ce206a22fdc151033117e63e087d50a8517de4cf86c30d6517d613b824a8193211c4258143019117ce337866d035117c62ba81f487f70ff41fd81988bdf00c40c745db83320fc42ed45df821e1776096852e8bb7043c0a3852e8bb3071c16b87dd10a1175e524851b0a421f1c31b81c68bab14840b683c68ba7244448981a88ba31f0c2a145cf82ba1dec33584ce8b9b16e4393871f15c21c6a2e5c2550342092a2e3c19907e204222dbc96b12da071a255c40d07ee101c52489ed09c510060d681ab0b610f0620084aa831f28f413183c0831b06340c781c48b6b01e41bd43d387a6291a2d8c30b061a06621e7ca3d007e0f3c0568079148d16be48a8917035116b6190872d05ad16ae48a87e10a850f3e2d583cf148d16ae46c8a448b53290c333877b09e50b8652186730bda132a0f8c8d703e21e1417040b5947a02d453a80ae8b4f28f4079855f80ea02c22aece271c6d0aa670d8df70551156e6e98de48ab336ac6e245579b5636fa2aacd851b3514de6ad8d6e8893356c6ba444188921102268ccbb19a1120e65d8cd6888f0ce4652443f991e329221dcc8f19550a7614e8c8083ef07dc62e43ef988a31721f4c1f718ad0a966228c56853309942418d8684cb09942238d7084cb0fa41328299054a348a1f4c43b1ab909961f482650abe33a21f4c3970aba334a1cbc3770ab632f21bbc3390ab2329a19cc3390aae324219cc29d0aaa320a14ec295053a31b214ac1f7052a3162107c1cd00220abc10741f784fa07dc62342c7803600641f78a3c833f23e41f44065839a01bc0dc8064833b1b1c0ce819e851f073c48b86fb06ed02261478088855b1344163424f8a6e0e5a0fcc1f917ae093c21f8bec84fb07e413e82ad17b107ae0f583388897112c19c456383d6158a2d2c44b0ac5168e7208e508b4338fc728459f9c82393a2cece3f1c9d166e7108e328b33388471845979bde0f922cacdcd1bc1164e6e58de08b2337346ef45819b96377a2bfcda31b7115ee6bd8d908af335f46c845719afa364a2b7c2a71acd085666e82148adb337c10a456b9966331a2b4ccb1198d159e6598cc88547322464d400b801631e214dc00b18ed07e614d81f917690a6e5d88bc684473a8411142939d423a9a108c21118c1095e1088c5e801708440058c628427095c62442118ace0a4c151829b04260844609456784ae31322b2c2571895088e752822283df3a5c0f743399d0e0ce22b1ce850671125e74184968ac33a0424b41eb9cba07aa225ce5b03d510f672b844a8843395421e43e59bfa1082155cdfb0555079e6fc81e707ca38120f3c1e71c21120e6b6844788763562153cd29054d0a8669382a0853f349414f44419a420a6221dc2a50882111c68f843b1a5d111e2238d3c888311046a5421599de085214bcced052d0a2667582888893339c13242a58abe0a942248ce5090633d2224c4491a05157e667855d9972156e6518559991a155e63f855598d20a7662a829583ee310a13ecbeb049d07de21f81f7053a0a546058be904f907de0fb8c36887f2f54156cbb1178507f65a581fc84eb2d240fe4223855a088c13a8eb08447088c75c42ad855a10fc13a8eae887f088c75b41eb83d639c421f8e6683d707ac73d444b889639bc21f8e64889707ac73c443d887a39b421f8e62887b07ac73b442188420f94704442183ce3852155c2ab07ca) (q (ReplayFast.packedGroup 6 0x208e52186670f2213ca410c58d1095201651f88f109ad1cde2de873702a71c6c56e8718829f053c0a981988f971f2c51e42fd85fa2014522427d993e122c6548cbe843b28f45e0827c813f0b0c04f421b84360872228c35d0a0613c2028c45100a211622f7ca3d077e17bc51e481f89b61cc418f46f98b861be4175481d90f221f40d4481b90fa170c26c442d9492144c15d842c890333142408c9f19511db63b68739038d11c62388a568cd319a4250431184d209541888a42865b1cc438d832d1135205e3e98e2c902b130c228481389861162408c5ed0bd606a20a1c143066d203e2e488968bbb056c2ee47fd948617b43fe42c193fe278a15fc2bf058229123fec06b00c21ff452148098f261c5228dc51b149101ee03d8a3c900f1e8c00181c485c30b8452147fd8ef617cc29e451b8a822b6428d47fb8de227f44f147f980721eaa3f2c7e50a851fde4f689e28fdf0ca43f747f5821e1fce13181da8fe30afc1bd45d1900e17423f7ca3d00720f3405947ed84d2076a3f5c3cd06f51f8e52182850de218021f3c8eb07cd1ed601c81c48f1f06a416c87e5100e150a09ec13d14851d7e142871c8e77199c34342e18f220b82380c90f13f6278a194c5e90e7628f209ec7910b51048e09181510a5d028e051813d06511afe6b58d891b1611fc6ab85368cdf0efc1b086528cbb1e3c35f404783b6011c0ef40e781ce03a452b4611821a048c29745f18f2e18121a6ca4d09fe0d32199ca4d13fa0cca13ec1f904fa178c5e845a38a021e2a2cbc5e50cde16242f842e5934a0b94308831684e729243e182728acb140c1bd43118bd20c4213ac56504ea1d7a2b2ca4904ea38f42d187b50cb9154e13a87008aa309d432e444b84ea112a22ac4550b2d0aa62a984550551108613a842083cf11540f344418aa215921cbc67d08810a7e33e829e83fb15440fe839719ad0a8633e82a08adf19f42b742578aa2095a109c551042507de0fe855103ed08462a8821084cb154433e81fd04c9111e2a881fd088d0dde2a881fd06ed0a660fe85510cfa0a646cd43e983fa15441f447d983fa15441cb8cd0853b15440fe829c852b15440fe829484fb15440fe827c83f315440fe81f8867315440fe833919550a8e00582a28b4b09d42d241eb84ea07aa2b1c2750ac510f613a843c8b37154c2cd45998aa61662155c45505550f9622a8df107c91f562a98e1c8fa7154c70f47d1947a0ee405842c18582291a145c527097e0f8c1458290825f04bc29747cf949207141eb82bb086511ee23d8a428f9b058c0b281988f9702cc53580b08f93014c0e247c78d122b643414033947a0f0c01980ac8f8b16344d288468f7f32d41188cb68f7b291c03c851306f11eee52686f113fe13e23dcca4304aa037a3dbc9fd0c9a1c723b4ca47077e0d021d5ca430de2290c1d5879315ca1da20c1c1c70fae060a123ca4302ba09dc12347b59c9639341dd8e351c711ece72187a31c891ec6521827909b91ebe0fe8551052a12b41cd47ad91d6234a3d5ca3d015e29cc05947a9947a00f41e6818e8e7b144c39e47a7868a35cc6aa8d5e8f4b1c5c57487148dff1ffc40181a88def1bb437b8a430537095406f402b80f228f2005c55105361bfc62986e70056002a37fc25700151b9e0c98c408aa7292c70b840d1c311546603811d181109d62a88a4a83fb07f42a982748cfb291c33e86ff148911563738a3c8057084c1084029805600a4058405f88a2115402f845e806328f412c803101591e8e4c38985038d1e7651e85ef0e25179e3ec85428bc72f9c0758be48197032c04e81a882cf178c2f381a88283059c0a088a08f3727fc50384ee828705bc0a188a0815302a406284d28f1b28f41e480fd0161026e04e809b09ad136e26d80a709ad18ee2dc863a8f0b1f9c4b2474b94860574121c27f04851c164ca86c8863b264c31c831c8d930edc52446118fc606a2307c6110c1e296233ac27f147d19ce52282d70cea071a299c6bd0c8208ea20ac9fd0c0d019e0338623148d0fce364853280cf019c32983bf148d0e662e2872080ff147452b40679486292c382874b0ce609541f982f9148a0e6452180bf048213740b1866b091a16c447c8279147e16341c3841500ce09e451f858d11f21af411d864f0a921724101807f09a611643c282e680cf0bcc16b80030d8215dc19b853504761fa430c864f08ae02c403383d68f17148c278408381060192117c6bd0c6608bc56386888a77101429d478581f20f5a1f9ca4304aa292417c8a450732290c05f854b048213740b1866b04f216c43c289ed07e614ea3c2ca3f0b1a073447c8a430f0a29244c986bd0c6a08ec34281070aea16bc2904785882a0bcc16b86c10aee14d430c82e68a77152403681e903bd105651f858d11f2034c20a87810b7614ec30982e6817f290c13b80be8e971d2c32983bf148d1d2e33987050f0a292c521825505f229143c688f913fe196c521824109ba058c33585b10e962b343c5478d877e291a3c5c8f90a9201b42e480cd0e62134c51f82f30c3202c23c2ca4304aa037a3c1c2f914891e0606a80ed09a51df635e81c68cf7225c33d88a101ae071a35fc6bf0d651dce4ff87718b8a225a3afce3d0b46197419e8e4a8e7b01e439e40d381ba034c269474b8ebe27fc32d874a8edf38e4723476d996a1ccc65b476b8a1a) (ReplayFast.packedGroup 6 0x370c3ea493399aa0a22498c39b192a32a2034c0690a55090e1218a42925f1e4429947438f5628f401b87430f951e8e72187a31c891af635e86350d0907d643981a90b1207d2264c25509910d161a28d5485330a6452443c5878a14e2276c4f709d91b7636585b68aab14dc2aa46db8db61b740d444ef949a0d74277492d836208fa480ca430de2208a47fc1130a5d14a63238528886b10d4524486198a60fa4430488980820712430c4ad0735201e0878888845b32d41168cb6818b029c06286b28c3b29341ae861c828b07440e34129825205122b0c861038d154e2b0834a890306a43f0833684eb240415382750aa6201a10ac481120208523d7c8ff175e1eba495c9010aa5154648085508aab12042aa41fd975e23fc0fe457f890215fa1aac48106a907de5d781f6888f2ebc47f844686ef2ebc47f837687d32ebc1f447d9975e23fc3ec429d975e23fc14e4295975e0a520fccbaf03f10e6e47f839a867323fc5d78338854723fc151400b91fe002c6448c9c83df24040f7434b92020d2a492c4811b3d248e47f8c86924323fc642491f8902368232bc7250cad2466088852e8533046c280843084cb23fc2408baf04ca1554481829892270e4464f47a3919a07443d1490d800a1df2485ccc1191610fa484c079148d120e2418288907729344f6883a920f044c0ed4427884e10ac1bd49058236076a481c55b1ad524067488a071d2512066ca8a4706c2365a118ccaf090108b6118822d038923fe63d81b118f91bce52684ff06ba137a0d8c1b114861bca479ca4d06ba0d3221ac439150a10d23eec7dd11e523f640b8e3a901b202c40681a88bf7055c2fd44d189a20e5a47dc111063523ce2c5884c8a3729244b5851a91df1f74426427984f2055412c824a91d32ebc51f8bd30bc60a5240ec1a9103a150a084c113021108765d7821c91cb21746bb44ef89fe0ffc1a68a9d09dd1cd652484a90e691b8e1df83ac8dc31b8437181a891c7292c1ff83b291c3290c0d884de90df29240e282bb05e11cb651e80e511b10d3e6bf834f1b0119f61448cbf19a914b6396852c852f044421842898cfa0a2210ac67d0ace32bc10a8cc30ade33642bd829706aa21742c08d77105e36342ce8da110de15421cbc67d072d237e33e82968adb19f42b648dd8cfa0852132c67d04c90a6633e829891b7292427f83f908710fee524819902220fea275c40509d50fee52483fb07ae0c6a27dc4fb0a71236651e80370169153e323854e8beb094c2fa48d3949a288443d84f8886f292408c8463086d1ade661848109161ada3afc31506ce1d7a0edc51303b523362398475038910362068a4a8d6b161435a4125824a2b4439f43598b1a1e5c1ac486b9afe21ac6c048079c4638a2382c475100d04ce06081330d0d1896312879f147d12ce25987051489185e36c8a430f2204f456a8616918f1e7c32687208d131a2456386869183161436086b28be3288437285f0900f11cc40348bb809210e245cc5c109ad22de35e8684902b018c04286650c5e191c44a47fb94421fea10fc1311029086610f821914ad1ba637486eb035122d631987250d7a14b2457ca3d01c611a2455c64b0a51229e526888509f119f6671826919c1084633e8211113e316a108c21118e5227e6328c671526314a232ce4308ca391244ac5af0d5d224e129815509912236202837e9117184c30c81c69113068c205812e910f01e4131887f83b621f654a81d8809f171440f404d809a013c1c0405780ae01541c0487780a60dea158ca3d0562066243aca3d079a00f423e454194921504579852090e717842f281a890e30574125486f9b66392c6e38e3b1bb620e440b486d948609641b3ca4306ce0c52193c3271485218e2c688628beb06842fa48698d7a18d4343486780f2076a432ca4304aa0902431c79f04191f4e65a822d196d0e0e523838114ee0e0a2b5c5110a71159e2b58567196a32dc6568a9f193d166e52489ed078d166612a81af04950566089815888ab11542cd43e587ca166a14fc3e50b310a26144829e84af095c639467d842231d22cdc7d30b350a9e3e98e2e85430a8433e82a71ad1217e1508d6490bb0a846b142ab9bda0aaa134c2691479100612a840103b518de0488636813f007c04f47e384aa05742fa45b5948e144c2da412384fe1f8a085c10b0245185648886148bbf185c52145ab910216aa0a3c1470bbd19a652582f88c0328f41df82da841f003410744718aea19a220bce431c8a105c23845dd881617722afc60114850fbe22083ee88bb157c51e43b794920edc22e4843850a09e43d2484191f223ac1d6483f93fe13a241ec4090816066241dc6e509c520e66f582aa8c6f18dc524445d88ba10e241bc285047d20d632388348c6f16dc31b8540906b18c429446b58d821ad235cc0c5014e1ae2369c63d0da520ce0dd878a906309540ef42c18dbe0b02417c4550b3120b61a9835714ad20a64148a4688d328f4039846884930afc12447d59bae079e3ea8de703cd20ae37684ca808726047224035806a010c0ef402f805e00ec0ef477d8d821df2376c6ef0dda06a2099c133038d20a66e783931ba1209e00f801d0d6228f2266c4cd15de14f2346cdc70d1a0aaa1abcd7f06ae36021a9cd811afe0d4c412c47f14890c3e6bf847f061e29122adcd7f15623602154c55b0551)))) (q (q (ReplayFast.packedGroup 6 0x1b264cb86c8945b12e425f80e68d1f120c52287c30d1d219e12a8503035e219a515c1af0a06011a514c8a911622962513ca0713fe139a3f2c7c30fc928964878a4885931bec16445d18c5e17422d4ca49038a0ae417840af94861b942d44039947a00e407280ae94472554499422984be08a40ef47f78dca1fda50fc99d14b1286613188668a9b17b42f5854c8b3718e42cd454d85b206a4180854c94271b5c16b478f80ea1f2a347c87b0f1d01f603e868e852f0a5c52441fb949204440fd4a1180de1f2a380c9ed0e01283e37281a90b5e18c4357470190f61c0225ac3d1096928366498caf0d6d04a60e2821b0251255610e844118b6252c64a833912aa07f2505c667045d1b363c986cc9333201c2d8437786ee2662504c40d07fe1412500c06d0fe527e651f8bd30bc60fa24abca4907ee0f5c39a4159949605642d843c18782255a397c72f0b5927de52583f7098612624d5cd5513551c7e476871e93eb1bc427c4913949a27ec469476b83621ee225ac4b50ed5202e1ae88a68f63290c12a81a10f61120e51e807904c621d221dc80b10210e6e5e08a3d147e2f4c2f1839683fb08742208c5b12960a941cd843b19160ddc0fe8913090527ce3e684c88f8f15dc3e3486b8fa621aa4f8c11908c610ca113c25f044d27be2cb81a8878b129413383c48fe7046c3f949e98232076245dc11303c11ab645d843080d301a40cc468785b222aa034c94700d1036635680d8863f23b418f44db947a098c1e1429186aa1602146c28d05210c7e26d831e831b05340c6818a8cab1dec31c868684df09bc32a46bb8efa1aea4edc21d13b51fb613487ec93cb1b0434246ed8dda1f6236ac6d5049504260d1810889ab135456984d292af06641f88108907f2934378883e902704c440947ed90fa1fb210cca570432097c0ef40d992ae03623b7ce35067a1dba2e7c5e90db21e4c2e749d782be275a1f9c3f3148913b620384ec828f06cc0a349e39ca610f24f0c7170e322bba021c0431c85277e0da854893bb17b42f585d08a4b292431a896d0a491b8613480ac8a7b1dec370853c93b70fbc256894a93b31e4c10b40ab84d202aa47fc15b036604b447f49d782b606622ccc15d04fe16624e4c6e50ef627224e5c4e9160e138a4e4c53d15a613ca4e2ccbf11bd15f6502857c92f721744bd49ad843a26b204dca3f0f26026a4e0c03f0c1126ee2e2871a93731c4c43844c5898a292a4dbca3d178223a23afca4304b2113c0d8875e93430c344d049b59b1a15fa4d9c32b01fe119a4d7c397088e26ba4d8c47f1aad26be24584d0935b0fbc4a549ab9ad611fc2aa49a785fa26320cec7390f7e06721dcc3b907b20eb2402c2f914951c7e2e2889c8d8f290c12987130481143e3638804878b143c1e245b98b721c7a4d1c89d15ea226a0a4c44d0291268618589a0909b0b5c42649958f221b644a84411947e163447b89950c4a104443949a19486113422745bf8b7e135a4cdc1a708a118fe47b863e8f8b1f9c47b87c4923f039c48f49998906122a4cac7970ce217f443988b89323375c155486d9486055443646a190be35da2a3cd8d0d4106fe0df8546909b1614426498f84d613ea4a8c6410e4a25424c6c2d70cee161438446af8bfa1aba4c5cad10e3d17462e985d10351201e0a88806930b113412c824a841b17f40d4858b0f220832111c6d90cae1c320f7c1ef044525fe52186d90f22133a062c0c5038d254638f8ad10c4109f613e893289bf2f9c4458be4813728fc2e288f7013607d21a1c61d157a0d0a1f6cabd09bd02260cf808907d9052612c814912a125f60fc82a492f735dc4bbcd8d124525d66dd855686870d741a143c3807a0f0c056496f8a0601e40ef44ed8a3213b248fc0b5148d242e1e487ca8877322c649843b1215205607580b0872f322c1bb84d112260e5a130c26108bd06760ce8c648e0b390c3828e448adb290c0d7886487fb023437a881482b30ff40d58158854315b415048dd91ba0a822b7c56d0add0a4e46e856e83df07bc149457f923e15fa4b4c91f1b69248e48f8db284af095c49142118422248a46fccdb11bd24866388920825f068c0974279837609e22f8c5e90be1200e1828a4a8c6f025431b409f803a027a216c01f003610b23f1c1a10fc51b4e33286d28c2f185c52145979006165a085c40b021509363f4824c92cf0d7437146ef8dde170c3c8832e829f09640a7457d8c961f622b9c57d0ae5258e036854690d72f9c5f2886b0d6120261ae83bf0ca51f662e28808873328143258398825701c4095406980fa01a22fac1490be90e5e3ec839692b328143c8895892c332fc24142899b76370a0fec1fd0511214e42d858510a525761cd843a92b728142e2879f12b319343d246a1923e1a8441c49259b1624924abc28509e524ae40b892a829f053c2634955891632fa21cca4908722a04219495184fe092a435c00511151afe1538e3a8ac335fc6c0886b0ac1156e492855b0d7d253e6b9894881fb2f9c07e8be49217242c1c88cbe84eb1f5413a494d99b2237a466ce43119a39124a5cc6f124104be087812e833b067463349499b1224924a3c1b3036a06624a2cdaf1b85250e1cd8c94892f0e6c21f434b892e0d2a4a0cd611ae524fe21f84d0927b370c49bcd89124a36ba3b6c22d000a1db2485cc95193e09f4654890a926b) (ReplayFast.packedGroup 6 0x171440483bf06160d7417c830d05fa11345138841148a16343ec87310832191c16b848081a3101c52484ff111a12a413b81d102aa121c12c88eb05fa26340fd400f81a2003400785b081a30bf43aa81490eba1d8c0928259080e05540a785eb0bda23ac2d780d1148a12c401e824505ee138c05a844d145a14641a840d1835e04944c6808f06a2281c21c80d0829f0bf44b382f906160d7447c8a45089a2634513862701a31cdc4b7405782921d743aa8763147a015c526814f00ae293451e81490eba1d543b185e90bd617b451f8279065e16f414c84010ec61d543ae8149147a015c52685eb0bda17a451f827905320cbc2de8a050c9a0acc02b8a4d0ec61d543ae8149147a17a451f827904b207ec40088e301a110062008a48829f20241df830b06ba0bf417c830d069a269442087c5148a29241c38a3f04f2053c2e98445865e16f4502864d024a1b2c0e385b70fbe2592200ca050c9a0ace4d286dd0f09034619785bd01a10a6619785bd04b2174c52481fb11c60bf4068c8eb134a04944c64057947a0efc0688a4900ae0ffc25481550532070448c8111088a0c6a14cca3d04b2015c0688a4902aa0a6415a8a69056600342d842b3855e0664226820f04960f2c2e4820312b10a6652483ff09520a620fdca4909fe291401e82bd03f6263c15940d180ae28f43ae876701a2243c02b8a3d0eba1d8c3b385eb0bda1c04433811d11561a3c40840d18f06243c4fd81551012202c185830d0c7e188c52d8a3e80af27ec51e875d0ece10044fd8a3d14d6015c51e82590eba1d543b1876702aa244c453839d06ca13e431180d10cde0efc185830d11f218fc5348387147e06a446c87028803292448788a706ca0efc2004a6b895205240aa840d1236247424c8873098a28fc25a830d041a053e0e686ef036e053a529c2bb06e21e3a018ca3d00621f2c07183fa945701e45154909949212a424383fb03a20322446ca3d006e0efc0c7473f949a0d741a6ca4d089a0d3227ec5af13da0d9221cc73f07db189c33b414982aa052425489f685030efc3c74277822e10e20a4ca4714920a0446583ed06c2101c0a48a270382070c2d8414986c228f444682f9148a17d43ae815504b2188c17e830b061a23e42268149049628fc3ec85c50b1a1a9c383827687db29344ff84fd07da28f2446c809147913f6068875d0ece293427e8881122e16bc43981c9147e28f4185827f13710fb62028361077e0c2c1868401149a11341f6440184b210144f68909111a1004058802514a60dea2cdc40708a114c64c9859a86d3124c5798530850328f45358a6d080e17d40aa825910120c2c1868149089a092c140814706d216c2536c5e9147e166451e4a6b94921d9c3dd43d9861a0ada1dac3d9076a0eb21b4c369038628f41df820f00de188c01480b1010e016c04447038c9622ac381871c94d328f43ce873c8e0f216c3834a6794960c12518ca3d04aa02c22a8cdaf1b921654417859d146215422cdc59b149125d64ba8dd8817f290c0db80be870f162c1c343f583621b9439e43ed949a0fb41fa4a6394920fe421cca49038a0f5c21c4a618c9e04c438a4a238be61a024f8c7910711276652584c3080e12624e4ca490952045a3c7ca3d05861e3c0e2498f948a0bfa39ec2630e791c5e5248437154a258a26fc0f101ae1c5a1efc097012a178c26f8a3e86ef06a42c3860884ef09fc13b425784ae3194108821318822a44633426188c609820fec37703f90c5e1ef88f90fce0c5a2d1c1a70b4525562038a60853b0a744aa468780c61a1a488c29d14452136048884c8e5f23ac5314195832a1cba3f2c9110fc9238636f86d911c1262e4e48a4292c727c452444ed89da293247fc9d9147d139e20788fe89c70f444c743c3878628f21a1c343149912d61858a4a86a329341a884e686cb293427e8b0109c50d8e1b18a4c837f0d940df42c98ce20b22135c26b0969100e4c5871c8213100c08444d589aa28fa266c4cd148506960d289628cbf197c6e7439d80d6023452689fb0739026e04d81a892572924712892a93eb00fc05645d79492243c4f685d685570aac6ec8da70aad1ae635c81c6939727d4526453d8a7a290a3b8ca050ee11abe0f284ba8c7b1df411d462b9396293230eca4d128e1872230c63d0c561aba22ec45b1512115a130ca3d08c20b0c22e826b04c129962a285b08ad712bc2b54a53822a294a531c8f9075910e615d8438920b046c289887d12092986291899a8cbf3744414865e94bf291c15e85b494bb292403a83d7086923660db84c688bb236422e83d68083292451e8a47077e180412a80790a2600943b48437008221ba52dca3d0c02095438980c7049505de08e8a5482e705dc0b980ac94ab29241fb845f063521de43b837e94a701043e44a5181c6117202bc2f91489013602b804d08ad293e52383bf00de0dea4dcc255137109de51f88f7050a09dc20c873105e52906523850306ba0dea51dc2bf07011eee3dd8a4c8fd7291c15e802b0fd528e626b80eb0c1928de3338868946b292431c89ed0ba928ce5268a2110f61eee41f8b050f7511e62d78a4c8813292c23c840903312126372852793da141203fc52700fd06fe03781be82df23ac4fd87e710f61b5a0a5c14b02de2122518ce4b1c76205c41c8a2f85123772171c62f05c5265e202850309f9)) (q (ReplayFast.packedGroup 6 0x1fc41bc84e503fe0e4c0e287fb03ca011c49c81c704d21ea433380c0828b21ec2f685eb14921f9c52285d10592277202eca47149201e44878a4b041a16c41df835d05fa0be41858413075a1cbc28181b314820dfc22882bf00a6016402e82cf0a4a09241d482c506fa093c4df83950a360512317c62f059110c603c850303661fd2106ca47001a0044157820d0b92277a106c20d147e06fc183420d8eba292a08ac013001a251c50040379432098c08a81c5058600da0f0c04b03c1047e4d2820c80ab0154218410d821a047c209852e91471df4333877b045e071c2bb82ef0d06047425984309143024c04787910c9a1302446c5c511da225a267c4f315aa133a31bc4a9029a126a2accda70ab225d22ebca4913da243c2eb81c715e618da433ca11147902e605c884690c720044c645cd8db21e4c2e6455b8ab625221b5c4c306d5076e03c81da90c3221452643b1835218b41d848598a0620ee20384f08a6f252449289030a6d20d652383cd14bd20ae3cf864708cd207652688830f75085e51f88ed042d0df63f3837c901f203c29547df93f62122342ca45132619ca1d3c2fd060a0be43eb8a4480e3291c03883a6865f0cbc34247d785ae0b744d285850bb11f16525814d13b11f0609585b08f1f0b6452643e180f20f823b1c9ff065613e23aec2fd060a1f123aac8c115ba1ad2395c06b00c2264c2ba8a228e0709a43bd84dc8e03292c17c42e98c8e0ba2180c30106651bee0728037806e02da0dbc1b714851b762c6879f07451aee4ff89ba8d6f09fc4dc46af98a612b42df468f941a2532306c6b7195a13262648c9e8af312e425f8a56887f218421f44198d5e197a207c4191b9d051e20781468ae315c42bc89031aed16b64d28862854b087415243a38b8a23dc306419590b2215c0ca83a30b5919fe185830d128d081e50382068b7f316c4a54461947e21cc2df81a8811b018c042808d0df61182275c07903be25bc27546038f22180a2e9c06f0a5515ae51e8a39016114ee1fc883283e307c4190438994861e5c1c4453991d61f8444b45298fae1f0440e450f8f3e17143d244fd995a330a276c6411169131e430893e86a335ac23f894e837729340dd8350842f28fc3cf82168983199c35d42078c9e081c3ec40b98172214218fca3f0f26171418f44b78b8a23b417644b1838e195c2de8720821f04740878680892b1e4c2e2873086a329342918350890318e43454439949a288443d84aa883328a46e8441180f2241a200c77b0056241a1e4c6f10fb10d663bd831c818b0d6406243c3947e1e5c2f4850e8763194429443718c72288a1b5c3f709350cbe572867e830f211c0c3884e862b0f442b543098c261864339430391f223c41d642f7947e23dc47f42b38f2220aa06ac71d01aa1c5214dca4b02aa121a14cc3bf0ea5080e389886484031f7c45288a083a319bc52341b9947e163447b879f0b8a134a0dbc1af0535052e22684f082930f8c073406584ba14e202fc4bb0006197a02dc2850f220c52018c4b3098a1262007c88d0062179451f8a3d077e016c0078a4d02aa00c40e485ed0bca28fc51e87670f762214311830b14b5016e52484a907ee045c216878e80af131c2a281b90b6100c60078a4d0eba1d543b3803113fe015c3dd8325039e191c38a85c9092216c202bc155029229241828487001e2934018888d0eba1d543b18a3d077e09ac02b8a3d077e29241fb84a9022e1e3c00f82bb10de297428387cb145a126a02bc9ff147e10442c688f70b8a00043f088810d66228c38d8a690152052c32b4031806217a44498a3e8063003c3ae8767053200c451e8259039a178451f85450b6100c60a78a4909520fdc51e83bf04b20c140078a4d111a05243ae87630ece05540e88a3d04b20c140078a4d00ae0d7c01885af0bc2299451f403186b60d7c51e83bf111a29244e48031111a05243aa876302aa163447b82fd061a2422018ca3f0062294c52e4057947a0efc12c8305001e015c44681490eba1d543b1876702aa188c42082fd06160c340db84c7049628fc13685e10b1a053c4848499149201bc03284c104d61f2c10182010fd2016c02f41d186ca10144f683b104ee292400f81d100ea121c3c783c3147e291447b8359134d0a6651e8259001e29343ae876702aa01e426485ef0b96201c0d08905147e0adc52485e10b6216bc29d8364829f13f452640d18b5e20ea007c00f0376148c2cd400f82aa003c0aa81c90bca17b451f8a3d12ce0c2c52d400f801e17842f58a3f147a259c185830d14b5003e068800f080e1d743b18a3d029e06a414c87e10f861bfc2a185ab06d6187a14cc495148907ee31382d6829f14a441a811d10cd049650389ff06a10346203888d02aa29244e484a909fe09dc00f8a3d04b209ac0fd80d1101217a41818309147e11343c7824b07920a0c138872b14aa236c088837100fa12da068c407149213fc44684a904ee07440a4875d0eaa1d8c0aa848705fa04944c680d111f2259a007ca3d080e003c13c81bb0a4628fc1a885e50bc216bc524835d0795003e203875d0eaa0a645338259080e05243ae87550ec605540a7840702aa003c2628499061a06bc25784a304b205541258283056601e42f585ed0b5e13b407383bf14610ace4b3830b14b5053e5248487024a0344186814e853328fc2f485e50bc2) (q (ReplayFast.packedGroup 6 0x1a6c344878280a3163405a8777147a28fc2c785a3050e020405a8a4b149a04c4261818d02f20644028840d0a9a27fa028ca3d14960a2c028849b0a3a12bc0ba8171123d1dde526890f0fbd1aa65238079147614c22fcc977136221e22e8c42713ed16e6352858b141d168e05a8a4d14960be42d18a44829f2934372881d029d168e4ff86e50d521a942c5858512a219c437c84b1064a1bfc2d785f9141d166e52584c307ee174205ac0b5149617fa11aca4b038208d40ae827f0b46218a1f6c49507d9062e39385b8816b292c05a8a4505f105e6261814d031504b636c85bd0e4e1a8a003c7770f0e1c8c00340b5948e02d43bd863913261cea05ac0b50b36292a05aca4b080e1f1425784a3029a28f41df85190a3e163451f80e70f9601bc2d8812d0a5e05e40bd80b490670fe441940ed81da1c32499ca4d121e0c943ef492f92ba0e42495c5371b5d1fee62d87fa84e718e41394607940a181a1cec761073a17ca492c6ab0805248e3728a4c8e771a6c39d492182560f02489cda706aa244a419c35d1065244e73e81d11213369c4bb483389fe20ca482c9490d691b4636884ba851b147c1f1828c8ec71a843b148799abe21e2480ca4505f123c64a1895c8da31b4420748798d1e21e2471c6330d1115466d3855081c30d2c7298420810328fc04080e301c11ffe3ff85aa801323d4004421d94920f5c10e44858d8212123b1c9770f4e1d8a46ec4ad128612b466588690c2d0e461c8867c90d3322c42e45598ab2079a3e3c51f0a32295a011c1651486008c5268a21120100ae4c988690efa1f1c0e34023804628f4523802b077e1b82460c43710dd159603c856481a3034452647d986fa322c506468b9abe1a2a36bca4d128e0d0a2a1c7d9079206c44794529999612b4620839b0c2d10463be81c70aee0cba000c0010fc222044608a450ffe291c1ae89ff147a0efc39786d705ae0cda000c0011486104415f823f148e13fc1ae84e70b62293c51e44119102230452287ff0fc2150c000841106ba291a208c9d5138e290c29487910e62172420888dd0b6121364268a4691bb277c51e441189ce08fe333892e800314045238a3d11021f844ff88c1148a1ffc000835d077e1cbc44b86d70b920c34226820f0b621f3420888e300020c3422688c1148a1ffc3f0840706ba20cc1df872f0dbe265446e823e91c70b5c19b441184aa104246fc77b14152376142833712a20b5a46dc8f70ee5231e25989f691830b2451e48b583861f323b8c8f70ee111266b08448914b0a1426e45df94861b942ef445789fe052a229c453157a115a27bc51909ee20ea2d5c7c30b55209652683250f750d3e1a78824913f12b44be849690f325dc3b189031ae51a8e38d86a313c119c6338854e90c7292c2d84435949616c20c7ca3d077e063a10eca4907ee10d20ebc21d1296248444f82a483ab07540eb80ac90bf1b6409e429980f20a6242ec95d0cfa19ec429c3910fd521361df85b490930dfc01287c88ff7252c37381f88fef144c443437193260dc20d3c523034e21623f8ca471496243c206830d061618721b8c57506e11fbe47588628fd7327c24b47e58f221c52296c96d0d9e14b20c6c4c303191ebe521805d0de2132a3d6ca070a4615320fcc1f91296248444f897c8f530f9c357478b988212b44d64413895a250a151c2a3082507de1f381f68ec7363c49146b59b1e25a22bfcd8f0afd15c642f85708d1f217c6bc468d90ba15c2345c85d1af11a1e66088de8cf73304499425784ae325a31bc2571931002e12b800a8423084464b462f8422326230ac21100150fbe3d78c94843b08741f74441843a11020fcc1f907dd114604a845087631d8c52643778db60ec2159c2b314850a76439837683fb0a740fe410d82b604322e8c63714950ba633282e88b47070c125436b86d6292a29cc8790a71100613484008b23294451e45318a62292218ac267062915364248a4c8a530fe42d145258dea1a1a28dc08f1099023648b808c89fb1f9c04e4339947e2f4c2f183388903199c3be848089cb20043d644518efa18cc345443b851e06a21b8c77b06e1104e2b3868f11b90f9e0fc844087a7291c15b883486fb327c24584fc86f3171450288c685c71b64042866d0c5a1a1a164ca4706ba20d2106c9ab148907467128591105e1a3449541bd8b92281c4d1412b86be04aa0b7ca3d07a602c205cc9a50d69017602e8a3c81470c8452c899d10a102860de878a80bb26941068a4b00ba028427385b08143199c4978a4b00ba028c2538a450fce02e405089fb02de23e44628967148d05be44b86d7019e0b5c37f88510609028e52587e70172028402e820d13f60bf40518a45148e0efc1ae872f0dae05bc18589d706d505be429816f0cce24ba0b7c6770609028e02e8a4709fe0d743f540a1910a21ec0e880a3064a291c05083bf0e5e211a05cc1cf149608342d8409d817219ea02eca4900ba2744171805d139e1d243b08a490fce292c10689fb02de0b2444b86d7019e0bf417c85b1060a291c52287e50352027405082dd10b6215416b85d708620482164c05d144223e44b38a4682df292452582f9132629120a2c9a5118208cc0e3405d80ba29245258993148a0be202eca49121e27ec523807900ba17ac2f6887b02de0f9c3fb83bf0a0605143f7862f102210ec2a685290c2a) (ReplayFast.packedGroup 6 0x28fc2c680c100a2020420382f905fa102c2d8840d148e0fdc1df80a50c7207345268a450b5628fc47b89ed0a820f1c06e81070d4e212c3838677103216ec26a830910cd03765268a3f0b2e10ea060c2f913262912040c051080e293420683f70816020429882bf0f86264c31c877b148e0efc18685b1056e07345278a23007e0752040ca4505f1014618280a500a203fc31f8a3e80a30204028830d029a291c31c80c1025e0ada060c08100a203040528a3f060a23dc2cd82fd029a130c52689ed01fe129436c80ed01ba1fa422e821f025a0d942a087ad143a285c4c089871306224430784d481bb28fc47b830b061a0bf42cd8a4d13da291c36c808102620efc0c380dd0b5628fc0408131122e21cc09980610aea1822099c5af039a176a06ec365078e287450b82bf0bb601e41c1846b0b92135418c80dd145104b62d58a3f11ee245c439812d0b821e5c26b412d8b2e16ba076c0a50b1a28fa06ec61b10cd03060408a470a46266a028c0ff014a0204523812d0db20bf41828a4d0cce28fc47b89ed0c721dec02880c10b76135406e80ec81831dec4c98639018223dc50582f2825b0d740d340ff948a0be2052ca4701020c34052812b10790296052814d148e130c24c83bf0265029652380ff06be029420585b0814b291c05280ff06be04b4522835b00f20efc186877b0102171c0e98753063904b626182ff0812091207fca47010203fc20587c081ff291c17c8a4506160c341df80790ef6020409585c703a602a63a9831c814b02040af815b056e1f02040c305010202a451f814f015228fc52383bf0102051c17c8a4505fa05842f2800f00a20c3418580ff0e8e1b5c51f86d913fe1b3405240ff947e23dc3c985c509a60c2c18683bf0db213cc0968461039e03fc2d884030316219c392861905e5058602882f6829f053c2c485e505ed051e2038a3f11ee1e4c2e280810db21dec31c82fd061a0be41858a451326051c2f0805109a6182c09685f309e61134321414780a20bda096c5ab0dad02a60408a4705f2291417e86d9015204b4526814f103a16ac1b8800f027904b604085990ef61b6441140a98db202043bd86028103291c18283bf0102281436c80a9147e12542be85cd11ee014417b87610bca0be417e8933148a02943c140b5940a181c0fd40a9948e0efc04086d9015229343bb88850e5e1e44059ca050c0e189c1d340a9897a291c1df83050102281436c82f906ba259c05a8a4505fa1cbc18b830d06160b744af885b10aa106c38c85c90b7a1b5c2b2894713be175c21785dd0b6102061828a4705fa020417c8a45147e1e4c2e288f70db2014417b84d50ec217843a485e5016627fc4f68a1d142e1b342d585af0c760e3c38d846105e61c243948631015208ac3448989030a166c29040b3861a0c2c36b40a5947e0bdc2f088f70b8a13543c986d90c760e3c179884f014a18643f081f50f96073c03785b08103020452689ff148e0efc17e80b305f2291436c8051025a063c03c803f0f9603ac4ca87910c4e0b5c339847b0e1104ce03c818102fe11f2096c993148902ce17c8a450ef618e439584bd148e0efc0408e53149a27b44ff8e7d0986378c5e080b3110a0d7c1ad836313ae10342d784990b860c3435b8ccb132a072c6d38c410426075c317837d129a16e44d18a4508fe35ac2458c9f0c2a15a46aa856f0af60d544c986391b76178c0a388f717a60fbc13e8d5f06a204cc711892908560b3c0b040b39b4e0be45228c41042635545e081d70c5e0df40288081149a291c03c89930c721dec25e8dbb077e394c4ff8e7d0bc6378c371872f061a0c2c35b8ccb129a16e405985d11c4604b46d3847f1ad6122c64f8c41042618542b481d70c5e0df42b7857b06aa264c31c877b0db204cc1a88d5f04fa0fbc5e986cd0745072e04780970b66088a0b0c3a90f7902ce0b089d70d0200fc3a980b3039602f42a4414785da1042040c081097a291c4b383bf06ba051c2d88867017a277a099cdc70b2a20bc6d38e351b5e15445178dc30e0a20e44148274810312f404088f912ce291a040ca4706160c341ae83bf05fa0be452280510daa27fc4e789cd00f2020409985bd1166268a099ca45139a27b4523835d132618e43bd86d90e760dac2a08a350cce04ca3c1ca45132618e43bd80b507471e4c17980c10c161d841d1473b8b561dec31c872b132605844eb865501820734179810311291b5636b8a46897b28cc46184bd0daa185a25ec0b509791b562cc8a328d531b64492460f8456183c179469d9abe0d446d7469b8bd21e4c2af453d902214f2305c5770c15190e092863b092a0bca2fcc09705e514362e18896831b063420c44bd947e17a447f44a5896612621e8c49f097a1262032c4a50a1a0f440324433857e10ca23dc69d0a6909be13786d4884f17f423d436b884e0daa2dccd55148a35ac23f897a8b472f044fc44e39abe0d42257c4af09c514b637f85a28983190c26042818c8a14b200bc01f003a005c1408a3c8b470b5c47781c68ab735ac35085f88a9b35846b9855a8a3b29242808436850f32dc3998cb48323008400f834e831b023c048856082eb025c04c856082e3005c00c834e8103291c1df80790ed21aa2028c051149605343bd863905f229144c9873a80a302d452680511102220c2dc405180a21dec31c8a4b0cce))))) (q (q (q (ReplayFast.packedGroup 6 0x1d44ad8995000e291c52583bf060a02cc17c8a4505fa01d450286d902fe23e447a88e701ba1cbc1b088a70c5627ac4f381bd05ae030438486670b1e02cc03a80070db21dec06c85c9060d05fe525807500a229240bf83a6818327ac4ce8953018211ba0deca050db21c9c2de862713c21e1c4a983210d4a1c220bfc7e7148e0efc50285bd05a622644598079068103063c386a8800f03040288a4914960fdc3338a3f14960c2c18686b7000d05361ba8373052d0306028859b1491001e0288a4b00ea200c52383bf0166287450b82fd05f22914003814d00ea02cc3bd86d900ba062a003c77b1b9e374406088b11152001c0488577075e1cbc02f868306de0db436486ac829b2f4c6d38a3f00a229246658de31c4a36ec52582f90bc6200c1f38c4103f218bc1be894d0b721a4c41c8d6b148a11fc6aa8c9f091608ac2b7857b06aa09d44178e53067a0b3c0fd81ef03ea10f4725828d1c521f546e18daf06a2357c13e8bc100fd02ce52380751496293406e80b2814f07d40f740a3867a0b3a003c7e70db222c445480a30f0e105405a83a905ba0ebc0538006829738a414640b38db21e44059412f9ad615ec4d8868c80eb291c03a8a4b0609040e17681c680eb292c08187e300a229245258103025e01d42778667131504f63f08772825f28fc0818051149205fa081ca4b0db204f408189ff00a229242a18669148a1e4c4ff88f705fa1a9c097413d947e2f4c6d380511492166c620833d149638d47298de31c4a19a46dd814d00060c240288a49147e01d436c814b027905366b580511492292c1fb8669148a11fc2cd8c4104262f4c0fc862f06fa327c245822b1aaa15bc2bd8a3f1b7601d47298de3029a014452486d9029604f20a6c14d1492144c52288290cbe106446089630aee216c36482bf05fa14220a6c91311ca0c5c4a64147948a355434e41039496014452488f3028d01d603a801900361ac400180511492292c3348a4508fe35546b5859b1882084c19e8e351ca6378c7128da7020636ec3f1895502fe332c4ed862f043e0a4c2bd8355029a25342dc8275105e16740fd81ef03ea10f472588fd10721a4c46f84ba829b084c3178bd104622f0403f4103820623dc03a800300a229240a686d9077e1b343c989ff0b8a18ec0e387db00f2226417688ad06c20d02081c051149228fc0bf8a3f1b762f4c6d38075000601445248a4b0cd205342cd8c41067a38d47298de31c4a0c240288a490a2601e44ff8a4b0cd2291436c83bf0b361dec1ae8001139e0374273837f0bfe16c41e5841f039a203c2e481bd0be61f6c1d486570c661c640818688818312ec06088e286130c2418bcccb02b2095413f81ad10e10c266b58a4508fe355410981f90c5e087c1be856f0af60d544a685b904ea20bc2ce81fb03de07d421e8e4b11fa20e4349899509750bfe2ae8e48854f0a9c2cf42cf902e167a146c8171c790a066e48ddc84eb371c2c9426f9b8e3772115c6150ad1002e0058568843f18542b342158016159a0fdce7d0b4907de73e856283eb39f42a941e79cfe16920eace7f0aa5074e5108a4c83a31d641ce41cb8ef612020d9c4271485028620380a0834f0264228413f86c204fa0c5c9f11485061e2b28a46830b01841b84181899e290a0a7c635050104b642f8a42821b06cc08640fd810a149207dc7630ab501fe0eb83ee80eb292c03a87e300ea19a4522814f05fa1d5c09688f70dca119c4ff86a7025d01d60968051149619a452284c3030a04c403a841910b6060203ac051149206146dd8ccb029e04b403a8e7d0cd229146d3847f1ad62f045248a4b07ee19a46aa859b1882084c30a833d1c6a394c6f18e2503ae18bc2458215078a144c0bf8bd107de2f9c5f2882701fa03ec1eb88c11026127c03f418599960144524814f025a01d473e8da70dca292c3348a4508fe35546b5859b1882084c30a84c31ca6378c64f86cd091627fc3c985c50ad20e3c53082930af60d546dd818103a216e44a6837d13b618ba0c0c8f71492292c1fb882908320f5c2c182fd08ed01d652583f70cd229142cb84c30002270c4e7835d09fe028437685c50c9e01d41eb88db0fd2114a096ca4b147e04b4665827f061a0c2c4dc412d80a2292451f817f1b4e35ac0288a49149619a4522847f0b363104109861517a607e431785671aaa0a4c2bd83551b76053c50b8a1d0ef6394c6f1837d129a16e4096805114920cf471a8e251bc6292c334859b1882084c5e981f90c5e0df44a685b91ad6291423f86150ace3554149857b06aa36ec6e38595105e167472982fd178228fc06e8c4117a607e42f184c307ee0cf471a83ef04fa357c1a88daf1b8628bc41c88171c76392c21e81eb03de0d2c210876f1c52079c6eb88290832197c1eb885b024e161423b412d9cfa074420c85770cce04b20a5ca4b07ee05741e8830b061a0194261835d09fe0a3411a814b07721464137417f9496042409585b0825b29241fb8dcf1ba220a420c865f11520f5c048812d0d0604640b0c4b30635053e523814d9496014452488f3028f2934525867e8267095414c408386be020a03aca4700ea268c1c98768825f1c1c1f6412d9b9e374425d88b1075d01460288a4a81ff079c2078dd681db07dc4a540dd91f223ac4b340c189761b3c36840a5948a355427140818e0e19da028c305014a) (ReplayFast.packedGroup 6 0x80e5228993098e13ec3394091948e292c048830b061a080a094ca3f0c4a04a409e866502cd02462a4809114960fdc0b28163056e1224020412990f627fc51f81b90c4a04f43cf8129097a12dc1c281668a93292c2a4830b061a080a2a6ca4b05f1152652683fd13fe024436f8a4b02ca058c15b85430a92292c17c4549948a0bf41cb82b51099150e52580890cd628fc0dc84bd05f2291417e830b0a85024652382fd14960be4185830d012229344ff8a49148a0ff436f8397040502465248a47149a1b7c51f89ff0b8a024452281b91496150c1014397877e1ffc4c9866b02c61f3426382b7039a020c39783970352054c2c582f28a870efc47b858d132619ac3e684c700de0bcc3098a308a7724f405f40d38f02034c386409d864a027229bca490ef60954054c3bf00f202a2298c16309ab020c2d8439789aa0e5a293ca4b0b6106fe0df87cd064d14964728751037b241421a842b0379148651680b0836f27fc475887b0fb6050c0db880c8a3301ec1e541438fb6050a287c9ff12a2054c1c541078efa071c083823a84871ecc12144d5922a1352222c9a50fe21112286cc41113d111e51f8bd30bc6111a1ddc41508360eec71a874489f718cc45b44c78aee1b0433084c688c725f41c841619492199c25d805f0aee1b0408c868308c6058213bc0e501c609da27ac577039513be5e987a918a627e4256893089c7188412a88a4899f16f40a988431259024604c809501221e7c21943979326133c1cb44d5932616bc267c6510aea1af21cbc3970351131e2bb89e4897b1e7c29942af89fe0abc29d44a5823a1042235c7a918a63104256897d1261090e34981bd9072037641781bc817f09bc235408994960be45258305000e0c2c18680bf0486291417e80dd149a1dac51f89ff0111125e5e88c4112fa12b424b42439496001c0ae82428113143c2c6879f0d4e190404444818efa15dc29a4395949a27fc1ca4197832e0712235c99108d511f652686eb1106141223dc96d09d9094e521825302aa09021b3c7cd06cd11ae14f81bd91fa0b3c0de435f9ad61a84225422d845a13420fbc839126e11aa053c14b014d06f620a81f70379029e053833d06bd11ae6e187d507ca11aa053c2a7014d11ae35f85a103f607bc0fa8289882a106c1448744814f07ec20a80a685ff391c14482fe88d312b41c844679072117647e8414842b008410a445184ae0852059c637042900860598636803b108431b40198232007400c83d700410e4647883910fd619ea116c19102e208b2155cdbb055510d621a828085570f441408dc30555112e6b5823107f226c43a8443d9ad6250421e4449889224aa190cd6b064110f648289b107d90f561e889b107a910ee49b89b1125510d66d389368867195c0e386410e4110ae6dd8402884f23c4191419d9916067414a4021803200740104085949a018c04240b3888202cc11a44218f520f9c3fd41eb9c9a07aa20dce4d13c507de72581f6882b392c4f144139c5638e2207cd610d1d079e72981e683f7394c0fd44099ca6112a13ac9b504e9100e2bf827486ab0d5413a43f9936a1602118c57f0b0101fe03f823087df250c11843ed8a6e1ad21eac5371b610f464a48db0879727d451e43b3880a24ec219438b87660e2a184c309149506761e5819c86c31b641b041938796064a1a7c34f14990ce634d8a42830b0ce451f8bd30bc601fa035c06b03090f2e03a8412878f0a8409743bd929a0a8c09743af9916209c3df84c687471ffc4f7439d949a220448a8362872f1ba43694395949a1b7c293438f82fa310203ac075046907060e181c108690e2e52584a902aa126426287ee832721a40c9829486e729341b984f8870b03bc32386b8870709fc438437d900e04ac2d84375821216c21b9cb0509d10dc644089b306490dae31f8a3e86030c0452641538b7a1c9c0a9436589ea146441d4361940a19343c884b086bf0eec524425b94ae0f541de825b09f50a2619e8e2285030a241404351988212b41cb413d91ee220409e434f8dfa220c27c410393fe0c9404b8102825321ec4ff871e80430084362812886670ea41ca421d9492129c10e4295991631040eb8c93052a322c256885c831b05c40c64085810a1bd4199434b835e0d0a196c6f5105509966458555032205c41a7822d104e0992191c9c510a61a1a190c54d1b5d0c764d2864d06450c5e078872086130f542bc8498860f1f1c42c419d833a12b449742dd859e16841dd8e3485a70c942e189a2812f025c04789ff064a16f432d8af5065901c6523835f00e10a5e32689a50b1a1e7c191428d93fe26943f3864d05b2259213ec7e7134a146c17e4195832a170c0a9419d993e32a433e819d10b908d622086ae814b02944a2408191ee02020dec1f503dd06de4ff850c82ff1eac23487b4816702cc0eb40ed88be114a06ec007036d02261c78708810f022404340d981961c32028c3850716295a003c00700a217c452580d9147e0c2c18686b681b3001c30b40c18fce1dc2059c6e70b7d01d60fc86e701d901465238a4d06ba014452484ff000e0fe403a8a4b0cd213bc48086d90b9e1e6c3c988c7092a18ec17e830b061a0e3c39f869b117a232420e888c80eb29340288a49148e001c51f8a4b11e608d430b4007949601d43ae8a4b06160c340288a49000e28fc4908a46800f)) (q (ReplayFast.packedGroup 6 0x21040a9898c801f01145258013005a003c005862504f22652022ca4b1492002c1ae84070c3e0efc005835d149621040098701148a055412c802d001e189417e8279095e101c36c867113fe1ffc0a9898d098a2b3424d830b061a128c4c2844d050609c41b2825b01ce0ed424e87d1007e01ec40d86088017291c005802d008a2652018c6631489002e523800b00261c04522802d0db229344ff804502a60b5c525800f0c4a0efc0aa825909520a6c1fb82fd09360204384898d061a163c2c2858b11f21cbc0e38885056e00140e781110062293452287ff072a06a449385c309b214643394031822e0c6c1618443044a08e448c400b9b760224525801302aa096402d8701148a00b402280671bc61b6452689ff02a6327c00786251c6a122c6298a491c462f0411a80210c1a0bf40058a4b061a0c2c17e80130e0229145268a490ffe27b4016867113fe003c1df8259159a00c4206840b08fa27041584031898a292c185801302aa0efc24d879d002609645258155061a0c2c17e8a49005a1b6452689ff008a054c00786250e02291400b872d13da016c0338031110a0adc41f839502161d940e28005038e15cc2d785c30df21364327846d02f614ba018ca4b02aa296c311400b9b4e291423f8d6b1aaa314c005856f0af60b5c040870909de16144e284bb0b720a440184067949a1b6452584391466143c52440459496004c016800f0c4a096404185450b6100c625d824280531d44014402d9496004c0aa830b061a1b1a014ca4508fe0a442dc869303ed004e044802d134a19340148a050fce004c36c87910cce08fc36584b10a9a291442a8a47077e0d7417e884110a1004e5238045005a1f9c5028089052e28fc0148a4b077e0d74420807d05fa0e1c033816502c616c40188013039a01bc0e1848f11c21b6c1a6880f027e09cc524407d9496291417c406784fa28144d2864d064e133c2ec847b149206bc47940458dbe291c018c02d0fce28140448297147e26940148a4b077e0d7442082f905fa0c2c1868a4510a206fc22680b9106e02d2016ca47011200b411f877b0cce1b640148a4b080e0efc1ae82f910820bf4185830d148a11340928067149600a4203835d008a0c2c186844d024a0be452282fd077e21043118089005a08fc3bd86670db214dc41984ff0002054c16b898d066e2b343ed82f30056228c01882ef057e08dc3e6862d07e60734037820f013602f40b7406783761cfc0a98a4905ae19640154045948e00a41a58067148a20044758089005a08fc3c886d90052292c2038a21025221ec4ff85370c0a050c41988bf0cb6011416f406794960be2016ca47005a0d2c014402d805215b452380291496058c0b282cd0cd627fc36f83bf108200b40148a4b02c6059416683bf1082022433589ff0dbe21ec09480671002050c3d8815305f20114299822f050a1c0c0e185b080cf292c52282f8805b0be42d8862305fa0c2c2448a45039a01bc0e1852b00ce274c44082e906ee162c01683b90f620f8c066839702a6138c38184dd05e60bbc12e825102ed00b61df80291496058c0b282cd080e150c52482af08ae0d0428f8059005a021a033c0291496058c2d881c302ca0be4522848905fa0b3431183bf108219ac4ff86df080e019c0a182850f3e1c0c26e8a3f04ba09441dc87b107c6054c3be802b02ee1a22022c80102c6059416683bf108219ac20387ef038e0b5c26280030aee0cdc18584890b62080c3f488b500fa292427f83d710de114c022831a808327fc36f895502a500a60448c531882084c25685bf0c6e00a414b8bd312fa0fbc059848b147e010407789c5054204bc04886670f220c742c589a50d962934171823f1ad636ec1b084bb126605d40db8e251bc608cc6aa88e507f220bc5e082c70ea2241421a8839014e1f546e18da7126d02a647382008083291c5258029149a27f436f82f901722912014ca470122010401480d11aaa35ac0448c531882084c25685bf0c6e293452281850c1a122c0628bd301de271423f80b30ade15ec6f18e350a6e0cf4102877b04aa02a2102ce250a4a2f04163403180621d52077c4c908d503164ff86df1496022409e85970a6e0fdc0628325039e135419640c591ee171411f86670f220bb44d182050cce1e44077843300620312102c6dd10e6191c24284b0806300c4263418593fe08fc33387910dbe28fc312813d0b1a23dc4398647090a12c417e85f881a3292c17c4029948e29340488237047a292c0b1816500820efc17c82b7148a0bf4246848f0b620eb429b81cd00de174c3a98029017a02c2014ca3f027a0a740128029065a0f5c104820508b101060448091047e1e4452686df18a6310410984ad0b7e02cc31b8d6b0916292c2f88a21136e18145e083ef0bda17ac465818501a212ac4e282a1025e0bc404882371496058c0b28791149a1b7c51086050bd6232c2f680d10ef612ac333883f148e0adc14c870b008212cc34042f18a9a29146aa847f11ca0b1c3a8890514920cf47128e350ef6292c6dd8403148e369c0b0853a85bf291436f89ff02a60b5c3f7833700621072163c185147e25842648446857b292425382bd058e0bc2119ca4b05f102e63f380890c9a19ac05c8a4b02c6059414b8a3f134a0efc29882b70e5e0bf40a985d910a213b44b98979046608bc42b87a105bd) (q (ReplayFast.packedGroup 6 0x3dc01685f3148a09a40c086990d1105765238133949210141df80790b220adc01288c1041e12cc0d240af919623440f083731492004c0178a430bd617b40d481cf119e22fc46383a5073e16c403680af03360f2a057c515057e16d2048c2bb109900be0ae81c1035a0562009c8d11196078427c84e91aaa233c462802d060a35ac0098c8b01221d445238a45060a11fc6b5802d1882084c3578c53016618dc46888cb03c20dcc7128a4909f229346aa8c8b141a15bc2bd80af11a2232c0f08373077e13e420684e9080a293446788bf026607c412a8a4900f204fc09983bf081a101446788bf0bd21804012802f0a2a0afc09c820f02ce01c41ad8367065907c651f81f104aa292403c813f077e083c15b830c83e314542598437085a0b0c16d40af9486332c2f485eb0bda253416c852911ca38d41f6820d067a10ac1ea8281053e16740fd81ef03ea105415588fc812312b46298c41041233342f48a3f17a62f042f181fc802729345228013015e1ff44f38a430f122b9c3cc874103e20cdc09d80910c5a1a2434b86950e1100be2598527118206b4017420f857e16d2104c4ad1882084c3578c53054a0e4202dc5a100b50786523835d01c20efc281807906fe014c52288cf117e0afc1f988550076290c2f48a3f10b6232c46888c5080e07841df803f0f560b0c0f281c7075216f444e41e18a2a12cc4c9851d0586066c0854039949200e438b81e0834b01cc03c82bd041100b60168a43147a055443281ab035a16c20c4c11b0fed045e37889ff0fc900b6016830b061a1b5c523402d841e0c1443d839f147a0e9439783c305f2291417e8263034a27fc0a186f113fe14e443d89a30f220024510871b0e620bac32d81890c8e204401687ef05ae071c46a88d7079e267c566869f0d22296408b8774841f089451e82630b8a28fc1cf8ad1041e17241d28a3d0172277c2d88431148d083e51988d31492103403983dd041e1cd40728742844b0c2c18686f10dae291a0d2c1a51331083e52483dd12ad08261e58514840b17fc2d8806d0fce203a02aca490952046c02a8734840728fc5e985e300e9061e0298186840316f44ff89a283ef0f2c28441eb90f629320f0c4a70b51072e37889ff09d1070612a824b038219d20e1c66b0cce090203bca4700ee0e4c1bf41c18bd21ee20d7c37f004a00d43e4403b947a002c0d78255148e0d7428183bf12de01e4515860101c200ec42441bf8c821ccc38e413791e204da004ca1d1352280c00441bb949a27fc4e541b7941a0ef20cdc2691045001e0038a3c832f144c5128996830b09a412a853e82f707e462984ad08c505de52382b5109905d6510874a82df0a1c435413f8356241a09bcc8b095a0c8a097cc8b07ce08443d48a0d18a63104256897d084d00a66b58028824b290c5108338822f04dc29a41158456087c2458c8b042100a66aa857b005104465218a170efe208a039c07301c602c2085c3bf0161041e51f85e311d22f4c0ce8911000e314a077c2850f221372073c5010229012602481e081c3291c1df818680b7104c20d82ff00b502d603c82670a22077a04ec19b032d001e005800714850106523800b148601f4020809d01420c2c18686d6814328fc2c682f70bca23dc3cb809b065a118204ec407148e148c4cd407f8126264c27a40418082291c185830d0dad01ee2bb8358808301ec0208a4709fe12a41ff80b912ce23e418582fd06ba0efc03e89ff0016290c3c886d90142265431383a705ae263419b84c5159a121c3f482f30bf6000c0378a4f016a0d74211886708b602f4270852a8083291c0058a43000e01f452489ed14861e44333812d0c72264c4e685410baa010404e407b8016332c2f18c411486001c629807d0172026c11a86370f22177c09689cd05d221cc5e98bc100fe253405982a1095a24442b8805d080e38d44e7877b0cce237c4ff8dbb08fe35ac6f18a471b4e0be44b380410ab6355417e88f906aa1d440a18435126e00ac41c8dc3149238940b083e50faa0cf403d40d1867a1052062ca430f22199c3d740b98016185a05aca49022e13fc00b8a62813b072c2bb810681371ffc0008a48810f250404340918a7a290a044c0fb120625da043c905068a0fb2041c3f90f4e08c2040cc530a1901ee35f8745054e01ea03eca4505f2292a033c6bf00cd016e204805a80cf10543a2840900cd01ee20a81eb00cf391c02dc0e103dd01164a08449068a24da016c87b10221392007c7e7108e162c1a489fb0139002e0058a4b0609002e525801302aa12d40168a3f001e1c94005864d04b228143af86d9084a0c3446c402d801e1c940058a4b0026055404485ad005a0de2007ca4b001e011452683ff03821bcc5234045801627f436f8805148a0114525801302aa12d44d2864d04b2016c3f382fd061a146c46c84b10f6e0cc406a86f9016a1f743918677051a0b6447388f5111e25c423783a10582141450b89a0808b02240058297147d00b60d8875b089d003e524800b1496004c0aa825900b61c043f88a45001e293431f8a3f04f229244d2864d140a1e143d2896b0b7a071c13e400f801627f436f80130e02291452487f1134a1934525815504b2016c3c2896b096209f2005ca471496002c203802d0db2004c3808a4502aa096402d83bf06ba003c0e0829b10660bf437989ff12a2) (ReplayFast.packedGroup 6 0x237c03e406b80d601f2096c00b02590676521800b19161104108419b949212a413b87ca831716144504137991604da0c3c35b148d05ee620817a8303314c1f4819c800300040f7417594861f34432400b801628f2000c1f5000207520a2c145149900260048a4c82670004099415f839629320adc15b1499050e4ff8a4c822304445264125824a293209ec00103cd04ee1d18a4c8207040c5264127827a293204bc0971499048e1968a4c82431ffc52641178ce22932087c3f5149902360468a4c821b0f2452641058a9e293207ec0fd149903b61fe8a4c81d3048c52640e787562932071c46f149903861478a4c818b0d1c52640a18692293204ec3251499026e18c8a4c81330cac526407791022932036c915149901a648d8a4c80bb220c5264059921e2932029c9171499013e4f68a4c8093285c526403b943a293201bcaf1149900d650d8a4c806328545264027923a2932010c09501321302000c0011495004e51f804e8003291c51e8001101200c409d80210de227fc43d8012800300040108a3f027600c43c986f113fe00ec2e288f705ee207c2c489cf06e2132a000c001000e01e42818021147e04ec01887930de201742f482f9061617fc20384c3077e0d7407084f106fe009c1d6851f040e01640cf86bb07d608a415682d5049209341e280ec806300ec5214027830e0dfa010c30500da00ec51e8a4705f2291404d8001000e17fc185835d061a0efc03c8503148627fc1bf802100ee01a401a81dd039e09a408e811314921cac16981a88043291c1ae8a3d077e000400380790a060dec2ff8021021a06bc0008a4706ba00ec51e83bf00f2140c1bd837f00a6008408681c5000617fc17c8a45013604ec52186f113fe09a401388830b86268c35183a9020a045a013c001039e290c2f981a90aea139c2ee8a491326043a010c021148e0d7401d8a3d077e000400380790a060dec1bf8053057e0be4522809b0bfe1cbc17e83b5148627fc2d881cd083e17cc2e480a104d2099c12f8027148627fc02e8205139e1332013c40709860c1c0188003000200ec51e8021148e0d741da83bf05f2291404d806d0b6207342ff841f12ce02f4050825f04ce09a452185f300f2140c1bd837f00a60c2c27b8307013a1eac01f8027067629241248993058a048412783328063071401b81e5024e012401883a908a61fa444c40a186ba0efc000800700f2140c1bd85ff008e06ba036c001000e28f452385ff06160d7418683bf00f2140c13184310df6011c03488770389019e5e08074806f292424f88c08043000401d8a3d02ea290c37880230f22157a000c0010076290a000c03b0001004e51f85e901c500061828037149228f4164813b0f22199c01b8a3d0082000451089cf14921bc44ff8a450142291c1e2853307fe0efc1ae8967076a0bf439785ff07c6050c32d863d038e0b5c4c6864f00061614262847708be089c1eb4001947a00040108a3d0de2199c0ad89ff002500864048a468003332c09d8c530f221bc43338bc1004208d43ec894d042a13cc134815b006e2924062833d1c6a36ec51e8e2513fe327c6b58041078e322c28084ad0a66057c073806d036a310402381df02ba017c39b86a106be15840748de305f200044178d55028a16743a88bd307362414132869307aa20e46e187d500cd057e3c88667006e292437884f30bfe16c42008a46828b0cb443940e9947a27fc00940c5818a273c4e68a17143a04ec378879113fe193406a89a50f0a199c0a2833f015302a41d0405b81d2242a01bca3d148e0ff40c0803b1486066c0c0803b199604ec6298a430f22199c11a86370fb225340598a3d148e01e4378835d077e378c6d383fd193e0be41828dbb148a0bf4020809b078e16e41aa823f088a322c71a850301c217fc324837f057e014c01884bb0d2620e41f2815f1916291423f8d6b1aaa178c6298c9f10e62f4c5e0843f0cf61d4449b8dc30faa1afc02d82a90aae08341a883af006d057e0c5826902bd066e51f862510e60be4404809b1489060651e803b1486199c510802302b5057e02381ae82bb276c6298ccb054a0e420adca430de21e4426540b9817228f209dc523080e266c523413990e622e40d44039915e00e2099ca4d080e0c34185861d148d038e51f8495063d008e07181b10266008c37888f3148d008e521800b04aa291c03c80e3036204cc2898047007621940118a4d0f7204a4244842d05861802011ca47148600ec07181b110ca058c01182550266002c15b81db085e2132099c0e3036204cc1a18a468267292407181b11196233c45f86f11486095401d88650f721374335802302c60a142998133148e0adc17c807904aa291414c899309260cd442d82d7057e08041d4838082670efc52340e3802627fc526840701c6291a07bc1a31175038e281835d0f35004e00982f8815f03943fc402f84aa066a009c8d1119607841b98a4909f2004c0178a430bd228fc20684e9080a233c45f80af027604e452380e302b6057c09982691045038e52383bf119e22fc1f985e9147e292452288cb118a27dc4638515074a00fc42687ab08520ca407187cf03ca284a057c1e11196234427c83731492004c0178a430bd228fc2f585ed081a13a446788bf0352073c057815f02ba004c46588d103c213e41b98a49005e290c2f585ed0352)))) (q (q (ReplayFast.packedGroup 6 0xc02081c0cb0205049e0658126834f032c1a740858196021204bc0cb012d048e0658122833f032c1468a4c8243032c090419b81962092087c0cb021d065e06583b08323032c40e408d81960232086c0cb021906360658a328317032c0dd417f81961eea0b7c0cb06c503f606580fc82d3032c41f41618196229a076c0cb01d903a606580e882bb032c43040e78196039a0abc0cb08f1038606580e0818b032c062409d8196027204dc0cb01350266065809880ef032c03b406d819601b2034c0cb00d1054e065878e82a3032c0f5414d819626f4526405d819601720a5c0cb05f50166065805880a7032c029414981961412024c0cb009100ee065803a806f032c01b4035819600d2018c0cb006104e606581d28267032c27440e38362068438a40878ea2239404380e2822f1a34345804e81c736ec071410587ca000207ac5a3147902ae11a85f50f1500fe33381e50d7a28dc161803f01550396106855881c710d40c6869281b701e41a98357032205c40f340018d7e1684144800081b30a441aa865f10f21f4c33e40d38d5e084c1298c40811735ac5228d5508fe1d44041406180c2022c2f582b2810f322c1c88751010e08b404140d182960b741dd8000819f269427e407b926a01ea065c133149503267218e45119a105c239847504be03d40bf40a79882075c15280a7091619f42568930814f322c0fa40a3947e21cc17b40a1947e21cc312407f993e322c24b8bd1147e13440b7835080fb290c0d08247149501ee7128a490296028c068800080df26940c5406b895a0572027cdbb0031010608d826310fa1fca003c0070dee1e4c45583990442082a016c693002d000e0018a46802f20e422a8200800728f4001802d1496013c03f8041002e292c52484a9096a0efc1fb8499061a12e425f806f00220fec03d806a8083001c001804f14920104525807f090e002c521877b0cce248c03e8a3f0b1a1e5c0da865d0bee1acc01d867911ee0bf441080c910ae038c069407f947a0efc0ab815102d605a4158830a80df29241fb826b077e0adc0cc86e300de219c0a485070335013e51e800304c601e4020804f077e002c521892300fa199c3bd89930c7201fc053800b148601fc03e89930ef6199c51e800304c601e452583bf0082120c1e581a705fa19cc1be80a0814f28fc2c6879709b60f2c47b81a701a60bf434240a18016290c491814302a5027e09c8a3e8107241421a407b829a03943e5406b94920efc1dc85b104c223ea016c003005a292a00cc90904e9003e0168de28007002c52186670ef606bc020800b1486000c2f0807d001e04ec08b400f800e002c521819f0006199c569858d0bd223dc2f0807d0bca0b946f18a4b1996314c6208213095a16fc31782a507de25343bd847f1ad6292471283f702c20be46aa88e51b7602844178da70a8e0802001ca4b147a008c51e8a3f0bc62f4c52583bf019e0eb400780030016001c6208c53095a332c5e089108007000c524800b1486373c6e8836f06da22b445983f7032d000e0078e250016001c52580cf1b76378c6298c41042612b42df80b30c5e0a941f78ccb129a0f1c6b586a1010620bc0358bc1149228f41df807d000e292c1d68861147e178c5e9800b1486248c3bd8667095a31046658c5300f2144c4d78c9f0032050c3c8808f0126000c17781cb0c7a1c2c3648711141210b446089a304360e4c04f4019949228f403e8007149628fc6f1800b1486199c0cf847f1ad6327c3c882f91aaa1d4448284351072080418e83610c9a163c002823b01b60064161406b9c4a01f423f8d6b087a250421a8839040201ac03e847f07a20be4106406b9b861f54053400f801e23d4473800b148601f4491877b0cce013c09081c1132618e432a86c30222041435580d8801f002c5218a3d077e01f406783ad10c2003c09081c100f601ac065400f8016290c03e80071496003c6dd8de31996314c6208213095a16fc31782a507de25343bd819f149238941fb8161014220bc10088390d260be46d385b8819f002c521807d11f2199c0678121038201ec0358105013a032a067c00b148601f40038a4b11f2003c6dd8de318a63104152877b033e292471283f702c20284417820110721a4c0038a4b0016332c6298c41042612b42df862f054a0fbc4a68da70b720be2065c639009e002c521877b0cce050c08281a90196033c1768222814336ec003800b18a6310410984ad0b7e02cc31783ef199625341e38da70521003e0058a43033e01f44d280a1001e1bfc06783870189003e0078a4c840338945248e35067a077a09ec2cf027901565248513147a01e41fb83bf0f9601544e480f3037107f66d38dbb06a907ee62082a483eb31040eb82a508d107c61ad817683df171447b856a83cf086c05a821883c309a412a838883bb20bc0ee41df8b3a077a0eec59d03b9077e22e800083bb119c00041d59496291417c413d882a000202bc2550a62015a03fc07d011e01fa020ca4b008228f2000c001027a07ea0cbc8a300f905fe0bf8a3c80b7016c51e40098f2a0022057c0af1479064e2818197149901ce0398a3c8217042c51e40838106112a0c0c193030101ee03d807c827f002c09f41cb898e01f20e0c35900f906d6005898b149906be005897e834b002c41841a3835a14aa043c087087901160228320833f) (q (ReplayFast.packedGroup 6 0x1144523801f0036355403f88cd1b76292c6d3804304aa050c64f8ccd002a094c12082930cd605944c980d305320adc32487d90d7a0bf44a6868d01b2020408785b9019e38d402f80911c45016e51e840b00320954125828304e2002c03c83150fea142c02d8308810f006418580430286043c32d802b0bde020e51e8079056e066431180cd0345017e3498c531b4e020c02f80a5017d020e6f1883901b90206525830480ff28f400c8a4704aa292415d8079027e292c1df80710b6101a600c8a4b035606b42d84015947a004400a81ab02e9019e52582f880c3292c52282f880bf003c6668c9f014d010e5238a4b147a006402183bf02ba05446f182f9075a0c34185807700be28f400c871304aa1adc06f8089147d017e02f8a3d0032002c6458c5304ae1144522847f0e2635546d38d6b193e28fc5e880890eba1ea45e08ccd0a9638d43ec80a700fe0a4c4a6855b022e041202fc60114b602f4022c4910f99010e0a8866f1479006600c8a46804301a408f401994960062004c009001e378c4a081cb107236ec0228dc30042034471a87d500de046a010c6a11b7601144a081cb1b86012c41c804301fe034200cca3d017228fc2f18bd305f2019c66580b917a60f9c521800f060a000c64582110fb225340db8c9f0c920204010866d1ad636ec6f18a451aaa11fc472801900be0a1c314867d01fa018202fca3d0172290c18280031916332c5e983e7042206dc522847f1b7635ac3ec894d1aaa239400c8c9f0c92020401081cf021e0efc02f87e70c9603c41d3405f9ad635544728a43001e36ec6f18ccb002e022c33e87d300be1a4c6d385b8810303b4010c0b917a60f9c521800f060a000c64582111ad6327c08a8de31996008471a80811492388c17c8a451aaa11fc149857b010602e451f82f9148a02045248a3d10b615dc03c8a43077e1614360810b0a6a03ac3e54083810e1f64324894d01062394143874f0cfa0272041cd6b148a11fc2bd8dbb1486003c6f184bb1b4e0a444178082813b1d440254087947a2f041014083948a11fc521800f1bc6332c01480830e7219f2041ca4508fe290c0078de3199616e401486930cfa20e43df808281030be451e80211c6a02e45e983e7147e290c00783050006322c10880791b760efc64f81151bc6332c5228d5508fe0a4c04080b9147e290c00783051ad6291423f8c9f17a60f9c08a8ccb1aaa0a4c2bd80210006322c1088dbb1bc6166c62081f90fb225344728019010e04d4045810b002d021e05c83050006322c5e980210b3631040fc8ccb024a26dc234408198a608d411f87d90c92253404e8a3d199602e45e983e70006322c1088a43046a1f644a6866700f20efc51f8c9f0eaa15dc42d85850d8214d4075808104c6121c0b580b6810335ac23f83e7022a332c149857b1b76239400c84ad148608d462980031916003c6f1808102f607ec0858086813b027425d8da70051021e0438016821728f442d85770126023c03c86670b0a1b04015853504d203ac085413597a607e40018c8b199626dc2344125947a35ac522847f193e02e45e983e7022a332c6aa82930af636ec0018c8b042231040fc87d9129a239400c8e3500f2290c00783bf147e378c04580171326369c0148dcf1ba212ec1c6803e8043290c1828020820b0834082411b80b21f9c0a18dcf1ba212ec45488b112da19140a78a1f12c9043e51e83bf0e5e0f62078c1430b7a278407880d5913622640ae872e813b28f42108ccb0cfa11a43b6897d1882098c37d40218296050c3c886ef0c9a01bc06a80210b1602740d48153033e04d40c181c7108a05b42f34021934a01bc3c880210a5a291417c40c591ee171409380c501d3162405140b9947a290c52383bf024e01e451e88f70b8a1e4c0a5858d028a02ce0f0856a8113051431240838e0a077a039c513132e055c52440618116005a027c3691489003e0078a490319012e027808303b901064f98a3c807328f428980790b22009409281c4801f28f4074866702b228fc52385130272292c0a8800f0082050c0a58791005e05fc0b483f711d60efc299865b009628f40a883bf11d6144c03c8a4b100201cc012803905ae23041eb84b303ee050425283b2809700e45224041947a199c0ac8a3f0272292c011815b003b28f4523812b03e227ca007ca3d148e144c03c800f008202e2007ca3d1496291c08783f70236098c00781511b7603a42568c5302b22f4c21080b3003a144c03c8da702721f640a1812d0f2205fc0ec887501ea1cd40df8737148a355409b804b00be15bc34682910716054409c817f1b76199c46e80610d1602240164159947a04e43338311148e0efc03c85e90f2e16340f74125843627a2074ca3d1496008c3c88a3d024a28fc09c80e90296292c0c68a49030a157c43881ad02b1049651e814b028604e452585e90f2604940a888ed0fc6004c074830d061626e2042c01f0036292415c821c80c3052c042806105c206ba0e9ca3d02721ec20e5c43b081e022414041059b4e01144a082810ab20aac08241c181960b420a2c0cb0289009e06580268013032c004415f8196057a0adc0cb02b5050e06581428223032c0884029819600a2092c0cb024906f606581bc8253032c0948a4c81bb032c06e40bf819602fa09dc0cb027506ee065839c836b032c1b941af8196) (ReplayFast.packedGroup 6 0x4ea014c1470502003c0068035148a165c3cb858d11ee18fc00b8121013e03b200ac00d147a00ac3cb858d148e01e41df803711ee005452482f9148a04842e280ed10e602ca00ac0350086001401f8e35148e04ac18580411996011c620821313b618bc506894d054606dc6d38029000a291c0958014805301ac01482f8807f1d74015ca3d000a291c51f812b061601046658047188212b40158bc1020d00ae0218a3d000a003401a802b148e28fc095830b0082332c5e983e70422011c62089db141a253415181b7077e369c01b82f9005238d43f381c10f22009c0248006805300ec01a800f1aaa1d44522847f0d4236ec014803f1c4a1194025403f801a28f46e78dd103fe01e41df8993021600fc25d402b808628f4002800d006a00ec0078a471b4e28fc5e9804702560c2c0208ccb07ce084462089db141a25346dd804f005638d47118a49054606dc1df80510d42016c17c8a451aaa11fc08587510f66012a02dc035001e025404784bb052220bc349883911fa04f43d18171015e00a2028c005147a28fc0238a4702560c2c0208ccb188212b45e08106809f00d42dc82f8805728f40068a47077e00dc3f381c10056009c024c5bd01a9011e0028a47100e001409585b0804f00343c88143000e193406b8316802b0dd4002400d947a00140218a43199a003452587e310da009a006ca4b008600d4002803b147a000c0078a4700f20efc52181a1033a095466687e310da00543d8886509ba059415b82f9147e2f4428b828504f6003406985b1060614ac5228d550b1a04bc0db85c903d21d44350804709a602d40f18e350f1a388c20b81bc808f001451e80350f620daa021cc8b000700d4001403b9ad600d65258304804f1ec45e8817a8043163407681270145007e52180e70bca066a009c87f0009001e51e80050056004c5238007006a00ec28980271486292c0a58143061a007c09585b1078203dc01082210c9a170c390403b947a061c0bb40359496000c1824031947a062400240078016001451e80131486292c5238143006205bc0ae830d00560efc0bb883507e2291402e80770be6194c51e80050a260efc52580350212008c51f8007003d00d6397823f05fa1f5a018ca3d000a004c0158405148e0efc521814b0286010c002814d0026290c01d80490056291c5258143006228fc3f3812b006a193433389a5067e18f4054896480870584096855f034e010c06581d0808701e42da84f306820aec13487ed0162009408c8888806b001408485b080630534060402b80322922011c0050f81007e0628a3e8033269432680590026290c0a1878500de16da009c005147a06840a180130cd621942e5814b0eca07b4523807903260692009c005147a292c00987e30b59004e51e8005147e015c523400f9bc6002e0028a3d001e290c12a800b00fa074c094400b948e054451e8005001e290c00581a104aa004c52484dd03da1ec451f814309d606d4029806d02ce02642c38216802728f4002800f1486002c03c81a104aa078c0f68005147a003c521825503421372008c83900f5003651e800504aa002c0d083e104f609b406d8511105900160028a3f0246001451f814311ee1714021800d13460bb400886410086001451f85c5028623dc17681270f3e004c44584d30b06162404c8102802700643008a46802328f400c8005147e1e7c0a180e309be1ee4432866b0c79003600c8005147e1e7c02181430296043447b812700261d9c2f288730202065a002ca4b05f200ac5248a3d148a048401180191496007c0028043001609540a18a4700f20c2c14c871300c2011c00881cd080a016c006805109ba1d9c099402b947a006400580050046095408c802b147a061c0bb402b8e26076c523402394960c3200fca47147a292c00c800f0056008c12a84dd050a0194522801f000a079403c83bf0a26292407684711002048404c809700bd00ae51e8065148a006452581430086007c20281b10266008c23888bd100200c401a8255148e144c14c8a49005606540274061907a01840cc4065947a003c032806703622192033ca3d14960064032801f148e144428583cd00f210140218255028605242068521048901965238a4b00320594032871305e9019651e8019001e095426e83cd00ca006417380bb083d01965258163059501860d581630c21017e51e8a4505ae1d4c34280930b0a2054240401f947a292c00c800504aa002c5238079008e06b40d585b0801b28f45258019061609540d8814b003e1374006805a80a328f400c82550e26070c25080ed035100ae0768993062606a200fca3d0362052c0ba4005947a00141618a470c020062002c061003e00645258005035606b42d840058032292c523802b00be28f400c802b04fe0a0c1388a4b148e0efc002800b00f2010c12a8143029605fc0af818b14921014206806503b6078c15d873d047e047439b87bd08220edc028405f802a180405d84910b61016e5258a470616020a015ca3d0032292c52383bf0086095426e824b02fe05940b1830b1492066415d8070803f28f400d865f00ce0184525801904aa01a41c18a3d00fe00145258a4700320954077801f001e052c3a687670eca016c0218019028605540b1802b021e196a02dc24b010e073c02d802b08e2025a00fca3d0032002c6458c5304ae))) (q (ReplayFast.packedGroup 5 0x72c0fe80070006003c51e800d0076369c4a081cb01f607f441c83e5148e01e40a58a4b002a00bc00983bf005205741bd830f085e388c0044007802e1f9c003802701a9006651e8003001a052c5238079149600543c8802f002600140068a4b002a199c0558a3d148e01e41df84f313b60e3c3704001801a052c0a18a4b148e000471a8015032500065258015001600140068003008600d401d800f147a36ec2028143148e144c52481bb1c461444008814b077e292c6d38191132e00a40ab805302ba00642f1828b076a015c00d8bd307ce08445e08075030228340db8941064225340e58dc301f620e40fe83e5000200ac0ef87d51052032200dc00d029617940d94019801a03a451f4011806a010c0018a47002200f40068a4b0032072400a80ed033500660068a3d000600145238a4b003204ac01b8c41029601e41df8057107a0054076802f0052007c0ae80b10736314c09884c3009a0b0c1ed8022802329240188c410426084402089db141a06dc1c881370021001e002870f0b7a001a008c03b006a003c7128da701f607f441786a1149636ec524801d0072006c042865f028e022c008401d947a000c0028a4b003a291c289807902321fb401f4039801a28f400280031496291c0a583bf002a00bc01c40418006003451e8a4914960fdc51f8a470062144c0a58079077e00540dc802f0b4e0f2c01280b100262304309811d023212cc197890d01e500fe006814b002a208a01eca4b05f22914090800d01da028201bca3d001a291c03c83bf04c600dc0028a4b100e291c09585b0806f02b401e8a45024203b40504019801a28f402c87e70296050c52383bf149600540138019101616f4397809a805700ec01a800f12820c840e5883901ca0342014c00d0286052c0da4015800a28f4001800d002a00ac2c68797148e01e401b88f705f22914185830d07e2011c01a800d001e010c0158015007e0be45228dbb08fe2f441f38211043e00a43d48a0d1aaa15bc6d387670082332c0a3894d1b8616e408b826f002e0082023c1e109ae17242e0841f0b62073c483813b14910106021800d0ece332c015801517a200a4523817b0042015201fc035005618fc0ea40298cd228f40018005001a00d40158797002a163452383bf148a165c0148031149223dc090809f100e023407086a705fa16c4383867710ce16ec30984d28053010c01a803b147a0014522847f002a2f441f38211043e1f8c6658d55052615ec0158da70f1628344a685b903fa00a40068003000a28f401587970fc62f04665801517a20a545f38be507be03e430c80071b76003c006862508321784349801701da) (q (ReplayFast.packedGroup 3 0x7f4016400b800a28f45258a49003229245258015000a0034525800b1126008451f400b801628f40148a47077e292c0ae83ad00f2005c0068005000628f40c8814b0286291c00f818f00c605f40398886802f28fc07a87cb02e6314c06180c7002d006662080150012314c3f18010802f00140988178802300340148791029601dc0c885fd099626dc0768872801331041524007947a291c03c803307a50006021800100320e440088005147a291c03c8a4b0616001c0d081a503da07cc02285ca800f28f40068043006a00ec0078a4700f2052c525894102860efc6d3803f02221b843bc8441042228340db894d01f6) (ReplayFast.packedGroup 2 0x11996000c0068a3f00420102001c005147a292c523830b025627ca000c4ad0006001451e8043001a00d4007814b148e01e41df8a4b1b4e00040058513006231041098015005e084400980090232044c62987e313b628340db89b7004a001c4a68a451b7616e431f80110cbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400009080000080a0001000000004000080084008000020000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400009080000080a0001000000004000080084008000020000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400009080000080a0001000000004000080084008000020000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 75, 86, 91, 103, 122, 156, 173, 175, 183, 207, 212, 215, 234] 0x400009080000080a0001000000004000080084008000020000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
