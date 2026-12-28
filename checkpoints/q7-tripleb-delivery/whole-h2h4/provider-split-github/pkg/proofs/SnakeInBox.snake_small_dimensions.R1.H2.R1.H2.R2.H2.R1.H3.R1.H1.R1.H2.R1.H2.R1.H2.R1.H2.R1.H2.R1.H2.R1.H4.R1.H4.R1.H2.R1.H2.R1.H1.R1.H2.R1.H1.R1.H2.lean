import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1776e75cc)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xbe16c2781f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e63ac738e3)) (.fork (leaf 0x16224446889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437869) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x1622b454831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bd)) (leaf 0x17a2d45689d)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x111195) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b63346588b)) (.fork (leaf 0x1da1b43584d) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1857032aa)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3a472865)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x1e61ec39863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c629451883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x2022043c871) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x202304588a1)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722844c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1151df)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x720dc1a833)) (.fork (leaf 0x1722dc5a899) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e6f52a6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1021842e821) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16625449883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21a432829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1c22844e891) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ca1d432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x110197) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d432835) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc4782f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x10f1cb)) (.fork (leaf 0x1da1b43284d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1161a5) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xea1941a825)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2744c895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xe21b43584d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x19222424809)) (.fork (leaf 0x10f1b3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43a869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ce394718c3)) (.fork (leaf 0x11018f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba15426845)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17aeee2a4)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1be17c2781f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021c428831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e899) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5602c)) (.fork (leaf 0x1161b1) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1da1c43684d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da394668ad)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23746689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1422741081d)) (.fork (leaf 0x16e2cc4b837) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1887092ac)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2744a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61cc31833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1141f5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f636c6985b)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x108177) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x123816))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4688b1)) (.fork (leaf 0x15229c52889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x11718d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc54839) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x181efc2a8)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16626c49883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1181c5)) (.fork (leaf 0xde1b43582b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d638c6586b)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x118a2f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da334658c5)) (.fork (leaf 0x10716d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b5)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xca18c22825) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1aa324628c3)) (.fork (leaf 0xee19c23827) (leaf 0x11b806))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17a2744a81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107151) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc54831) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344668c9)) (.fork (leaf 0x10716f) (leaf 0x124818))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d6394718a3)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10c15d) (leaf 0xa213c2684b)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1528f4)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d639c718a3)) (.fork (leaf 0x16228448889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234466851)) (.fork (leaf 0x1021c437831) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219c32829) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x1e22c456891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x63e)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1a432825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c71867)) (.fork (leaf 0x1ae2644b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d63346584b)) (.fork (leaf 0xe21b43282d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea1541a815)) (.fork (leaf 0x1ea2d452835) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(finish h)⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15687c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619431843) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe618c29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1da2b45582d) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18e31461883)) (.fork (leaf 0xee1a433847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x105177) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3346288d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023846f8d1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722dc5a839) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1548f8)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da39471865)) (.fork (leaf 0x13625c49883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc31853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x10e1c5)) (.fork (leaf 0x1d21a432849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e821) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021f43685d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1942a835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346588d)) (.fork (leaf 0x1da1b42682d) (leaf 0xce595242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b435865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746d89d)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1722d459895) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4578a9) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11718f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xea1942a845)) (.fork (leaf 0x1722d454839) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1538f6)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1021842f851) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x12e25449883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1181d1)) (.fork (leaf 0xee1d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21c434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1422744c821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x6604c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de39c638a7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfa1b43282d) (leaf 0x121812))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3945686d)) (.fork (leaf 0x10f1a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xda19416825)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15787e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da39462865)) (.fork (leaf 0x1aa25449815) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c61853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2c45688d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1322240c809)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x110a1f)) (.fork (leaf 0x1822c4578ad) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63d479873)) (.fork (leaf 0x1722a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1d639c728e3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1558fa)) (leaf 0x1762cc5583b)) (.fork (leaf 0xce19431823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3a472865)) (.fork (leaf 0x1a62cc49883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14e29451883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc3384f) (leaf 0x122894))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2b9)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10e195) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d439855) (leaf 0x128820))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233464851)) (.fork (leaf 0x10a16f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x152874)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e234466891)) (.fork (leaf 0x1021c437851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1822c456891) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2bf)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xda1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c718c7)) (.fork (leaf 0x16e2644b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x185703604)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd619431823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239462865)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2c4568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15629c51883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc34867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c69897)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x116a2b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x154878)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10218428821) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da394718c5)) (.fork (leaf 0x1a625449883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d21e434865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14227448821) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021f43d86d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x6b056)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d42a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1131ed)) (.fork (leaf 0x1171a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2b45282d) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1141b3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c634c61883)) (.fork (leaf 0xee1bc33847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e434839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622bc56831) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ce394718a3)) (.fork (leaf 0x11518f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xda19426845)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x153876)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x10aa13) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1121d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a433829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c22844e899) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646a899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3946686d)) (.fork (leaf 0x10e1a5) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2dc4b837) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1181f5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f636c6585b)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19631c61883)) (.fork (leaf 0xde19c31827) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b875) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0x123896))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e2444788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45b899) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15587a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1cc31853) (leaf 0x12689c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10e1a1) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023045f8b1)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc3584f) (leaf 0x122814))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b7)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca19431845) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea35469895)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc52895) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x108a0f) (leaf 0x124898))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d639471863)) (.fork (leaf 0x16224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xba16c2684b)) (.fork (leaf 0x1101b9) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2781f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d639c71863)) (.fork (leaf 0x1a228448889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436869) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xd219422825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea35462895)) (.fork (leaf 0xea1cc32835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x112a23)) (.fork (leaf 0x1622bc5388f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1568fc)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16a2744a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x10e1f5)) (.fork (leaf 0x1622b45288d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1662ac51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6989b)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c63897)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x10e18d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45b899) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1816fb2a8)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ca38c52865)) (.fork (leaf 0x16625c49883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0x1d21a432829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844e821) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f63746d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba334658c5)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b3)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2744a815) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d236464889)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a29451825) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x17a2d459895) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1101e9)) (.fork (leaf 0x13a2544681d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x2023fc70881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x10616f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1d6394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10815d) (leaf 0xde19c27847)) (.fork (leaf 0x1722d44c839) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17def42a6)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1021842e851) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13625449883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1822844e891) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x6704e)) (.fork (leaf 0x16e2d459893) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1b432825) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10d197) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45788f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x10d1cb)) (.fork (leaf 0xda1942682d) (leaf 0x121892))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1131a5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1578fe)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619c31823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39462865)) (.fork (leaf 0x16a2744c895) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0xe21b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x10d1b3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce19c31847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62744d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b839) (leaf 0x12b826))) (.fork (.fork (leaf 0xc214426849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc56891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d22a453889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e639c728e3)) (.fork (leaf 0x10d18f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b839) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x184f022aa)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac32863) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61b43582b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d632c5586b)) (.fork (leaf 0x16629451883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1101df)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bb)) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b434865) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10f195) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x120810))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2cc52835) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234466891)) (.fork (leaf 0x1021c43786d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6394718a3)) (.fork (leaf 0x14224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ac52843a186f2253c1cfc97d04350e763428b8687372e2c2af80a304450e663708a0b0d550e5e3b38c310ec10e5607780f104310e4e5918b130a690e4659a8b92871b298451c43859222245410b4383971608ac5ea822686f32e444a581bd129d0dde1c2838304290db61aa835b04310da681a9044855b0ab47394365855a39c21b1c2ad1cdd0d861568e6c86bf0ab4735425f84be36221a2c25f1b0d0d0e12f8d848683097c6c1433b84be360213dc27b1af50ce613d8d78865709ec6bb431984f635d218ac27b1ae509fe13f8d5c862709fc6ad42ff84fe356217ac27f1aad0bce13f8d5485e3002c6a6428d851a340a177c28d1a010bb61468cfe85d70a3467e427584ea338a140c28119a50ba61408cd085070a0c66242718506330a133ccb504ce09c465342e784ce328a172cb8111250b8e5c086c885c32e1432642dd970218ea16dcb850bd90b565c085e285a72e0c16e40a79706029a168c2d1111e2e52160cb130c6a1f1a15fc91317250aee1ed83c885731b6c3b242b78ed61aec3a042b580de0852159c2370c56247430f42b19d0a3a1c157c8a317250ab673380011cd10aae5c5829f0dca1f42018c0e3006203a2154ca0d141e085a152cb6115410a4e196803f06690a465c4874118321cfa144ccdb19ba026631b8099172109fe6a882391aa509ee6b786e71ae109ce6c58d8d04d71c1c5c4425f9afa08f46bf42559a7e34f468c8bc91a35002e0058d2f1a75002e1488293051a34141458cf70512339c1408cd904fe097c135827304f609540059043208231a2005c00b18ed095612a8c8484f709ec647427384e63272135c26b1959097e12f8cbc84ff09fc66542939a0e345a148c28d051609d46958d2d1a32346c6838d131a0633d46718cdb17863372133c2671922087c649426784ce3252146ccf9047633ea145c2750512339213ac28b051a09d41388267196e32e46588ca5194e328464a812719250a361418cc685170a0466a428985120a0c13f8cc885130a0466b4283997e000c6604281999a08dc667427f84be09d465d425f84d6097c655426b84e609ac64d427384f609cc646427b84f609fc820903f18cd09fe0058c7484f70954641427584be09c4654425f84d6097c64c426b84e609ac645427384e609d481f903d18c909d60058c7284e70954640427184be099c64b425f84d6097c644426b84d609c481e903b18c509c60058c7084d7095463f426784be321c133826b207240dc62f426b801631b2133c25518f5097e12f8267207640e46304267801631ba12fcc7d04ab2e0c63c400b96fe31aa004c009182e002a129c009182a002a125c0091826002a122c0091822002a120c009180e002a003c00917de002a002c0051762001a11ec005175e001a11dc005175a001a001c0051756001a000c0011752000a11cc001174e000a11bc001174a000a10fc0011746000a10dcb8517022e7210ccb8316fe2e6a10bcb81170a2e6210acb7f17062e5a108c00b16fa0022107c00b16f60022105c00b16f20022104c00b16ee0022103cb71001507e65a5800a83c32d2400541cd93ce002a0e1c8b7000d070645a8006837f22c400341bd915e001a0ddc8ad000d06e64558006836f22a400341b5914e001a0d9c8a5000d06c64388002835f21bc00141ab90d6000a0d4c8670005069e430800a834b217400541a390b6002a0cfc6fb000d066e37c800683331bdc00341978dea001a0c9c6f3000d06463788006831f1bbc003418d8dda001a0c5c6eb000d06263528002830f199400341858cc6001a0c1c661000d060632e800682ff196c003417d8cb2001a0bdc657000d05a632a800682cf194c00341658c3a000a0b1c61b0005058630c800282bf185c001415d8c2a000a0adc61100050566304800682af181c00341538c0a001a0a8c603000d053e3008006829b17fc003414b8bfa001a0a4c5fb000d051e2fc8006828b17dc00341438b8e000a0a0c5c3000504d62e08002825316fc00141278b76000a091c0070b720012090c0070b6e001208ec0070b6a001208dc0070b66001208ac0070b620012088c0070b5e0012087c0030b5a0002086c0030b560002085c0030b520002084c0030b4e0002083c0030b4a000207fc0030b46000207ec59b0011034e2cc800881a315bc00440cf8ada0022066c56b001103262818008818b140400440bf89fe002205ec40f001102ee206800881730bcc00240b785e2001205ac2ef000902ce174800481630b9c00240af85ca0012056c2e3000902a61708004813b0ae4000409b856e000204bc2b300110216155800880ff054c002407d82a2001203dc14d000901e60a5800480eb05240024073828e0012038c145000901be088800080db042c000406b817e0012034c0bb0009019e05c800480cb02dc0024063816a0012026c0b10009012e0578004809302b4002404780fe0002021c073000901060388004807f01bc002403b80d6001201cc069000900d6033800480630194002402f80c60012016c031000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b6c27e446388c62e52342c4230429161600485850b3d1a0e3b582b88bc30e5c2f0876f043519e656d86779552313455046158c2a32ca176c2ed1a6d182630490088ccf182480342898512337a301c60319d9199656a8aa88cc707fc5e8820289bb13a426e8b9e8cc33f9456e8fe68cbf2e5418d836d062e049422a807f0401197676d835d1db9196e70887e51c251966797897f1e61195e19680b3065d195600282188ca7393414f8e4a8c9b387c7108e111c2638145f58dfc8c971f3c5c544e789ce2e3a320c3350c7b2ed4198463b875214e231cc58b04c518de5ca8b13162a2e4416684568c5f0f345fd83c68c5b2e3c17c84010bad18765ca82cd0aaa115a241c97b12ee2e8206ecb950592120c22d40d9970e03745da80d88c371c2c38882168bcf2dac2f3461983ce079410a46178dca1d722e4c12b0b350d361a68b8e85e31c7c390821685172e5420f84b708ad09fe10f85c884f71c6c38a8216825704ac5c4427597161b743ef87d284bf247448c82168017185c30c825f04f60a046b6827f0016341c13a8d0f05e20954691400b85e209541458d271a72002c6a7461984e6365a30bcda91b310c4e1398d9485030c4c30b82ed1a720a041458d288c2f352c1768d2f1a6d0bb61408d251a0e0a0e1338d0a8503099c13a8d1084cf0bb430b861905020a0c30a82668c330a2467046178c0633ba30accaf00c232c2309ce59000e396a308ce93000a3a52307cb8f1d420c3c75144059ece10147b4460d971218345ca8fdb159a3f72306cfdb09a23f72304d0050a96400a177d02504a6409a146d02d001240ba145c2751a2a0a34301828b19e509d61778609051209d2304c60319e10a2666d8289170e025466e422384462e2a303cb95082e103a302cb8b0dca214c3eb42499c220924709460399d2029467546019a7a34fc2ffc6930d1a086a223cb8b0dca214c22345fd8b9e19f22fdc23b043117e62ea87428bef1b6c3b14583970e0f941ed8583076d12367dd848d1f7917d655c8aa68be71b9c05287cd044517b655b8aa68bd30fc410b45e5972a28ec6238a3c8bc725245c845e18eba062c3b0422b84562e2a2efc06b00ce07f22ebcb8f06da086402a84428ba327dc4fc82168b8f1cf45c445c580b60d1a2e1c401079507260e381c9042902de19a8293172a117c22b80b700f60862258c4b109762e7a2e0c683170d16fe06c8837171116f61ca8219007a037a2ddc1db02ee163c14b82568b73072404045b78906121410c4431886610c410a45b591fa241c10d45b39722253c62389508b630db419745af84b2098c5f6882a8b5b252c5c845ab946e2e52234cb9312e611a44b445a9845e08a22d3c223044e01cc2d2c2310431168e3478691174116865318a5f14ba298410d86890d162e822cecfbb14ca3ef22cdc1fd177e08022cccb9106f2252c16882e480c301845c745758d2a1a5c5d0448b8c5219f20c1ca6714d62e820b4cb870306122c0b381690cf500a601d8025005215d4075459592da2e4a2c9ca051406085a2c1c63117210d2e1a58b8e8aff37146ed45799c2208d4709457588022e3a2b9c953172115c620f846083072e1c0c181810cf515be2498b9e8adb1c242b5c6b50d55159e7f782451fe10f7641b884b07ba2f9c12c446982fa11a22b2c295093113b67dd8fbd14e229cc10d40298052009401d84ed0aa5122641b84888ac3086c44189528aa72f1c07340a7879630041e3403f8e0a2a9a014c0a509da00fc00e801900520094008800d014d153e77f8f148a1b3dd41208f7688eb403c28640a788ea029a29ec29b01cd14a61cf896c8a4b1f645c54521883e14ba23ac47501560b7e27d82de8a2f2e3c272834a8a27249449883c68993132480c450d8992405a285ca5f14ba2e82284c6ff0dc20fe2283c41909b1141629b8be50a59140e12d8be304ad14065c488370e1e13fe5c4873d03221cea27ec70f16c62aa225ec4bd171513de35e821a89eb1e4c35544f18a9214ca276c401171d13662af846089732cfc25c44d78e02213c26ac76d0ec9134e5538c5d1549133e3b68771174113367dd84871f791326809824b2029131e3728a4e898b30141e744bf8f521e9c10b44bd966e12e637287ce89671e943d18216893b1c3c554416382c6085a24cc1df04ad11c64df847089231c14556448b97161f6462187d08913212c0e9825888f31d7461a875e88eb0d3c22182d3855e0b4a1eec84b07b911ce5c4873b186a1ce2230c1cb08c111c64e689d717220df41e444698386086a21acb87106e10d2231c889161e28da1d0c3a1172111862a38534889324d43d2866b0c3d111e5c587a1166e1f3a221cb8f069e2fdc1a5434f869e2e3a220c24b0ae910fe2008b8e825704ac3618b94814b02945c5864b172510f65c488370e1e104a21acb87137e19c433e442b97162e4c32580a688272e242ed8abf0e75104617e82f70429103e5ca845708be01ec2418218881b25a40db896e88172e2c59c87ce87f308e43cc86b30d550fde5c5813304550fd613681d304b90fc6370875c87d708e4359870b0d550f760e2826087ab25c4624896e87831bfc1cc43bd9412282c10b43b98b1207940bb8256876f1a045c343b58852157c29643b393b2276c5d043b18ac22d145c5439f92f20e7a1d7c9b913662e821d4c387071208521d3cb2f113e) (ReplayFast.packedGroup 6 0x2e1a342c70f15722ab2217c4210d0904e609c86ee885b10bc2168214836306ac0d88a4e8c073efc30147499f323ec23a0cf991f550d867c48f5d06c11cfe79a8f468e7b3c24792473b9e123c7a39ccee11ded0ac61588eca8e6f3ad476546139d6a3b42307c6130c1d1cd670b8e2a8d9f385c718469b862a3802340cdeb1c01194e6f58e0685e70bcc6ed46119b3e36da1afcd9f1b610c6618c874b1e910c6618c87491e6d0c6618c87411e410c6618c873f1e150c66174873d1df10ba617486531dc50ba615886111d990ac615882e906320d7c73e42b185623ada174c65105d21cec72146518c6e1ce4716463786761cdc70c433b862a1cd47014315862a1a046f6431585e618dc6ee42f384e60cec6e3427384e60c546d9427385e609cc6d04033801e003410f805b082200ca27ac71313e608e437086b909e915b611c89ff0f4e15b2306cae30d9d18265718ad28be32db432844fb96da17c227ccb6b11290da65b5869a868b13ec27c426784ce0d12144c2671a660a243068d4485e7099c17983691a69159e2b386088e9f1d3c30447538ace1d4a3e7c74f0ea51f367db8fca8f8b3ee47e447c39f6e3f223e0cf911f4d1efe7c88fa48f7b3d4c1b247b99e5a3d023d7cf2b1e811e8e7968f3e8f133cac79f47879dfe3c5a3c2ced71dd91e0e76c8eee8f030d0c76042ad9c6e0ab23bfce3905591dee7078e228ef3383471147739c1e38923afcde31bed002e0058dd2868b34cc1794267868a099c68643459a123482146d01d05190ce680d828c8627407481042e7a0364082140c2811b75002e140800b1b790a0e1738da285031d7c189834506720a0c1408d6a8ebf0b9c6d3475785ce3692146d01f0519132680884c88c13400430447539ffe1822333cffd0ccd1d467fd86668acf3f642b3474f9fae159a30acfd50c291d367e986148c073f44301450d9f9e180a1b2cf6506c90d8e7b18362880b3d8428684051edd14362868f7c8e973ccc3a4cf1d0e833c1c39fcef50e7b3b7c329cec90c230ac475943439d060d0a1a0ce8106810cae73f832a8c1f39ec18c42b186be183c3088e7905623a22308c6111d2d183e3078ea4855b392415642f59c8e0bd2175ce4505d5184e72082e886bf1cec1af86131c7e194c72746138c26397239dce290e73385439bcdff0e6b37a4340cdd90c6f370c19dcdaf062b09cc6ce42f39a860a22139c60d04e60cec18a8d631a820bca139c2731b1d183669883699a123472138cca104e10bbe64f8270851b0da414682ef20550a36146903286d30da430682ef2051183614690308acf159c7f6860d1fc5159e2b38ff68c2b18547f5860d1fc118562b38ff48c07180c7f4860d1fbd180e2b38ff286cb0d942028f7286cb14347c0436386c610147b843638a1a3dfa1b0c361080a3db21b0c50d1ef50d0e1a1836105623a421b0c6111d3d0d0e3078eac86830d041a182b11d1d0d0e3088e9c8683183c755432b86560d041588e8c8683184474d432b8c1e3aa218cc31906560ac4745432b8c223a6218cc60f1d4d0ab615683190ca6395a18cc6131cc90bd61b282f50ca6395217ac6131cc50bae1b182eb0ca6394a175c6131cc10ba61b082e90ca63942174c6131cbd0b9e17383430506359c19542e784e6364a144c28906820c6417a8d64851309cc6c8427185d6180c14482e904e20b9c30a45dd8bba01145c346259eb20f947ab440988122e3a078c03b01e2010c0808b87065e0f9434045b9917e231421f83c68b4f169c5c54237846e028c2dc4113847205b409c81128c3f08dc312861e8bef1dac2fb4081846e021c040458387c6160a2fccb890ede17e22d4c237014602022d1cb110c6d15ae11c856a82672e2c09985a88b43297452f85a30b410af600082c308360af209dc23902d604ec089448b970e19a42454449846e112215bc2b717110aae14b82aa873308e41cc43c184720f02159c6730f2a0aca33fcb870cfe30841ce459784b22f6412e425387c2094c25d857d0b2d14c629a8c050a61154e2a980ea881b10345c9450994161422060c23b01811cce3eb8b8a8e5f1f4c5c5472b8faa2e2a393c7d11715001e00388628e4b1d0c5c443a5874a2e42391c00110e91c861228aea8e2b28e45ca424b84962d3a385c00511711c1e12985968cfb19f45c3467b8cf62e1a37ec67f170d1bee4a88b908df325ac5c946f792e62e4a37ac94d17210b8605282e08de7000415e46f1929e2e42305c0030c15090612089ea88af115c5ca46ef8472044a1d1c3a317210eb61d68b90882b090420a43ab87562e42376c23d0df91bae11b808081ab03545c340d781ae2e1a06dc0db170d1ba610f803288bf117c5ca445588aa2e5222dc45b1729116622c8b9488bb11745ca4155847a055203bc00300ed1aae11c86aa844b08945c54227844e2e2a114c22917150d261a48b8e8da728f45ca46d18e7e2e22366c74117111b2e39d8b888d9328fc5ca46c784a62dba1a8c351171d1b161a38b8e8d8725bc5c946b192d22e4a004c00916e91aa651a8b9487ab0f545c9459f846e187a17fc0090b3d0bb65c48705157e1cfa141c2ff05da351c12a8d491a5e34cc68f8d0705050bb669782ec8d4f0714352c29704c51a8e184831104291a865c388330c6a0eda34fc3e9136e0f2a34ec2a100b2038a348cdbf0ee63702344c4b709a2))) (q (ReplayFast.packedGroup 6 0x2e42346c0f70d1a2e1a395c72b185e1cba4c2c29701d1260e33586270f1e25924c0cadb04f62a82403c385100d0c3e1878b8e92e72e242ed884b0d9501960fd8065040125c65c58dfb0cb6381470d48db9712176c46d496f9f8a1d32453cb13114d25b64538b9092d70aa446387228b4b08bc2d249698ed61b643b247a58abe072c29844b989722e2a205cb8b0c921e9420549239246249c10b4965924e19242cf496182f20034182803712c1181e01b832c85972e542aa82cb0c0d195e06380cb0cae0e52326ce210c9a37ec702496393de1d2c52b49618dd20852381c7030b9e09fa186c267061a086a2b7cfbb1f7a12342b74929877a24a249fc93f088116c625b85b09277125410c8a71127525764818fa092b718c410d49598cea19cc10b4953814a16524a8c7a1129f2ce458244e789ce138459a8a588c7b2e5425b82fb06da18f405b494d80be145a38ac7151729252e52c8c3114a5026641986350cf9025604a809892930d2c1a784e7055e293a4a3c79716262c1238ac71518561b224a1c7a1166e2c1249fc97f172516c617d85b0927b047c0fd493b8006086a49cc0a5088d24de5ca82cd016d0b7e4508722844b2e2c1148bc704490b4e16f82d2926b047c22b492f95b6124645f8490925b227c2ca4435970e176c21a492b93de24a659a8b04822f045c09686ee835f039c02580e282c7050c0d78162923f0f7c1c083cc81af035403180d6895f12bc3fe491d859a12dc196407983f601e40ff490d858e0cd2079c0f301ea2e7a098c11702621bba485cb890d822ae436545218a8a148230ecb95096e187235bc6b50d6e2e542a3828a83db07bc0f684569173151c29c48a5853e214c114481f97222c4c16847bd9722229437a46618cc2207a3a7c6610e9d189631287bc86c322e431283608c071984301450d8cc21432202c62508091d5e17787568c1f2174307432b90ba0caa31bc2ef04e218dc718434190ba0d023c0c85d0f010a0e177828285030bbc14042b184e20bbc42e82b08d370bbc138869a86770bbc138833a85d309c4177885d05d23bda328c2ef04e21942484c27105de18dc71542f385de09c4179425585de09c412a431585de09c418a8e068ebf002c3af47cf8cc21f3a2b3c6610acd1d4e33087528c2b198430a474d8cc21d323e0c8b90f811efe45c87be86c718941b143658c4a3d541b2490791723e32481c8b91f1d2406334866d042d23fe09e86ee91fb05ac0b7821491f72e5410c85b70592116247cc17702f2085247bc5791c3d23c65c485f90baa1dbc47848f580b60852479cb890e4a23c661585c691df2e1c1f1803701a9229e4dd88a691db00dc3f148eb9c22091c70948e786b600f419948e58c8e1652471cb8b166e1b9439948db90821b2a46cc29704b909ce13882ef04e61a442bf48d7865e23561ab8359173d234e1b682d706a1232e5c78ee90cb92316772865c9177151c0e9859a8b2f09b42c58596916b2adc555400b85de366445a800a91733e0c5038f8485df357c0958d6084e32e2413885dd05dd22de1f78b86916b0a0c1404805900a2e42459c4e1095916d62da844280a7014c01486e882e705c40b98aa291632cdc5008b04915f34fc07b8d3c9123224452b48ad97121dbc176c70505d922ae10b85930dc60faa0dec1bd03661bda454cb89042e186c359884c85a32e4416888a78c6a16b2452cc210ae5014601480510dd1124655f8490914705c444dc29b0a052266565889589a22e52379c2c50de5224e5c48705111d1bce16c86f287df0fbc4e98b9082af02e41dd821882a3055c0a8867a912306e452745398abe14e2447cb890ed61aec15b8c1d0e49216e14a885a911b1dac10d488b9f8a3f1c2668fa91f5d0a2643c872284cf38443f48e1284ab099c12a8288910b3b9443fceb91d9d0b0642082c090f71b6c52b819b0ec921de7ce8fae90eb227c10d4873957e2e2241ec83d0da121c617383388293185c372814890df379c6f7452597161b643b281990a4921b65c586d90e6606643b2486b82f6086a434c5470a71219630d8864861b38443f68e12831b1cac0c6864a860f0a3c14e881484f309e45c48abf056d077618683070429076e0ed81dd0429073e0e781d104292056240881490cf09dc1348b9e90cb1ab435548638dca2b6c30b814982921d923f9cb8b0fbe1fca430c6ab042d217e14d80e282b33c9c79d414b82b2052c3b3485d9cea0b3c73b485b82e2095a24cc297093121661ef83c8909b1b2c0a786cc908f2acc55e8ba085db0bb441ecc290b8d20e656d8616905f3ecc7e2482788020f1a40fc7cf0e9a13243a882e708ea0ce240ac47f173d20463f0821a901b0c34183861890172afc3828adb15490f361e68bfd07911bfe37f8703042d20266f78e04900f18ac2cf45cd8b9a09fa0cfc19f031e1cca2b0cb9107420e7c3198560900b0e7c10d88830df520060e987ff8a9214ba3fec4db09591fee5c389cd0bb61fe65c38635108219f23fbc8370fd51fd614b80e2859f0b441678b908fe71b7439947ef90621fae380882a8e2f1c5c38982168fcf2e1c2d0874b0baa19fa3f2c70d0e12085a20ec5d304fd106e20e841b04291f8e1978bf306651f7637386e304491f66384856a8faf1afc10d47d593e227cc10b47d390621c3c41547d1842a0724089474b94c2298c10d40998132) (q (ReplayFast.packedGroup 6 0xb842ca460995a218243d94b6987160f1a5adcb8f09ca0bec3624987926224944898987079d044e08f8112968b2e3c272830b0d8908ae2d2822a95df341c5a241bf9be2381457741b3836606fc4a54b53921e2e4a5a7c84b1da505962a2841f0a422fa429b415f82ca057c2ca4b4d9046389a5a5c8bd1186085a299cc0b0a652d263c98795042d178e5c885e318a61bd25a3c12503f92d16697825496872e2c3728adb112129ae5c889b70ae5092e535894b036e092a599caa9189e2a9a598cadb13da2a9a596c8c70d09204e14f88130a05235e2c588d6827710b409d4b2b8e3e1aaa594ca551892295a593c2971716191c4be82ab164b06042d94b2382da05d41d443d987f60f641e54b1588521e921d6c2cf059a0eb206ecb95059203745e8845e92070f5c4814b0d85d6386c7174b0983a6162c12c4b0193a63e72453c6e514b50eb64538b9080cf0e9403383ac86c32e4431a8b0085d70d84175427186c209c2307c3610c1d0bd61b082f48eff0d843bf42ad86c20ab2158c36105610ba61b082e896072cdc51c4b0197222c4c2d64af9885e12dc256405980b21ba257bc1d304da09624a7c925129d27e65c389cd0bb619f242fc05f10bd1ae64fc86b895eb2e54092848508b92bc632c8f1a90df387c326865b10dd033606780cd08b921b65c98b3f0c920302292cb8b0a4a30944364aef8af2386a4dec84d137a1b322a1c5430e0d2bae5278c5714a12ba65c9897d02ce1b0a573cfc11f8616747ca874090b33eec7de8a7310b12b96587892a95c7046c090880492b7256c5c84a758ed62e443b78a7511192b863b6877107652b76002821a8447023406f407397160a5c113807304452b5e5c9839f146a191c1ea4963972a0a2c25b8848840308bc1004957840207f414380950cf9212603d845e8a172e2459a823d17222c3c4f78963050e2104424883f00f2142c04a89571295258e4788a7512c5255e4ab85b295ab18c451a495b92b60e8251bcb9112f228da4b1c9630e961b6c43a8a5895a71d2c44f8a58959f1dac36849c581422712565cb6512852b16119822d173d2b0600b801107510136050804c95771e645824ab18dce08a254ec7051711187e322861e826f2e2c117813704492a465c7835117760d323ccc7990f36085a376c6bb0fbe1dac3764a8d971e13ac02f86c495170a7c42983f481b32e1c07780d895131b8c35548b18f2222c253ecadb09362aa231ecb950516049431e4a7989a22e5455c8b8886c338f41438e3a85030d841408a771b690a061408dcc94ef36fc6e08bdf1b59222610f859290b33eec49d8fbc8d530df442c45ab972a1b0444486a918ae16aa53ac631074129b60a9821a91832e24418890a8b9b23042e64a69917e27b456d8ab7155929965c7805f08021b1252fc9f5097e2c124e4c6290b3d03065c986b118a21be2048c2190b4a0244024c069139201240604a5d955630e45504a4d87b60b341494a498c3210943774a3f8de20f9251ec40103ba029a1e8c2f907a111e656d847894772e243b586bd0d9928e63728adb149d024e04981fa926324c45c94a37910e1ef251acb93073e086c515c89f0ded06160c2867a92070f845cf48d784da09621e8c3db07a1080e1008bc50405217670882431c250eae5c883ab178a0eb23bdc8c7119212ca3b9c77b0ee638447098e091bfa2fac6fd47c191922a8a0bfc6fd02fe19f23dfc26d03a6098a312c1df11b112c62a58b0f0f49101625888d6868718941a1436586ca0d0a195c3650f7d0bae175832a86c30a046e7434392061f0218cc9031f450bbe2028f351e9909c61b0885d04e20bbc18c4341868221741a18ec2920f0d0475f484b86823af2202c405120d0d8e7a883628e8717743a1428797120a1c4258b869293110c4a44347971e295c5298ae1055e0d1a4fdc5d113f5289e08480ff11922602403c10b100d263e086898e9157043c455493b892e24ea321c78f0c46190c2cf4a258f261acc38486aa85bb025416e42e5859e0b92308c7570c21112631486490891288e05080e893bf1e3c4ef4a1f8dce1b9411582971715287646488c7042d286e26584c3173d03260648b9e9433053410d44db89b6138c4fe4a178b1214ba50ac671141f214c3d087f6941b3d3c1b14a0b940e28042974a0982de017602e86e893fb09bc1328b9e93f7085c13d86df0f1a1ae206dcb87006e036a4fbc5db0bba0cb24f5cb890b9e242a35cc6b90d5527a6448821a931f042448888a1131d279e2c5853293cb2c7c363476782a6051c3b349e3913e218c10d453983be14e24f0c8ab042d109621284270429172e2e5827e93bf18ac4b249dd88020f4a4ebc297080203a2455c10b020e1e3445543bb8c4a1efa1b5cb8b0dce1694112436786ce0dac5cf41ff87762e4c32c8b90809b03a45dd80ec8093012402681fe81b32e1c04680d893ab3ce44e9c9071e9610124e7c5dd0661272e02f853c9393019c03581fe938f026c10a406980c601a40ff49c5804200645c582970b4d17065c383b718321702446c76f111927063878837105626fe3cf879d042d26f60cd821a87773cbc1dd8f30936734fc07d8d3c931b018c4c649a796361b1a1b5cedb06d63b724c7c5d111021c8a1b3cedd1db60d9c5c7436b86d62e3a39fc73f06c1263603481fc931719d43398592931326ec4d8498787b6) (ReplayFast.packedGroup 6 0x129c2518b8f11661b9459f86b7172a151c2978457077e04ac08f812508260ea419a888915ce293a35bc9ed0d0917262728b8e8a5b2d9c46488c710a62702012cb8b004a128c253849885272e243b785d50b8d03261d8854b0a6900965c58b53004a2d9c5c48adb17322e2c0e58b89157220dc38784a1094623c451d80c90a9614d45c983b115a903265c488370e1e2ae45c78a3b11e2138c25384a30942129424d88b3117e231c4648a991716072c5b389bb15b603244598b89106e2d245c981cb13762e245ba85490a6a14bc1d8838f000e27dc19a8293043611cc1aa85a50b9205fa064c5af04da0994137852d0192032c239848b0d6e28725ccc9ed0d0900965ca8b89106e1c3c250849b094a128c0e585470a5e115c095811f08260efc1e183a913ee0cb405b8037004a19fc07d8552972f2e2424d84a515322a1c36586cd0bba1dac198839f06ba0db411d821b0366227c5c6ca710e152b565c9839f13761ffc4ce8ad50b652e1633884988a5b2e2c2ac852d0a6a300c5ba8b92970705341db43fd87fa0f5c1e54b8191022402442cec7171e3ac432e888496ff0fbc4dd83c896fb26ec33e4b7b8c9227225bcc39f0c6216ca3dac6710f692dde1f789bb079521c62b3866710e12b964898ae4918b3b1c5c78ebb1d9e23121d6cb95110e0eb25bac7b116e728dc4ad4b71910216b25b5ce110486384a5a1c5eb042d172e17885cb042d23fe0a381530ec10ed61da88ff07511ffe1be87fe809f0abc3dd40298052013a580c1470cf51eee3dd821695cf0cf419f836d047606bc14f89e292db22044b64ad194e2086a535c903173e0cd405d83d294cf0a3c5cf4981828e086a438c4c908ea21c24aacfa91f5e2b9a3a8c75108e903261968331017a032229dc53b0ab214d2330c54b1642115a1d7cac503f90e062a58b0f08ad09c61c08d07075e09c2139c3af1a0e09ca2f1c5e30cc11ce61c087388c6f341c1d786368f0f0e043c3454f8702153a158cd07075e0ac234dcd07075e1a6a19dcd07075e0cea328cd07075e1942484cd07075e2422179cd07075e0bca12acd0704a915fe1d7857e862b0ebc68383148ebf0ebc3af400b875e002c6f18df88993178c26444758bc611d24a6c3811df523de1d78de090230ebc6ef47c987023bf23d5c8330d421eac33f47bb8b261b8c52747b78b2622421c9c3930de106ee0a8839f043606ec37d404f809e1ba229bc53717d214ba3dac401078d1ece20083c68f631b6c5318b288f5b1f7c40840e5814203923d5c0cb07de0cb23cdcb3f147104be09786ee8f232d9c338882a8e370ea429742e9875e0e046838ec705d11b3e2bc8dfa8d9338746f386808d332ae43878aa28c9f08fc5cf464d940219e2306c6cf05d518265008adb155902e605c807f0431181e2ec821a8bc72e4c8058b4120190e0677883811de22e4c48b8ef287032e441c08ef28a67382c3264521929a2e3a123c401014d090e123824304310ebe6ea81d51bad0e365c58dfd1c1223da1b4c54506fa14ba171c58706fa1482125c5330a59070e22f8bd108b506de79c8b0083130f8c5b54073867a0cd2003c1b7071a01cc003415f92ba3eca039c18915b62242003c15f036606dc2f18adb11221b940af81b300e60754090811b038612dc20f869903aa01cc0af8adb112206cc37281c3083e06dc17187b70c121ed41258635170e12dc090811b02462e4c3038a35113e276c32785f113b2252c1b487b10e9629c453387ab04d215cc5c489b9075e2b84427860d000d1a665c88b93113e252c3a58a7104d1178e2f186991296227c5c946998242046c3a58a71172a12dc5b8463f81960cb2306c0f70d3118264878b9285c707543d687b10be2181a0e1c1230386070409587bb05c61eb430687b28c0f04845c9889f121e2b420afc1b702be0e345b945b187da181a0afcadb11221b940c481b300e606dc0ea81210b6229745b38b9302be227c07f86f90f561ec42f882e08b6306cc0db807315b622440c486c90c7e16c437281d50242046c30481b3036e2b6c44881890e36057a304caa116ce2d545c9815f113e03fc4a587ab0e96299c30446c995b62a9c38d815f9726227c0af87228c7f2b6c53c8aa70e0a2e222d8cadb117e2e24288cabf007d13465b384698e3219e21d6cb9514c21b22039c073172a29844a5889f172501ce03984b709a22e2456d83ac80e72d8403943ad8e0a2cca1c6cb93113e057a16ec9bb12a906e639a860e80e701cc4a5889f1725056e10c803d0b6101ce0db812102361d2c0dc8a7100e609a420f8b8915b61c14550815f16e501ce5ba8b43024206dc0dc81b30bc6056c3de807305ba18fc2f885950f922b42039cb7503661e6c0398799113a25aa134cb95059a2dda065c5dd171101ce5b08b8f02121e443cb879b16ea06dc5a181d503660484002811b024626045c9889f12961654234874b14e202942048b95083e12dc1c68b95096e107c17d858911b209a413b898501ea0e5406380cb00e615742ac8511080a117c1668a6a871b2e1c1c683ad16ef151422f4b75924a2e4a4c0c98116e72b6c50e8189112107065ca8a610e2906d60da81c112952dc62a282cd083e117a1c6cb910c6a178a0e1c38d172906de0db81c312952dbe0b5816f07512db620083ca96d710041e746f99726165462a86f88e47085c491872295a3)))) (q (q (ReplayFast.packedGroup 6 0x18f6442894c8c2f1944307460990f627a22f1c7c312ba20bc2f145f9892a125c10c45dd8ed61af436845cd8d5e1b5c5954569962622c2279c0370065139e14283f30a85129613686a6894717ac2e6449b8dc22892209cb950a8e24d21f5cb1f16322e82158c2b10e721972129cb8b10a61c6450087a104a50f9e1f3870687bb28045b18b35128d0ed639b8738871f21f416f42bf828a1d8a129cb8b0972191c0f4cb3f13c628e20b2c78d0f1e085a0aec3e3065904d64438a4081a70f2c0538a3e81930df40b240c58dc20faa05ecc2f0ec101ce44f83b4800f001c25284a3017a01cc1c587b5171d01ce25184a5000e07a405e867117262e2425384890942126c0e987ff018a01cc2708b8e80e72b6c0648631171e01cc40040c583a6128c25384a1093612945ca81c30a8e031429a80d3019e0ff44fe825314ce18e205ec4a3094a2e4c05e890f16d210045c740bd817a13845c740bd894e128c0038503053e2e24451870515b607a424c8b8b12d22e4c0e982590942126c2528617167e1b940a481350eca0e7c56b876d08122ddc05e866b133e266c4ed89d90b262ab452b8ab9057e211a05ec3cb014e0f742a58535017a164c0b0815d097102f614f8adb0c2e01843728b3f0942126c2528a3912922e3c4f180bd164e0e3c26d43dd947e29d431487b6871f033c0e142bf94de070a039c3ef139a01cc5bb425b82a619ea0f4c1e909c22e3a129cb950aa2094a0f4c1e909ca2e3a0f4cadb0946129c24d84a1000e0afc5c48a010e0a096c5c98b350c120e3c2818b630cda19a44108929070204ac2fc83c1073e24044508b03149e16545c580a5039618e40f48a1e871f2e4c59a8a01053e0a5c5c58b031072052456b88a1026a259c25984bc84b70a1c61383dd04b609645c5829f03aa1b940a48b370d0612f4471889110d5001e5c78007137612941f784a30b850d1605082188513047c37741b3852e095a012c89d0511001e0e98b89094e128c0038287106e0962003cb890e0a126c25080251726001c27985dd03660e0409584130bf22b6c25184a7094a18f45ca8125023e2c2c58381c314022cd44898b8f172e2e3c20084e30a96031428f8aed0c760e3c02d8033079615a418e8493069e0abc27341b395b6128c253849b004a18f42508a010c122cd45c48705122614641be8457068a04ac31885f904360e7c0d985728c7b28045c48705122623c4587837d16e9182657b850b038517762708b8e8ad32bcc57685af07fa27f22b1cb890bb62afc27f450b97121c1455c8a3a89e713945c741c383862e52003cb89094e128c0038287106e0962003cb8f0946129420083c709e6129c25184a1094a126c45984011726009459a8a0109c61ff45c4870512262b6c5b084910a162b6c0128b61094e128c25084a5093622cc5008b8909222cd438289130ac62e542a3845708be258c0958af70bf22e5c30489b115662af44ed89d9000e2c1c57985dc800f2cd458280070436256c11d85688a172c24132826f07a6140c24c8a6b07b60a7c5c5853f0c2e1a0c3728863160601844a48ad715ce276c4ec850b12c517765d0884f0f2115a61ed89368ac72d8450086b7161e2cb44648a5e89e713945c740259712009441b84a7050e2c221daca7114a10d165c487050de20e844bb897b0baa0a4c3438ab3157a1a3c47f8ba1053e215412b433d97121dac35d8724804b074c2518025094a0cf44e78b8e867b2e4c1da8ad5167e128c25087ff1712126c25284a715b60cf41a284e5171d0d1638286e5068a2e243828b93167e2ae451d88f101922b5c318840916ee20021a2cb950a8e14d4297845708be034c1c483870256047c06280cf042a17e420985630bba15a4540834511222bdc279821b047618c405b83ef0c7923965c9897d11c92b562708b8e89b31e7c5bd43b5876a128c01284a5139e2e3a1dacb8b067a2e2c5c487051726128c25087ff0936129425384d9162a2e542a58ab9147623c451b839f0436256c3de83ef110227dc239812b0d6a0ed456a821f042e19141ea49cf88022da219ecb890e0a2e4c25184a10ffe126c56d89cf0946126c2528b8f139a0fbc19a833d16ed273e5a986290c6203245ca85710a8e0ec4297845708be04ac08f85f90752087c2c98af7073e273c10d4b5397121c145c984a309421ffc24d84a5094e2b6c4008b950ae2151c1d8852f08ae117c095811f0bf2104c1d485dd15022bdc1cf86fb0366086c11d863d171d03265c48705157228ec47889ed0436227c06449cf913e29c40d981b50e1518f65ca854708ae049431e836d139e19f257bc6db14e62ca22eecb890d96177419886e9067e2e3a400cb890e0a2ae4478880095ab10245bb40c984361d2c51b80c914b120064f685b3073e062e5c48a630d7a2ca40c58290804b074c012418383061c822e4cb6710a620aa012cb89004a129c41b84a3050e0962296c85110ae211a1c7cb8913620efc57089f70e4900962968b890942126c25284a7094600945ca85470a6a14bc22b845f01a604ac06280cf171e1c1420983bf04b20cd41ab89fc804b14b401284a10936129425384a315b60e3c2708b8e871f2e243828ab914760a4c4f686e513762e4c487839f16521d2c31885b315ee200433e838f13ed14b65c9802516ce2e242e488530fee1e7c56d870f12d214b4250849b094a) (q (ReplayFast.packedGroup 6 0x1641d44c0197262cfc4724bff8616163420083c6969720dc5c98b3f17ee23942e784ff165a0d742904b45855e2992547cb3f170e20dc5ab8a8f16be2fd452c82af168916ae59085aa95930b5c10c44f7972a1d2c36983ad09ed16ae5ca8ac90b5527fe50e86b6809316940248218838f03945a54113838e044a231cb9515921ad44ff846297fb05c42c784ac80af015c1a5412d823204b40f24beb8f2e2b924efc67313bd29f62b0839f14f928ae59a8a2a82eb05d45f547d9808e038a0aac6ab0fb204ac22e40cf819e03440aa4bfb81ea10525fbc2db09b2085a0a9c5d50cfe054c4794bf58fce168431885c097e305c4256472f8e4e1cbc6208b8a8103076404048278616209a4d8cb67143a26c25f7c5cf0cfd01260468048869b0abc1a644e7824a086225dc4bb09cd2fa6308869113352f9e2c48be6809b03bc026420584fa08120b6c22f17d1027e0ba816d013e08525f6c401078d2fae0b6821497d304942cd4be782e20a6c3df495193ea2542584ce1b05e92b764618b0884871fa456e824296130bc45844bc590962f1235fc1150d7e2f425f2c82510522a825a5c10104312bfe5778b4a8cef2bfc57d867697c73ba43c34be18372196c1cd4b7587361a6c32d81b8969718444cd4b3d940212f2471cb8b0dca05240cfc64b033e1cca25ecb8b166e1b9425e88e30292067e0bd819e945b100431745518aa2256a448cb8f1d8e197451645ed969617b23bec39f0efa120a42bc8530e322f72004c9db167a215c004455191061ef21f3c88b16e9067e52b8891033e086a189c55107cd0a36189828c97bf22fc5b38aa497bb20cc3c84acb877a2b2a5ecc54b162614da58acb151a7d0d8e79c836284cf099c3004b25920e3b4a430cb250e4d1c5e38b8860973318c45cc4bd79a7e15d469e4bd391020b7a5e8c78b0f5a1f1a5e7c54b161e14ba19cc6e511210b9e1738338979b1b6c5284bcb913e2baa3bbc6290b591dd63ba87771741128e251839e89e31ffc60684f097930be44ee4bc784aa0d7a5e2ced317873ba44664bc186fa0f6c1e444f186fa13c25dfcb2116e52eee7cf8faf1f8e1d342b38313051a1ff42868fc11f8613347c98740944b2a9c7e246539bce37bc3298a2497633ca479d44759f8211d2571c4190a8e1e921cdcde7067606e4367890883c7078c1cd4a7d98461bea524c06101cd14fe2ab853f0a610dbe562837306dd27ce05085a687372e2c150839a92d70474088895a89b319a426c464f9c22384c124864e92c30db422148d796c21dec4a744c5937613120f2c0170026292209dc1e5002604ea086c109021a25aa2e6ca050f2617323e4c1d311ad1dfe008800f12c10d063bf8340855b0ab41a047818efe1e02264c2ad0f010c4e264831285cf132417347878f921e1a47bc7c91e2523363e48f1085030a0447b42f59c6a0bd2408cdcb102106ee0dd8b908b7f0a1c2df45dd8bba2e22123c671048d21160918ae2900f2e3c204805f069503fe07f88068597008400e82ca8e870c3c4664735908a2ec2371ca7914f91b26095874285b71e744f986e30fb106fe03082da817306fc364406b80d602e2307c7350c1d2e762c98b9c88b7116c5ca4bb997161e7c324885309712ede051821490f72cfc43d4bb586fa0f7c1e645ff970e19ec57185fe9767015408080e68b97151c29742379202051c2e5409f8146038a045c08b046d020e04f808293a327444d349099212183a0c4c2f907c606246028b6c913b22747dd4bb193a22792072c0fb01c907ae5c581cb03d608a25d7c8530f1620aa262c3e5098a2dda58fce1b0c192b9e1be8b1e837f2b9c0df436f86de16925d6c9d31e723c647914b2d873e1d2c596821a975712fc5724ba9847a0e7a43cc0050b490aee1be82ba8c6f21e437d42eb8c6e0baa5d3c1df052e18e204cc099170d2e962a384250a5d2e8e335866f042d21ee43d81e8925b2cfc3d6839f12592e765a5838f042d2e6e2128536973325f437d4b978afe194a5c1c2f90b851cd634d85790e692dee1be83d096eb3f04438c74d0a1a21c25b5c74d08e92d4e4f68b9494732cfc4508a0314712cb644f88870e152536773894c964f19cc50e45c98e321722573cae71c352c7e1ed83ce8ccf34fc0808d3c88eb159c28684c90cce0c4c23a828c962b34f4082c10302092c262c986769393272410b4ae78cb637f256acab713da2cca52aca550c1d2a9e7dd8fbd09da17ee24b84950bf52a0605280ea8faf1f5c2f24a758542038a537c1df0b16092a535c3191f65299e065867c94bf10941b44a55905e1cd222dc45b181611521daceb1171e3b1c32e83b4947f2e0c33e493b94e624ea50cc67d14320eda516cecf11fd28a614781cf04c5289636485791c3527a611e8218939f38cc17a499f885a14124cdcdc9102125c65528c59154124d61aa890c91ff3b944a6436f86de2b12462c35f0afd22d60eb81d9042922c65538c3d15551a9e55b89ed0d4e30f4553489d8bf23ef2442c57f1be121ae5168a290b5920be2bf8680900314343fec66708e917a675d8ece84f709ec2f447b79dca2534786478f918a2532304c1490c111e363a58a548e732dac002830c8d9337c46fd89711c0a1b22392cb0f16091b5e71782ea8d5f15fc6f88e048107020c3754105820a2e7a353c9ed11690cce17c890311aa0cca328c2af069d) (ReplayFast.packedGroup 6 0x2d4e53c8a9b155a12dc5a9442f885e24da386c1d504ad1076386841c8e4b2ce448989f50e492ea638287408ae3061c59f8571171529b633f817f14d92e660728b888837106c14447d186fa269a247c3010fa11106119848f08812d06577854884e709cc5c44485972a2bd45f98484830f2d045c9417d830e05f43934b239722044408e839f12261bd2547c5db106e1a1a31fc2fb0c7d1c2614082831b310b5606582d4864f0c9c5c441558e120552496c92d17251eae3d58b868e2f041c38b4a7d85f22a3a4ffcb6713fd15465c889cd0aa1054e0a98b88945329f45c848b984ca28a236ac1cb11710bce08586d481730bcc05c405d802201722c2c1070b0925ae1798ba88d7f048c35f43ab821e0eaa499c41f140e2b6c2884485890a2e52096c00f0259231633880d890af2e645c848078f16215a3f6cbbb16451cae090896a871f24441c743dd92260f720f2c00f03c91c4e3958b8a85ef0c3c46242bd85ee0af21ccc7130731108e14f88068227108c08942438fda090a26cc91509b104ee007813a821b24cc0864be997d22e22269c58706022f0215ac7050be9027655f870509a500b604e802d05692fb63a5821b1093227c4a546218c4221224f9c1370dfa2e2c4f9862c974320dc5664b1b8d7a0a4258bcb1716362e825f3cadb15512ef65fa8b8695a70db41a8cb8f069e2ef41a8490d8dc60d4227bcab909ed0e461c886f691b70a1c41b825c85d71004175450197122afc2ed850087572e2430d8abf11b50b1e090811b15b62b4a05acb91058e243405a83aa97a72e3c18584e514c9236e35988da874b163c1d248658802017c0d743a586161eca162c555058902265c883df01120e9236ac6d510c9076e14b81db04ad2a6e54d8aa4951b2ae45c44349971e13ac02f834915192f465c488370e0223c2566cb890e0228ea115c22b1715231615786c4857b0b6415e43c18d6a0f0244acacd11291c6e0e28547084a162c38d8139838a05ac08f81388a9336b45c48d990d222312049c26d0a92074c0494a978336065c148474193da2a5a133cb7504ce06e2038cb8b00e2007c024449195b6280424840719716169410c859b00e208921ccc7a70731103e5ca82190592103a301c7410c052ea605c86d686eb00f42d24371826e175a162c2c508ad0dbe117823106de0dc41ba8218973b2e3c09b821906da0b5c5484a67874a0cb404a8a6696d7019c05b4b5b924a24aa5a5c84f10aa120a38bc6e10e2d2c8e7d48f9f1f5e25547e38b6a86932fe41a44a9b98b62a8a54bcadb1665104610a841100b929d65038adb14b9017647e805c90df37bc1c68e0b10dd27e65c3863513760eda18ac30f117e029a175c21500b606ba023c047078d02e657787571b6a266c6f8831501720baa447cb890e02223a4d3c3df13b9167e3ca859e92a7151c20c852e90bf100442f49099bfa242246cc0a314e922de5c389cd091515f65c386310af9221e5d486fa909319142cf43e987d222da413c6911711201e05280e28fcb2e2c10a81c9027a08a23e8c3db12391b3e18582468ca709b40e288d88aff26e44d342eb95de1d5c6da899b06be15fc3298de706760bac367860c8dfb006400d801d0c59179647c84a481cb0c2c07245ab8b562e522becb87139a176c33d4485824a121422c44b58c5227e2189c16d00910a1625a857d050a0c4a03ec12500fa11522e3c5db0b8d17062c3882688b70e145ce40e581ca05c420f84e50b1212b425b407580ea01c422d41ad9092115a03ec07d00ea06b22c2c3bd15110ffe1ff855d0b0914861a580ad0d8910ce1d48bec864f213427b41c1972a221c0e04321972a2ae44f685e4822f153c3c440e58b0e045c5c582a117262f9c5c387d1064e26ec200852106aa0d6c02f8b5b055e0d744878837172a1c3c55c8153064208f42f284ff06da173c07287d5076318a42e0432797ce2e1c3e88117171620dc5ca84e50e1e2ae40a9805f08020a845328517055e0d6c1ae8355064e10045b44327864227b42f243219716072c2d28b93073e2cb411d821902660fdc1d88952822f161c5ca8117140e2f9c2198321170e1f4402f840116b60abc5c98b871376100402f890f09b20b6c41b8327133a2f4c5fb87e50b9e1bf429e869315722d2a193cb93121e26c2190c05f17da100428b8b2307520f2c18e8032822f2f9c5c387d117260c8442981168643139454b8bfc822f243c26c84e5106e2fc44dd83270e1e074c41581710f3a26c4204880700be0a6c18d8321006606bc4ee836d022e0ea254bc4010b860c6c29047d189ca19c402f84010f6a145c1e58b2307120c6c18e87d1095915de1ac8640897715dc25d42279716072c2ac8233044d2a3e1f183a913b92a162038ac48d9b20c436086cc8bcb2e5435e8a630bc927c63198bd08ed322343b4498f93e22f4a3e8c03308610c9e5b3840106161634193843317da0f2c59183a900b20c742904327972616345ff838716460e2454d8be7170e0c9c185858d08020f2c185858d09ca2c8c256840100be0c6c22143278fa213941858b93164612b420083cb150a263c48083270472300a542cb95096d1f465c3830b0b1a1394256840107962ddc6038b87106e0c2c2c68b5f152e2d5c27284ad150a100402f8a8f17ea2e2c25b83270bca01643e84c07972a12da3e8c12b0fa130162858b729807))) (q (ReplayFast.packedGroup 6 0x85c25f87170dc214242b6852302562ffc22e823112762b6c59441579442168c22e8bff046224ea06dc67301b504365dd839e81b7256450e82de8127021c5c7801517261ff45c58bb9088e1e8437288530c8e18140ab8675124a2b2c0fc809317121c045c98925083e161c56d82cd05862e4406d8b0b02da25e43b28ae11455024e5c48b93010e01940ab87fd1716249433a8bb91596152c1de84470c8e024c44f810d1726227c37287a1083e043c38b82db025611645388adb14b50436086895881271c045c98087171e19d41de88530dca1e840b68b9102ea043c38b812b012505d633a89590e4619cc50e416d911a1c045cc8adb0ec9055e5c7818880cb2e3c032818881770abc5c7834d0d8a02ec542406580ca19cc33a83bd16ca24bc5c440db85f605d421740658ce619d41de8b93124a2d941678087083e2e3c2c380150ffa12dc17d864106b60d5406d840902ae24a42918065145e0a2c4b1812b072a05b45c980011142165405280eb00b60cfc10a806d095905b61cc895881b72e3c167808705f612dc320835506b6107c2c387191726249433a86710ce62d9400a81bd00ca07543cb87a11716151c2d2831302da2ffc0f8865709d20f8c08f851f01b618ea0dec7fd172624940de86730cea0ef45b282cf083e0e441ea88a112b212fc4948523145e0b941458963112e04ac10c85f10b0a08ec170415783aa1e5c3d084bf171600042a385a5062605b45ff8657023e23d42a94065896e0ef4167841f1252148c4a08a2f17220fb45c8896304d201940ab83a2916b2e4c489821b073e2c8c0b38594810f021c5c745a9972a2e44166837d16d5101e15384071839104e21384128a47152c2a28c2517210f3e5f08908810f2d8c5008c17135a0622040c3cf0a460f2a00ac015001a22d40438081071216a2635c05f11b131a608e811115ad020622380a507120202633c5cd042d199655986648cab26cc33386550c01319603f859a8ffb2cd45c946038c061ff2026c2970099318e69782551b322fa2630c0450d950fe60e9853080872e1c2ed817e807300e4021855281270fe4049494d8b12179239bc94d1d8e1cda274c3e313b90bfe203824189d20bfa0a5c6e517262b5c24187670296090259ecadb1679317e2b382e685b30b6447c45f593da17d22b4cb610ad1317618085870959316e5c3867101313166143883104b91fa6200837d07a50fe636f83f8846b1fa411a8b8a98af0c2c2e1449196c2124262acb8915720a42237c38b122614ba236c46d08dd314e7638b8f0f0a1972237c46f0d8902b653280ad069531461f182f916d9228e2c788a2844703bc1114bd3971e2f4c185840100be02b428b4c4d9712312e6d68691185d311643789ce9887066c0c7876282bb112c228815c81230064010809096832d0434042b98eea0ae2620c9bb14d930fe38c8aad95b62ab2534c71916ce29a2391c8a10e4530f65c485cf11e530ee3878b889873151c20c85348f071e0c7638ed286bf2bbc1af4c37859e1bea61ac8330c6a2c8435f49fb8cda19a44fd4c3380be10040714989921e26224f4c9b30cce27a43004c3196ce305a617cdb513350ec65c389bb0cd60ec2616cb67143a164c60b4c2b940e10a44a547eb8b1210ca2b9c8530fd503562b983e501a930a60c38a350ed60e5a29cc4190a71309659a891316092df65be8b8681bb03742d24a5394a6316c52848b385f622ca39cce091c3d171e55f85c68ddb199c39c46d98db21bb255bc9ed15b6295a3b4c7010ed1291e6f385790c2d274e4dd86878c6a1a1a453cadb114d127655c849c91972ae427e47b995b6139427e46d38d222e2235cc2f116ce2e544f68ab90d821a6459987c10da628745238b490d71143676389071da61e0c465854f119a3c9c3dc83bb0f863cec506895d1f663f143a6856705ce1ff42868fc11f5e3e744e98f39156e3c8a4e8c6e3069527164e28b8a90772d5c41d89d092a32d8c4a847ad84361eb432387da93ff2b6c4ff4c21937e17225d0cba11711015e5c7836d09d6015c4694c1f8aba307627782fe956f3ae460e469b917e2adc54d460d8d3615e43064c1d91223c321fbc22f07ed306e56d87b0840304941004ad3971e0be45694c178e322b6c5504c0d957e3032459c4b71165247653c84b7155110be25b84e509590b5e2c98a88800f12dc00384ac84ff061c59c85348333244c48b85ca818b1e4c50280c4825f04640974191919209fa047c19103321f1a032cb95123a12dc01b808f085d005e08f8017116a151c03240238042008c5c782fb06da0b5c2708a908e671ccc0bd864a982b04ac2394c13830e2cd41254c11972a106440a845c981f1dbc2f5876287ff0a4c5c383e285330a6427183fe8c0f2e24303883c923f244c48f8b90979b29cc5e6485b81ca216a1c7ca03071d303645f8bfc98170c3c45f85c3171d302614f829b10c5301e0c38b3f0a6a077c5c549758c8e25f44ba4c039062262c2e4405d806e01725ffc1cb0b352ff63878b6715352aae555861b17f2232454d4aab9406231c5554bf98c36164c59945818aba16040ef85348b2f074c2cb4bf78e0a2fd65008adb15511c1e13b8706807f29e401f8b888d0b1744342483d97121c14446883c97e32e2c59f88e28deb2b6c52740d58dea1ef404a80d491a7234c10c4bbb95b61a0a2b2c8fd0ac9) (q (ReplayFast.packedGroup 6 0x5ee04784b718762e2455c8b8f16621e543c98a1d18a1023e61d88c117122ae42a4814f106227b426184cb089a113c22584370b16023c5b18b11171e2e4c129892a811f2e243608c610a620da429b853b0aba2e445c9838b164205ec0478095171e0ccc116820482f70e7c09a86330f8e0e840bd83d50812264c5c782f901a504d610d874b026900f601e87e28be32d8c5c48ab917ed17062c785c08bcb2e5c58683f70b8b15e427445c1957e16445fb45a7961e022c4a145a380be1d722c2c97b0eea1df22b6c47b0d8915a648088370bf9153640c88230c9515263668b888a572e4c1cf86f88a470eac1c64519971e1a8c2e282148a270d7c4174509870e23e424c44e99bf620ba264c86d1715117622e8bf308b113065c58dfd0af23814584425584aa266c4088a77178d05b60b68db51022312c6cd8bc689772e246cc869115fd05d63af8174832f002c1d58773071a065a256ceeb119911fe77588f688f33bac3c34447920e1e0a220c9071da910be42587828837212c76a42f59c3a0bd21fbce1d0dad0fb63848df2879f1c246fa4281850237ca1d5c2811be9002e140800a84e709cc34043a395de18421c8caef0ead095612a8610836304740d840b9817218321c7c78b18050e064698b8e86d71f7c49640bb862e02ea1a6c58b0fd10cfe17d842e8027004c20d410f821e1c5a0a9c153170d0cee5b28a14860b1c04427882d10550bf648d856885e70be42744091803e0242172c3f717150b864fa88ca855b15342204269966a301a129c925123d00fe25b803e849b043c179424788321b520f8c9150c3d00a618281790051005e0078016838322f41c7410b82160eaa0dec911131d04b60b5812c8363223435d874482eb1dcc0ba4197939e0ab20bacc45055900de01b816f00b30c0c02c416d84aa1d5a006cb8f001a06220abcb8b1bfa15e439c400d971e36641418281001a09b40b68d9905060a04005819702ea22bc6cc8283050234bc12a8be902ae37d43c085331be209cc4038d1a832f379c6f987730f0221bc5778be882db2e2c6fe816d052e07142bc87811c3e38246fa858b0c7229f40b58c4c83270b2432041759b320a0c1408e270992055c5778be882db37f45c5800b0af21de20abc00b1bea1dca02ec79d0f3e30b2006c2fd15de1d5c140800b001a36645f48df50ee61e04299805d0a9237c20aaca01144d036e2ae8ac4812703945c4408b92262e4a043c33b079d02061bf808a80cb10046354015802a2e3a025c145160100562c5801480730be45734015904a00545c38671080219a43368b930ffa019417c82470a2602043da85270a3e1464295803900c2015402f805b0866012c5c8811f161e2e4c11c821711420fa41de8b890d120e0422e82cf0592215c043829f10a627cc2d38b8b1296028449d408790720dac23c404b802a2e1c17c8b930802144c334866d077a1ff45b18821160900e65c98015170e0be41238671080202042898087184e012c00a8b93170e0be41238b91184e19a433683bd0ce2100428980810f6a149c28c809317122d8c295851f010e1ff401c88211609012e5c48b9107d22c3c55c83ff16e500e6200855307d20ef45c98af301b605542ca82af11420d3c10b803906360d5418b85a5070202ec095804b0fba1aaa0aacb87073e251434985d50cf5036e05287f481770db418d81ac812700545c3867105f21ed42958519080202041238b91010e024c05d80a5088d02ee0758b8b0f422e4c5b183dd0e4a0a6c126825300d2110c32f40938802038c0528446810f0be43fe8b9300ca021c2a38b63047a00545c38671080219a433683bd048e02043da8b910a4e14ac1ee809317ea1b6c56d8a7914ae296c37e88a1042e12fc5d582390732103c1d4812b0326263402d85530c09024e11e83bd032e063c049805f053606bc05d88a100ae1bd205dc217097e2caa049c18f032e29cc5318b63077a305c5fa8adb073229e4621821708be01840d883170885021e0328015170e19c420086690cda0ef46138b930ffa1b3c185841f172202043da8b990a3e1464295808717122ae45664087810e065c1cc8217114229cc36d8b89152e130453d845f0bee293c18b806109c20d2a043cb990db6048c08e83bd1712223404386db14f61a0c52b829f10a6008c4f9408785221ab410b88a115b6296a032cb95002a2e1c5c98b6305f2091c5c8882115c900565c980870b0e2e3c00a8b9500ca024c5da8b9116c62b92049cb8f010e0bec043858700ca00545ca8b9316ca2b945c887d1171d01963d38b8f01762e3c04382fb0ffa021c2c38b8f002a0754401880f10362bcc3d08b8b00ca1e9c3d48afd172a024c35440bb92b20622049c10917122b6c50e868480cb2e4c4508b89172a27bc5c8885b0382220438a8a63116a1dbc4798145072d00563fe80870b0e2e3c0328b930616005404989251726268c4cc87d1172225f457486fa81272e3c0c44015812602ec5c780870b0e170456080150bc902ee0328b930ce619d41de8175021e1e9c38b812b0ffa2e4c5b286750ce60ef429189251252021c5c7816d09c22e240498065083e12dc01185a315b6036c5ff86e1097616940aa805508fe02ec0ab8a5a82eb19d433983bd124a036a0b6c087096e2e2433a8673077a2e4c4928b6501260194043816d021e036a0b6c3bd083e) (ReplayFast.packedGroup 6 0xa9c17f413f971604fc0f145ad8cd203fa2d4cb871376316a2aec58d16ce2dea203c55d080d112e1be844a875b2e5459083ad0e961f5a2bfc9b30cce22747e0453d96ce1a6a23fcadb06710a16142847e89a334fc3498d3c898f34bc30b436b972a151c1b5840e898b2c245a7439d8a8e12121b5cb950a8e2bd211ace13046a384213acd99018d039e073842304e90cfe32286230b3d098e50681479ff2178a085cb67106a2ad42bf40d781ae0db207bc923028d03263a588a6800303dc00080c9172619a4336845b021503de5c780c90002273431a8b890ff62a3c030840101ee14f20a3c643042d051609581e48193162c06440ed8e6e3c32073cb8b167e1fca064cb9101922e3c0a240c9819229a400040c99722039c3cb80010f162e2c0ea8b9501920da450384d081cf1d643aa8bdc81a7077c131400180021e54334833f17222e4c07f80a510be2e3a000c58b000102b66fe84c717150006000833f015a2e3c17c878b172218d43ac883300c22e4c59f80d311422444600818908022ddc02580e7014a038c15087f30b51039e5c98b3f0b2a0dac1cf86dd0fb5034e069866d13c22e22069c635106628b41c4838701a6049c06585fd042d034e17c818908022ddc33e40ad815a2e4c19f8b910c6a00044198b8f05f206242008b7716d2012c0a38b8b015a2e3c17c87b517120cfc5c88093106618d4000818908022ddc02583cb07c2018415080e3014a0e1c07383fd10ca01945c980151042077c47e826301da025c0698b8f05f225fc1cf823d06da0d2c27784df173e156438d82ad0c09034e5c988a110522e3c2008b6901a6165437d854b04d206a453a40ed8cda164c0768900828f2e54590839d0b5a17345c040ad9726187c1c5838707122e3c19f8001028e000419f8b9100c22e2c5ca83dd03be02b21bac2f906b600f20a3cb91164220cc31a8189028e100417c8b83098a0dd404c839d1102049c63340ad971e1004150818905f218d441988fd13960ff4262886504c6025c1db80990202032c5048411084a04b429d8219015a08c42778a1a8c3f2e3c17c80010f6513de40e882315410cfe0008145171d0b765ca89ed09ed051617c858b05750006403875510661a04000812717162e3c0a28b95121505160938141172605145c8858b043e0df4032861e828b2d9c33888330c6a26244e98b7d081203dc4e5400197162d9c5c987590ce2162c5c7883300022e5441587930f2a1f545a489230eb61ec42d88b910c6a26ec0a28b2111020e7c16e4001971e1d645b3864b17ba1e545a4858b143a164c19f800102de05ac320433f867e305a340c75910661e5c3388b650eaa20aa131c29504c5197e5018b488caf2214260464b8f261c7c5ee464180ca085231bc8e9013118ce47f847e8c3f15145cd4039880200e2308c2cd0a8a019a306cb250ac1113675c844c8c0b014410c45fd84721042263c885098d17c64428b96873b2efc5c84147828e0e72226c44105ad05160a3814508990e760a2839c8ad3179c16a410f85f22e3a076c6b3021d010605080ef01d900d601a80410aa500be017803b0aa5060625b889518762a8a084cb950b6e0602083c107021215a22d3c9ef0b4d176620f84290f1a2e522d8c37d07b62f222d4c21b073e18da2d1cb8b1bfa15e452a40c98b0e03222b0cbc30cb91376204821c898f3814256c5791619114e2ec88ac88a3243c2b040eb8aa624e4075441b9d72106a227cb89157e0a4a226c8330d0d112e2a28536844301842d1421d843a0884071433f883e0cfa178c21705e22a2221dc58b018510162028b88886f222c43844059062223a0f3c1e711f10e8e5ca8b910a8a0f6c2d4437587d20f6c2d643459d76184a0e8cb37098d020e0e8808284c309845ed825c84572e2c1a2822a86df08641b6803c86af031c6258d9a807b0f8c01e4303859a0c0c2d84333845e2d1a197c4dd070105b66d6816c85af12b4142cec71d9d064e1aa819284fb2354198425f972224843bb423390ae21ea118c35505920cc2116cb87043622342ea81510d26182a102c28710620962029c17900a5072646482d71439037611885b701b906065ca84170385059e5c8825f0b6505760b381810e5d03565288bcd15a1031e1d1899b102229dc1af40c38536095a044cb91059a1514044408f830e157c52c40498e32072c1f1808f05f2012419682cd172210ec229815d0186031c2cd80d516c62fac5c940d58a6215642ae8b93171203542c5846e81ab03542c88b6716d903561f182f9065a0b345c8815d08a6166c59082cf0d8227b455c8a4114c22b6c5c882f902ba166c590835707c62ae43608831093a2904142840504fa03544be89bc82f715642ae88d48093151c0658b890e1e230454683e3011e0be406180c706b60d540bd812b024a1b2c14381cb009105ee0658b890e1e23041f1808f05f2030c5ff40c78c820cbc476845108a60b0c06581c91712166c38788c0818708bc118836d0c820cbc1648374811f0f8c21b844b089e113426584c313da023c0e2859b046608b40bd85310aba036c1b78b8f05f2239c19983fb018616940fd80c70409030e265836f045a08cc26183e305f2239c19983fb0b4a030c102c415015e08142c68b6707b1081661d890c82f712dc2f8408f83be023c3ca84b713da2e243c98b8f02f6163434c8a1d0311))))) (q (q (q (ReplayFast.packedGroup 6 0x21c4d9836d11f60e04221811f00b6186a15dc6591e323ac42268159141a34641c8828106ae21bc0058781085e153c59c8f951b5a2e1c7d48a0115b6057c19c863d0a1a3c347dd8f2315ee10dc300808707690a164898adb140207145c38297036609745c4871d050e144432682ff05762d644468b070afa1a2c26740eb9bce0d5c6f78dfd1c0a2e2c2bc80eb163e071a101c3a905f21eca0e3cdad0a2503ae5c480eb09222e2c5c480eb038e2e545b0870514022b6c152891d016b0c3c5c882cd0396151c1be83db149a26544d680b50a92299c2d28219050e049410141c7971203ac1428b9516c21c145008adb123a071a142cb8f1bce0d5c6f78391050221bc260800b0682111c7588eb908821b345c98659171203ac31e82850f462d843828b8b14022b6c0aa8bf5054a19941f38b8716c2231c55e8a01124a20dc00a84bf060a1fdc612885516962c1c1d9884707aa02944eb8697076219fc50e873107310f9e7138ec7172619643488fcd1f2a379c6d680210b4636641da8f0f17620cac7138fa90d223e545c78de71b5a34642d88f030e7a0d8c0af87cd0b623c0c32e8eb1171615e46fe8f95172a34bc78c873b05de3e74342888b1f5e09c42bf887081d72e245c780eb07ce2e441be8a0115b6144418787b287cf2e4c4898b8f171203ac5c581cb0e0a2e1c5008adb0c9a144457682bb861e176c55f8705052e100460580a711b60ffc27f855081d72e3c17c82bb171e379c1ab8def07220a0443784c100160d042238eb11d721104366865d1e862e2c5ca8b890d223f347ca8dad01d61a64781844d07ce2e540758b8914021a240e343e79c4e00842d1861311fe3c341da83e685772f045c841c79716157c5ca84190396271437e836a81d7379c1ab8def07220a0443784c11d623ae42208b8f0cba2e243488dad01d6389c01085a30c2623fc0e382f91e1a2f0478141c7850a3e547a18b8f1bce0d5c6f78391050221bc260800b0682111c7588eb908821b345c986591f520be45c486911f9a36b45d88a0d02be03ac71380210b463c641da8f23086e2f0478140eb9f522e4c32c8b8f05f23ac47a18b890722379c140835710de002c6f784c106823f347ca8b9505763c64781850d1f7a3eec24b8495002a2e1c41b82f91716072c14b84010f66170c28f89c5113a216402a8583038e03aa115c35f1b3100861af8d98803f2e2c14b81c5003e00844e28bd5045501763388b67106e074c2e48a0b144e01720ffcf95172a2e44781853d1e1a181479183bb0c1a2834024815f13aa1f347978f3103fe17f44c8868705cd1b365f1865c84cf379c68c835f105e099c5c346bf98822e1a35ccb7904351ace5718dfa8d5b379c1ab8def1c0a0e44140886f05ea2d02237cb3f18020e2c237853703aa1cca355cbc304c5171658485c505e9144e5c48d990d22144a1c1c58b07cd03765ca84b71716105c06e83828d53163c0bc850287cf133439e860d141a2e4c78c86590c0a1cec4ea873f1f3a0eec1f344379f523e545ca8b931e32196430284368c372e542a381d308ee18ea2a8c39f0aa1099e133811b0c351a8e2c58bc08c473e7c311469b95721c1455442738c0209ca21bc73b0776275439f87cd1f3a255421b43e786321d2431183e68d330df412341b79e4606da342c7cd0fd9186e6f381b90dda021a1abc39106ad0e361e7838c8c230a6c432460382be3f3430845418a821c1a23ac15f1f8a1d343d189d507763e7418c8faf08e9051e5aa81468bc72ae45d445978c2a159e3018c5e88b73f343a6414597122afc0e0845b0c36087c2e986cb028a0ea2159c6150bc61a120c4c24d0435051e4dc884313c904d67d4815e821f292c5218fa91f7a051a01bc0370b2d01267ca8566806f00dc0878b99171d00de5c780370536219201bcb8f026a0a840c4810f186602941598049143a08e42c5803714f901265c48b8f031201245ca8c0d06ea0be45fe8895032608642c58698826b2e2c5c481891726043c455813517fa22546068b8f00922e5417c8375032608642c58699806e04b453e46878bb221644b746858bb20b9a184c3090de51a0659389651439192e12a8d98821f2e441ef810f069a2e3a2b3cf9d0acd098e3c481590776098a308c5fd1f8a192c17341b7836e1842325c74d0bb1159e7ca8b950c22222c3a685d905ce159c321c7cd0c3e13347d446419f3a1842177cf3905dd0c6618c87c48c470c647da461f92ba1f12308c95d1f6918367948f3c8c0b3c9c3d7400b80161dca2fecff90f9d178e7fc87528bb33fe43a845cd940e17622e3c723042d0bc62c982f081bb03745ca458592ee16120d8c123036116b63ca85ac8a9318445c842a38546307a044c38901110c4620b88b28027003c0094107820e2e1a029c31100a5104e2098b9488bb11745ca453d8c1a2e3a17fc5c7171106260c48b8e81cf2e2c59f80e6854f074c4a941a395b61c64554413593be2872085c54f0f4501265c982ff171220c43608ab90e1e15245c789ed054e2d9c5fe853d0f822ccc33289a5135a231c4ce8ad9169220ac0d185cd1642042c09a8483171601241ea83270c8a1ae22e6c58b05f22e441be89a6854f2e3c0c44135964227b45c48ab910621b04387884d13c20a9c31586bf02690bfe2c382ff171e03945c442ff97222e3c18587d0854f04844f841e38ab6) (q (ReplayFast.packedGroup 6 0x214c38c8adb0dca08840f0809d170e2e4c0758b9500722e3c571822b172a10640e0871910a6218c59f86e515b613642a381d503b2075c292873303ba086c4f1839f0b6a220c5c6870b10e6291445888c305e204ac22e422b987211dc23d86c505f107860f08c0d171107865ca8b9301d62e445c3809d09b22cfc38c88530dca2e3c56d8221038210042a382f903c22e2437288530e322b6c3b28b3f170e273455f85db106e2eec0bf8c1514da21ec0398a0708b9078633683cb0f760c7c32840eb81d62e3c2d840eb8072027442981d3171e100417c8719172a2b6c372822101d6078461c40eb813a214c56d87190dca1d944318b93167e2e1c5c880eb121e19c45b384d9171220dc5dd8aab09ae1dc456b8abd0e5a0ecc1d386be83c311dc2b640eb971e100417c80eb1bf62e4c04e8b911e060e446f3828106ae21bc0058eb10f02214c38c80391f9a2e5456d86e50442074c356842f0a9e078461c847708f61b120f0c85315b61c64372822110c63d0c20086590cba3ac45ca85471f2a3ea47638b4f17863c640f0826281d72e5401c809d10a61c64283883900c22e4c51c8b8f170e1004075867116ce214c10e8461140e2e2451389c081d72e3c5ca8b930072151c04e88531722141c38c88631072018420081e11e323c0c1c88de705020d5c437800b1d621e0432e8ec70f0a153c7d486591f9a3e547a180eb178a098a0f0c2f90dca13b4553835b069e0abc3cd8a0708dd03ae2bc8de706ae37bc1c8828110de36b4584822b172e1b4a04ecb9500722e2c0e58b8f013a03ac5c481e1117e24cc3ff41e1889602042138a3c81d702745ca8b8b15b6151c5c98b9117121c1455f80eb121e22fc4998aa504d2010a075cf031bce0d5c6f78391050221bc260800b068237f47028b8b0af203ac7138b0d088e153c14b809d170e2e2455f87050d222e445c98659172a00e42838fa903963f347ca8b8f1b5a3d0c20080211e32168c46d8ebb0526110416b826309da2a9c2be868d00aa154a021c297157e1c145c389cd039626844d788db00860a4c2b18a3481d702745c4869117222e4c32c8f0300722e2c1c88de705020d5c437800b1bde13041a08dfd1c0a15e47e68b8f1b5a303478c8c530a9e03ac58f81c681d73b1c7a18f03172a141c7d485791f2a379c68c8b87164a15840ff82630f1e3eec7de8a7114e618046cc84c6813b2e3c04e85b1172102765c785b11bce0d5c6f78f0317162e246fe8e050af236640e38b1f1f2a34641c88de705020d5c437800b1bde13041a08eb1085e153c5c986591e321e24226815906561a445ca80391716141c7d48dfd1f9a36b45c3863d1e1a3c8c1b1804902be0bbc3e6873b0bfa0ed417385d90e9a3f147dd8fbd14e629c43008d2f148d00e65c780390b622e4201ccb8f170e00e40758b8906762e4c2248705172a151c04e8419090a2d840e9840105f21bf405a851f15820e241df81e1172600e40758b890e0a24945b08b39053e280456d8c0917762a844ce8ad683c30974132826f0482078408f83a9043e0aa4175838083c312145ca845d11f6120440a898d0bbe235420a40b58dfa0be42008b950832074c2a382bd10d22f242ab855b07ae0f840f08b95057a1bf417c84010832151c14783070169078612e8265102a02d646a8a1b08ba110c1b5811f00b6020c10a4039971e027401c8401172a10640e9854717060be4317832506520c7c28f84130886016c31d4039972a03ac04e8b8f1e8610646f38d1906ae37bc05a8dfb1c0a3f341c8828110de002c6d68eb100721e045c88f0317121a446cc81c705ea10bc2a781e1048e2e1a0f0ce2707ee34bc18241c98e0a20fc3b682fe82ab08fc197409d94022e4c0758b3915b61b9452b8a39016a2e1c5c781d3013a2d840aa80090966253c0f08b890e0a2fdc52e8bf1053e214442389b50e0a28e42598a0116722b6c19c86e5170e26b42d888db1722112410b81c9049a1ca4398876302fe260433f409d970e03ac0e98a0117262ce456d86e514ae0ce405a8b8f08022e243828285157e027433b864d152e0c3c18a8afd15da11c45f8895b053e236c22742859bce02d46fd8b8f172603ac5c381c706ae37bc7028b89048e389c1fb8391050221bc17a86911b323d0c7e6803917223c0c69782ba848f2d8c00a8a0e816b2e5405a82470d322e42123cb95016a10642a38485170e03ac1238b890e0a0a5c5c98285171e11241cc82a9043e19bc2e7819108020ea403086fd023e06bc47d439981d62e241428b930e0a2d8456d8bf70cca29743bd88d7160e0e621c0c40f0dc60e0205ac28501d62e4c5b08a0102aa28e4259894f16722b6c3728a5703c22e545c4870509222fdc52e866514f202d41cccabd0e0a2e1c5b08adb00121b944928b3908920724394876510a21f2c1d984830d850a165c38b8f172603ac5c48705172a071414b88db07320a14123869912622e442b1844f0aa22bb432643999e862e4c5c780eb00722e447818d190722379c140835710de002c75887810af22e243488def1b5a10043178d9906be2e5c584842f0a9e149c7e68d2f07322e1c0758b8916c6005450743999c4e179418282ba87070c941948456850b2afc20087051672280456d867909fa027419c8b51062a0a145c84305972a151c2428eb1089a0be42008f950c7a1bf47868383076a) (ReplayFast.packedGroup 6 0xbe014802f00722e542a3841f03a6285c1c48508805f00e45ca8029083e2e3c5c4870515b6074c5c88b930332151c1348535005e37f437288530d0608840a484dd15ad00be1c88de705020d5c437800b17121a446d680390052074c5c78d9906be37bc5cb85c506822e1c02488370af22e445ca841f1726151c29a8a171f523c0c0e38b1f088e153c01785db086a010c04a81d30a8e2d9c55f892f07120e1c0758a0511f208340a2402f9e322e4c32c87891f2a3ac475c844d02b20cac0e98d99170e19c45ca841f0a8e160429d8579096e0bec5c98659142e3c646978f951bce34642008891005e3c343e18f2306c6057c7e282b31f823ebc7ce82ef0e760e241c383b511f2185c2578ba704de2c52024c039172a00a420f85471722074c29a8a17171e2e1c1c4838711f22e5420f830b095e315c25b800718ba0c8c27180330fd622e408f80cd120500c610d8a6d10421cca014cb87171201245c78039005200c45ca831102ee05e419d83a9016900c65ca8031062101265c78b95007200a41858311006b05dc0bc87ea80630c2c5c584e108020a5c01a803100aa0d6c05182d906a500d65c58297172a12dc0e2801f01ba043c0844029940200d45c58b9300722e3c17d8b9515b62e1c20f8b890e0a00a45c880491376074c489806302f205dc17d84010752021c1e940639722001c12b82cf053e08ca01acb8900722e545c98049092200a45c4803917262e3c01a82fb052e10042dd86a90752021c1e9403580ee2e547ca8fa917222e4c32c8d190722379c140835710de00a471389cf1e0637bc5c486911b5a00e46cc835f0bca3ac42268eb91a5e2e1c59a8547083e12dc5c782fb15b600d44488f0d176215e46fe82e90e7a0d8c0af804903a62e1478c873b05de3e744458faf052e0984137826502f20ee40ba84470a9e1e8c19587cd0cba100414c83a907a60f5c2b78fc11d8e018a03bcfa91f2a3c0c68c83911bce0a041ab886f0052389c4e781751bde2e243488dad007236641af85e5088e153c5c88b930cb23ac422687a31d7234bc5c38b35172a151c20f84b7171e0bec56d803511223c345d8832b0af237f4174873d06c6057c3e6865d052e074c200829911b600bc78c8fc50e760bbc7ce8ec71f5e09c47e0859680c71854138856680532e5401c8b89172601242488b8f172a00e45c88b8917262e1c024833b061626ec5ca8adb096e2e2c5c38b911226100400a8837083e151c59a8063005201dc42b817f059e032c31f80bb066101de5c388370e022bdc49d8b2912961b8444f88a104361754149848b0cfe2a1c11b406981f6288a014cb95096e0a5c0e1845d05920b0c08f8125043200a45db803080c72e2c14b81d30a8e02844e281af1446018c07c82270a3e016c03486eb049e136c57c4035972a34fc69e89b30cce1a3401a81c308ba0b24273403593662bdc49d88490c0100be7dd8fbd091a124c24b81dd10b20db42fc863100aa00bc01a80f100ed077614b8a2301f227f4034404983a62cd45c88913171e2e1c62b83a507d22b041c488f915b607745c3841f06160e94560838911f212bc28f840118ae074c59a84b707c20f5c0038c5d048e0b2419184e3171627140198ac5052e080c114812f0dce012410c41dd8932095c5c5829f0dca074420588a10dfe18244718af30e55072616481c2821f028c16188f8813b1bfc54988a103a1021e59a86e500920bec5ca870515b62c0c19c8a57055e021c3828b95096e129c25486c51522018418b8763038617ec44640878a060a7c43d82210476151c4a486c5094202ea024c2fb00aa0d6c4a44043970e19ac25a40398072074c02184f10092021c45f8b87172a00e40218b931722074c4a98b89013a151c20c827f03322a740e48abf18722b6c23b847b15362ccc5228a4b16ba2d5456d83c513421bdc2c284830e4224145484087972a00e402181d30832151c61c8049171e119c5c183250652117a021c043009200e45ca8087171d03ae0fe8663050e3052043c1d308021ffc5c483151265010e5c3804917222e4c32c8f03013a2cfc3728adb0722379c140835710de03ac71389cf02ea00e47e68f951bde36b454e8087117e243c5c48691157e144454d8f191d8e314c697854f0f1236641af85e50a7a056419589a1135e010c6fd82670f1e3c347918363021e294c43686f7152e128c2c940879e0634641c88de705020d5c43780eb1c4e273c0ba8def1b5a2e545c98039013a36641af8b890d221794223854f171e3c642008f43172219647d480491f9a3e545c182f9064a0ca418f8b69082610cc697805b1d8e0d3c29e81ff055e098c3c78c01010e26cc42c41d98c7a07fa024cb8f0b62379c1ab8def172a00e407580490a0e37ec70283910502389c0ba886f139e3ac42178f030a9e2e4c5c886591e321e2404e8fcd1f2a36b45c48d99038e1a441fb8eb9089a0564448832b1e1a0772024cb9300722e241c88de705020d5c0758e2702ea21bc4e78eb1085e3c0c2a78b910cb237bc6d68d9906be1a442f2844d0f463ea47e68d2f1f2a2e5468c8b871e32056431e832b1e1a3c8c1b1804902be0bbc3e6873b0bfa0ed417380870bb2134433381d883bb2e4432c8f031a5e099c1da873d06c601241778f190e750766512874c81d72e3c07585b083af09bc46a40eb971e03ac200809d1722))) (q (ReplayFast.packedGroup 6 0x2e440498fcd0cb22d9c7a182f90cba34bc6f38b8b1bf62cfc1e38b6907960e241c38f190036003c00a8b4d10be272c4148819082202940c680cb063a19fc1a88693055e14a2033c013171e10046358b950752109409c40159e063b1c758839100720a0412a886f0f021e142a78fa91f2a273c00a8b4f1f761aaa00dc38707122e2c59f8b9500262e3c03183a9023e217c47e81e5014a006a00acf031d8e3ac41c880390502095443787810f0a153c7d48f95139e2d3c5e182631f7a29c400a81d8809f004c5ca8b870bb62e3c20080630aba2e444e688370b1a2d9c17c854700be140421e812b00ce2e1c4e6848b172a07045c782f908022cfc1e383cb07120e0c18f842506a2087c56d804e80cf2e2c0e582a316d20f2c1fe855307c20c7c2ff834b012a137c1d74063971e2e54001854700260a6c0e9858b10ca10ec12e816b02de09bc13283a913ce2e94505806517161e6c5c782f90802017c1578b45069e2b4c277819d032a049406788d480371b9c2a6401584aa37bc68c8b871c0a2c341fb823504e5000e5c980151716072c5c78401002600545c582a100be06bc5c78087002a004c02f84011722244c59a8a0117160a84031800300362b4c1578adb14b2293c0c7839f0b2a02940714063810e00545c88b8f0026017c033806308022e2438782f916c628045c582a1172a02740098b8f05f22e1c41b808b0e1e28045ca8b350a8e2d8c5c586711376024411e8125045e0b944ab80a50baa14ac157807d069d02762c587b30a3e149c0998adb0432020448e81c881232e3c17c8b9515a608641b68081055e0014164852115b61b8c52c8a4f08aa0cc40c780cb0d7e1b22045cb8f05f228046068abf0b821ee41a5831f0795021e00a8b8b038a2e3c2008013002a2e2c150805f035e027c5ca8013171e017c500806316c610040438b890e1e027400a8b8b054206bc0e2892500c6004c5c7805f14022d8c17c840107b6021c5c4870f01162e541668b35002a2e2c150821905ca0294048807d0669027e5ca8013171e017c500806316c610040438b890e1e027417c83db0116155400a8b8b043208041288030813b2e3c17c835b13a22932048c70f0dc6060417b899d0d61022e5c785210dc624d2043cb8f0802019c0318b89181a17041be83d081032e3c1b6821901620d4203ec547171607141b68133040209bc132817a80c7019c5008fcd171e1974009801517160a842bc83911bce0a040ab8dfd00be34bc7d48ec71f2a2e5401c8e27038a273c1a08c5305f2100442f8b891b320294050825501162e4c78c8def166a261c7028b0d164a1b340318b8f05f20f6c1a6406397223c0c32c8bc302b2018c31e8f0d1e460d8c03e801b0266227423a85470876021c2c5851d1e8602444ee407d9726196478c815906c63f347d48ad3055e2b6c358859514ba25f44ce88591e8611d2033c013002a2e2c5ca8113171e139425b82fb0542017c5c4840111462f4c28b80e506b62e44166855507b602040338219024a027403e406797220bac1bd806680fb01f45ca409d88020a8402f8b950952127c049809f058a2e42031cabf140210ec2e0806281172e3c2c88b6105f2217c44d816f02d606845c784010f66011c4e38a64802b162c00a408390ea14aa00acb8900262e3c5c3808301161e8400a88370ae5022e5c98b8f0b622e440458b8705f2004c02f84011136021c1e983ef0536074c42f80a5078e236c4518a010106027456d8a5c813b2e1c2248a01166e1dec4ce89ad11ae2874361840d18d225141268a18812302945c782f901760d441578adb0d62267452e408785362b043ec88fc81072d8c5b081d305f201de061807396de1eca031c16f02d605cc1d485b88027162c00940398502002a017c4b705f60b241aa83348027004c01c802f172a105c2aa8b8f00c605dc0bc8377061223e4041849f0956100457a82cb0bad018e01c802f172a2e3c18840498e0209ac281402f802600e45ca8077170e2e3c01c8013005e2e54024842100c62e2c5c4833b140e1b9459b8b93124a01cc01c84a9009101ce56d850303a20ce414f88a100e6102c12c809d050e12f430484b30c8e05f42e783d5132605a203bc1d305c5018e1858030809301240178b8b171e00e40098b890922018a039cb8b0dca102c59b81d5039e1ccc10f888d077a1d940e888a10dfd018e1858b950aaa12dc1ed861d0e0a24dc4ee811f172608ec1bd837f05d6280414f8bbb03d101265c780390616004c018c401014d00be01c802f083e2e52017cb8f0072004c5c4802f092200c2021c06917660862018cb8f0072004c1858401014d00be5c481c506162e542aa848f059a12dc1ed861d03861c1449b823b01220a1c5c986c9166a223444f8a711402252a014c3fb0795004e014802f172a074c61c8039054e2e3c270840107120e1c47c847b08fa004c28c402f805e2e2c018803900522e445ca8b9317122e3c5c380491376107c2a381d3142e1b945ca841f05f61c1456d81d3172206642a3826907120e1c47c800700c6140c167829f1812215c3418765073e223437d80730c521174444811f075100c60178b8b0dca00e45ca8029083e2e243828adb172201240e98b930a8e09a450b88530d061d940a48b8b10a62e1c33888370dca26ec5ca85471472308410f85cf075200c408f807308b9) (q (ReplayFast.packedGroup 6 0x28e5c388410e0a2b6c051844f1452237428840f9972218d455f80a3108a181a06ac1f301aa117200fc58b003e0e2c3178401171d007e5c8801f03c62e3a00fcb8917262e2c2c5829703be097407c8e270722318c29189cf032e36646fe8f191e862e4432c8b8710821c143488d2f1e0603ac5ca8f95171e197417c8b830f66013c6d6835f015a111c08b83bb003e050c7588abf014625cc227832514520ca446e8933025619820a1cd191f2a2e547a1844d02b228340ee89d51e461edc1a2860f1a7e34f44d9868d10b2187c0c082e70bb22b8c09a401f8cba2e1c420870501d62e546cc8b910cb21a4431a8f031a320de400f8abf14f23ac42268159141a07744ea8f230f6e0d1430789e90c0208c4065833c81f32e4406981e3171d034e5c88b13170e21043828adb0c6a0d8437883790e56007c4468abd1566050c5ac8afd090603e45c38b910c6a2c4c1bc86f1074206140694143962628046128aa103521e640a180ae81f31754025815101f1030e50180c30b2504d609a818e830b2e1c42086bb0e62061410d41958c82190c0c08195051907765ca8f9503b9078e5c389bb07ca162c5c141d98e7607620f0c86b0e810776320864303020b9c0cac5d9031e06542668fa910ed07265ca8f930b3a072208acfa9022a047460d84ed1f2a07220ecc73f0c46063a0bfcf43141a3c640bf41d797122ae40c441d19e862eb4535414f963a053a0c4cb89111a2c6c10d417f82be3c8c0c789d502fe21dc1738fc1031102864df80a083931f0c301419d831a2f0c0ac8a0d06ca17a43db8f2313aa29ac3e68181033a0b9a0d8ca6b0f9a0604146819d8bb216740c74199831e17620a5c20f04160824108814a832b3f1c22d418f9f8a116a0c6cebb088106267e6880083033f342fe417f9f9a1d3a0bdc4790c0905ce5f187a282df11e43d1416b910a14ca0adc2b1171d020e3c58082805f00bc0ad414f96aa053a0b4cb350ae1059e2c585b080132d740044147957a051a0b2c40116f5002656f8008829f270c55a86c68157260c5c8890f13762e244208635164202ac55c813d146e17443958165042e22a40c4413b972a10645c782f9080213ac02f8a6508860c7418b831b141210440e18619027611942228534828b243c5b440af815e2e1a09fcb8710662e4431a8b21186a04f45b989fb147d04f65c88b2116e100ee0e98b8f05f210040f1805f053623f42218639063a00ec374842d0a7d04e64648b9113762874314816682672e2441b88f1159a2dca089c6b91721043e38286bd0ed63152050c0a1042d04265c88b21123225b2080c14f04b503ee5c581df0abe04fc027816f133d02d65c5855f03be04dc4e28b8f06da0a5c37e840105f2097405a844303ea07ac235805b027a18ea07cc68f0c1503c61c28901139103ae5c48b9115722c8400f40dd970e273431b401f972218d415b82930741006600c801e81a71fc4160402985f20f5c01440cf9d8e14f2066c8f90621030e5d180ae81572e2442080aa816b27145ce40af8b9e1fe2055c71113d5029e20084228147176c4208abf0e0a06c2050c6df0ad5027e02d8422813b2e2435a843c8127227c45340918b1e030a040cb9109060202045c29b11fa095a043cb8b0c8e1f843894083967e1b9442987ac81030fac378407d94de15641b3407395c63e4a033c89f011d018e0c38c2a80bb1af42394051850e20dc12c4035861600d2027c387071223f421d40118a8e162c0088538808f0b0c21080068037217c20080468027161c20f85368007000c5ca854708321214009829b171e1bf4200801a807709940eb401b971e017c1a481af15910056039889a80232b041c4856480072e4c2c58b891b322e540098b8f00c616c45c880931f9a196400a801b05f2100402f8b8700062e3c2d88b950026018c00a801b1722024c17c8401170e2ddc2a3805f00ba00ec10f800f0022013c5c386710e1e20dc5c78401167e136442f89cb0c2210442c980a500f9013e5c582a10aa61a7443280a5170e19c43878b8f106e104456d80cb0cfe122c2c98aab0cca013c55e8b2f167615d2001cf4307fa0f1c5b483cb07120e1c78c8067043e003c0018dfd1bf62cfc26c821d0d3a164c0528213171e0a8c2a388fd0822034c56d831d06960d4426f82af13fa165452c8493127d000e00783e1171e000c2d88f030cba3b1c75883911bce00e41408d2f04aa21bc3c087850a9e37bc17c84010026017c7d48f95172a381430888fd0822014418e889d0696098c27784df1786193c2624067870e0e245c782f908022e542a38013084a019c1d4811f08ba217c308812d0856020456980ab003a0b4a03ec0cb009d01765c3806300262e545c785b117221004049854700be0e2446c805d1715013e5c7840100be2e1c33f817f0d260404048823d010500ee031800300262e5400a81d30036151c5d28425077e0ea408f845d171e0be420089cb0c2204b4040836d00761f8a00dc70f171e2e1c41b85db157e16c45c88093038222dc54d8adb15b900565c48d99170e018c41b8b9500262e3c2c684010aba2e445b382f90a8e017c00a82a103960a8c1e383cb16ee154c6358865070e0f84033800f105223f4208805101960c7433e867f06960d4404a84df0666041410c8559015e0ab200ac04f170e018c41b8013171e000c2c684010aba) (ReplayFast.packedGroup 6 0x2a54541802900d22e3c5c181e30f66025c09f8389070e04ec0cf4069970e20cc56d8719172218d44298baf16be2a545ab84d90dca20e43b28141171e078c0cb86a1042e069c0d485850df500a65c3829280032e4c5c8858b171e0be400089170f6500060008029171e002c5c38b910c6a078c0838b888003002c5c98b8f15b600040548b91140606f416f887d11620b3c53c82f90f562e545c581df0b160a5c2008b8303c61ecc03480990a8e032c1188331008602ec03a851b045e0892014c00b1692162c5c98b8f00520be456d800101522e2c0ef8b9107ba2e1c38c8833052e10045c181e30f6603c41f086a101320e2405280cb02c6275c0718b950d2e1a54081805b0a8e109429d85811436240c122812916be2d5c082412990562a9442a80dd07d60b4413e40f196922e1c2d680f10b26065a054cb870cda19a42c98be480032e2c5c9800b17220f745c3863515b6162c419830f02522e3c42f84011706078c3d9801b139602945b483870b5a025c3368817027a164c0cb8901171206a409d88570df600044bc87690db608b204bc4011722272c187858b00361ecc1c388fd174e025c5c183e1052e219420381e307fa077c1ee86a10132032c4708163141210445ca8425025a14ec5698043143602a413e405983be29bc2988389070e109447e8058816b2e445c38b95016a2c843954129861e2e1c5c8863500161c6456d858b172620cc5c7840103c62da4094866d0cd2205c2c98195032e24040d486fb073e2eec5c44129861e162c0058b93171e10045b48b9103c62e2c0ef83dd170e1c6441986a1013204a40b18b950332281c5018a9514fe164c29d8b490e6a03fc2a3882b014a160442a884f020906660058b9317160c3c5c78b9103c62e1c31a8833147e02640b18b9511c2032c350858b0f6610045b4829703be1c6456d8199103224742a38231008608f41cf86fb059e06b403a851b045e22920cccb951722026409488e1170e032c31a8833147e1a84187858b16d2077c38c8adb0332208c5af8b57034206a437d897b073e25dc15c41a19722026409488e1170e18d44198a3f0d421c6456d874311a2233c27d85e709f206fc16a859907e209ec3ae83970ee21db41f580f103e217cc0e68c2883330c3c5c8882b123a2d2411881a90309065e24d8b88832b04040258760830b221c02141638b1610045b48b9103c62e1c38c883301d504165c38b910c6a0f2c4c283e10d2e04141228080827b2e1c5c8863509ea24040b1813c82df0d9406940af8cde02ba0a8c3db17062e3a0a1c9ed056904d60b38b8e822b2e1c1ed8114807f0eec01f411585f227da005c00b02ce2e3a07cc1b7031d035656d89ed0d35034e0d88b951f2a0652061c8c7157502d65ca89ed075902b63208198814705bc578817a807f056450681c88017162c005401f972a28e420c88a1167e2b6c01f82df114e0b3c24381c28017074c5c38b91001626ec5c98b89003e22ac4c180c311562e1c4c18a1d167e178c5ca890f1376210456d863514ba00fc4d789a1015e28fc4f085c71472228401282cf0832229c4ba821b14e6070a00fcb891726002c5c38b911376243c0698d19097636642f18f95172a196442086911a5e18d47818e2707222e2c6fe8523032e273c78c8b8f1d8e314c32e811701aa36b41af80ad0a7a0564195801f140a280c5d18a3f0ff63ac443f87b71e460d8c0ee82ef0e760ed43078667154e187c0c082e70bb202d409a401f9712002c2f18f951e062e445c98659170e26ec48780d3172a2e2c78c8e2709760e440cb8523139e314c08b8ec70d22366406a8dad06be02b429e8159065637f40a387051a5e2b6c59980a301f22acc7588b951e32389c68c8b871676304c597804f17ae36b4307896b003d03e65c4800b0bc63e547818b91172619645c389bb121e034c5c58f191c4e346425d8391032e148c4e78c53022e2e3c32e8ec701463ac45a78bc302b20cac3828adb16662acc6fe8d99028e1a44697863506be02b443f87b71e460d8c0ee82ef0e760ed43078d3f1a7a134434b86950d1a02044ed8a35016a045206acb8f08020be414b825d0932017c15189cb009e068404b8a6f17920d2c2ac83591205007e1a280ed076a3c8c39d836305de0772005c58b00160e2c3178401171d002e0e9839117122e4c00f8b8f0b160be43d984bb0756002c5c388410e0a2e440f180eb1f2a2e540698d991706100432e8f191e8619643488adb0c6a3c0c713804f1b5a0d7c0b589cf068203e45038ec718a6045c1dd854707f2050c68c8dad06be2cfc32d86e5170e21043488d2f1c4e2c344b586af1a7e34f42688dfb0d1a087406a8061113e17dc11641438a7a056450681dd13aa3c8c3db887f1d622afc2ed8c15070503565ca8547052e157c06a825c81f32e243488d191726007c5c7858b05f21ecc25d8391075636640278dad06be05ac0058e27139e0d045c388410e0a2e440f180eb1f2a2e54069865d0cb63c647a186591a5e3c0c7638c53022e0eec07c889f01463ac45a78bc302b228340ee89d51e461edc43f8b0d12d61abc3008dfb15c6045207cce2717121a445c9801f171e162c25d8391075605ac4e78b8710821c145c881e301d62e54069865d0cb63c647a186591e0630043cd80f91d622d3c5e18159141a07744ea8f230f6e21fc58686b30d5d)))) (q (q (ReplayFast.packedGroup 6 0x2c5c88b8713da2e2404e870f106e176c45b8adb0bd9002e5c581cb0022002c01d88bf171200040018adb028500ee027858b087e18ba008c0010022000c2f18b888023162c75883910002379c140815700721e046fe8b8b0af201cc2178065172600447818b8f0cba00ec5e18ec7169d00ee000800b1e32100417c8b910cb22e2c0e58f431e06000c4f68b8717121c3c41b8ab903c61ecc5c18adb16d20e241c3849d00762d7c5ab88291f52062c0a98bbd007e0e7c089854700ce2e1c02c824b01960e2c3658a3314621ef2039cde71612202413a406580222d8c000800313da2b6c34d8b888043034c18c8fa903022b8c1468f93015900467818eb1072200046f3828102ae389c4e78b8b0af237f40058d99018e2024586844d00721e042178b890b160a540e58f431722000c4f6859d15b60ad41878b930cb2042c00880011716002c5c98adb000627b45c482b5061e1a6c14a81cb170e2bb457d8b890e0a162c5c8804f11b62dfc4788c048023004478c8159141a0d9403b8499009e03ec76283c904ba18bc7d4887f07c2099420181c900fa1eda008c58b17163d0c5d88a0d06ca3c6479189d50632060417385d9031e29ac3208fa900223e4a005c001000627b45c7800b004229a4234858d02ca0004001800b15b6008435388df11c21c644f68b8717222e2404e8837091617b2010c001000600842f18b88804300845c780650b1a0592032c001000603545c440219e062e440008b8b0af20e446f3828102ae37f41ab8809161200e41a08eb1085e002c5c7865d15b6000c4f6859d170e2e4c32c8b891b32071c41b85e305c2127455c8691163e2b347a1858d0836033c0b98d2f004200045c7865d171615e468c83911bce0a040ab8dfd06ae2024584841b00720d042178003019e05cc7a181cb1b5a16745c38ae30abe04dc7c98f190caa0eec0ac8a47141a0d1430f87b703023c8c17389d5015900867d48f1902b228341a187c303020b9c2ec818f03a21edc763887e80330c640c082e70bb2063c535864100e63ea2005c00b00022b6c00189ed056a2e22005c001171615e41c88de70502055c6fe835710122c2401c83411c4e2c342238dad061e2e2434880210b46002c5c9806511ba237c0c68001171e197400189ed0e0a3b1c2f486330bc63d0c2c58adb0d362e1c00c8b911e063c6432c80a3013e2e44000800315b627b434d8705170e106457184b115fa01fa04fcfa9033a2bf4576807e812f056c0ec407f84be0f042f640658002000c5c485e30b160c3c5c7803100022e2c2bc8de71bfa0d5c4048e27161a2e2434880030bc636b44f6858b0042168c758834507220a040ab8b09031a2e3c32e863300720d04223830f00163c640bd8b931e862b6c34d8705038a2e1c5c88f030cb20a5c3d981e30716236c478850b16e62bb45718ec71f520672005c0011712000c2f1858b061e2e3c018800a803300045c780030b16178c018400b97263e4c0008b8b0af20e446f3828102ae37f41ab88091612389c5868b890d22000c2f18dad0042168c0c68f4300720d042238b8f0cba2e447818659178605cc1dd80191e063e4c00080030bc63d0c4f6858b0e0a2e3c32e8adb0b3a2e1c46e88df1d8e17a43db8bb1141a187c0328b91161e118c005406583020b9c2ec8f1901f100667c9800100062e242f18f43171e19745c585790722379c14081571bfa0d5c4048b091c4e2c343488dad0b1600842d1818d00720d042238f0317862e4c5c8865902e60eec1908705061e07142ce8b871d620d140768bb1141a187c14b84010f66078c1c5817f11b63ea4478855f0032044c00283708017097c2f64001970e002c00088070002002c5b38b890e1e303403f8b95171e0be403287930f2a287454d8a7901520b3408a85a914ea0e8a032c13500162e240008b930b162e3c17c8b8b03be01fc5ca8b910b520f740658547013e282404b8239075214bc0328424812f2e245c7809f170e002c0008b91172616a42e78b6710be029404b8593143a305a054c00b00022e1c5c885a90b9e30b204fcb87001600045c885a90b9e051c338883313f22e4c48789bb0e1e1e4404f840110aa2b6c0d28b8710662e4431a8a3f053e1c3c2cf8621014a029c07480610d2e17dc04081bb04362acc3b88182813f164c04cc49b185901fe0058719170e00045c98b8f00fe059c5c886351376243c0f040978ce2189c493859e80ff01fc0b38b8e80ff002c0008b870ce22e4c4198b91021218d42d489bb121e27e4590814d0de202d45578b87001620cc000814f13da2d9c5c98719144e2d2c5a4879080eb046403f850f08b9012e02581010ec501a6200809e807f3e4c085803e8003162c00083db06fa0f345c740298cbe13da000cb930002162c5c88917145a2e3a000cb93170e002c5c8800109b22cfc372885307ba18d438c8adb0b1600a433680a90b260c3c5c78b8303c61ecc0cb813f07120e1c4808a39114206a409d88a70df6218c3b2819b073d00a65c98b8700162e4400084d90c6a162c419802900d22e3c17c81e30f6604fc04c8389070e032c03a84110472007c0838b8880eb002c5c98719170e1364372885315b620e43b281270b2606fc45885ef01ba1cb42b4401f8b26007c10b4069947e078c5c7402997221c645c38833175e2cfc372878b10a60f7456d858b061e) (q (ReplayFast.packedGroup 6 0x4e5c58b8f00fa0a641858b8900522afc01881df172622fc0098b8f06160f7c1a64013972200ec48785ab038226dc2a58c231266004c402853b07120e1c1e188f903661a942578297018a2d9c61f8959067e09dc079859314921072014cb8f18a200a45c782f9171601f40ef803715b62e4c5c48705189e269446488c7132a26b44ce802f0bc62e540268b8f171200bc2f18b95005226744d68995118e23244d28c4f1716077c5c98705030e304c1be838917220a5c62c805b018a2d244d8882b0c5603fc034895f084a0e4a026c05f009a0a5c1798c590712016c0628b49136220ac0f880ff146a029405380690ede016403083a9084a1d8c1b78a1f00ea17ca02fcb9101120df42a28a5f14162474181405b8ca62e2a017cb8b171e0bcc1c48387129900a65c78c511d6200345c782f90cba0f8c03e803715b62e246cc8283189636b41c68dfd17163c645c987050d22020c5c88f030cb2051c01785f5172a3e541ba805b00be2ff46188b671a5e013453c8ab3140e22bc1798bc7113a195c217811700ee143c2af80b71f520b3c03f839f12f225f45a585e10fde17ac014407f97262e4448786591e063c647638b4f1786056419587c303020b9c2ec818f02be0d8c79187b710fe02e468d89bb0c6a1bea03bcb9508c22e2a02dc6531715016608d811105f20f8c0c9835514f201dc3f1402f97122e3c5c583e303be2b6c03f805916ce1adc5ca804d00b600bc53e407f97162e3c03f402f805e05dc097408387c60be41a6407d97162e4c59a8b8f04a628045c4807d17222c4c0418c5116c22324061408394022b6c3828083172601f45c883dd00fd020e1528c5080ff016c2dd8a7c80fb0be41f1834c80ef011441e4073898615da033c1d501cd01962c480cc80b7016c3bf405f8cea19cc4c5809880b3281c24d883115b61c645b38589083e12a45ca86b713fe2c9c3ca826d0b5d015e1f984cb0af61502012c90f16ce214c3c587d30ce619d4380886311560e3c04189e1143a0092027c8bf101500ee55f803100762e42025cb890d762b3a023c61903ce13ca021c76f181e17ac05e403b936e114201ccabf03822b6c5fc403188a62e2200fc85109a900665c587e10c8e021c155870c802b05b46d68b891b321a445e386ae800f00845c98019000e2e1c4c18b91121e2e2405588ab002a287400f40198002163c0a88b8f0031001e0108031000e2e2a010c167171d001e0008b930b122a7414b8b91121e2e1c4dd8635171221040758b950a8e001c0008b930b122e540b48b91121e28040108b61128d001e00983c3070e0e2447c8007171d00c60188019171d00c6269800080432e542a38b931722244c000858f060207145c38499052e16ec0bc8261075207cc5bf881f0515006e53186d8800f000420f8b9317220bec0a28b87000e2e1416782c9147e06141db401980022e1c5c98b8910821c145c881e30b120bec200814501d62e5420f8adb0c6a00d42e18019000e0c8c16782d100661bec42b8b190fd618644bb8979111a006c5c98b870002107c17d8589000e0b24200870503c60a5c24c812f00860edc33d88170baa043200dcb8b0dca012c3b2839f0a5a0ada00cc001008e2e1a00acb87137602ba005ca9d10c5000600082f9171d0006000800b0006178c5c4400b80160f6c1a68b8e8017162c5c88b8f0802005400c805f17262e24005800100062ae44f681a316be00e2005c001000600545c38b9100162e4c59f8b8f0032017c0278401003608f42758349088611b45a2847b06ba14141c588e517a22cb200cc0010006002c5c8801513da2e1c56d871910a6052441c8b93167e13645c482db056a05040508385035600ea00acb8f08023c0c5c8865d0002006c42e8827047a002c00189ed0b3a34641c88de705022e1c71380150b16170c0f18dad06ae2e4c78c8b6902ea2cfc32c8b891b3200841af8ec718a62c3c6238d2f0062045c42b801909a218043a58092809f2d8c2d3401b80362e2400085e3000500c62f88030807f12cc59e401b8d46006a01ccb87001613640008003157220ec16d88370e1e2cfc4f686e514720d1c48080a10b422fba00dc001000627b45c48ab900162e3c00d80150e1e2e4c5c38b91107620dc59f84010b162da4308885f00ae2b4c05282af01822b6c5f38c0114b2081c41487e6802b162c00a401b97222e240058001000627b45c38adb0e0a0ad45c98b3f00360b6c26c885317a200fa00dcb8f17263c645c886591a320e440008de705020d5c437803917121a446d6801b1b320d7c2f885c506822b6c00189ed0d361634200865d1e063d0c2ce8b871c4e170c01883fd021e0f842238655022e34bc1cd8ec7033a00647d48e111c26092447586fd02a900fe41c814101420e14450803b98020322018c4ad09d20fda00dc03b1726002c000800317122e1c4898b0f12a2162c0e98b8f080200c45c187b316ee008400d86110116026c569403b97222e3c2c5803080432e1c3958001000628dc0e98ab900162b6c38286e5111a043c3b2895b053e236c1ff40198722379c140864b10de273c7a18019073617a200cc53d02b228341b287b71e46275418c818100321634010803b0519006618c818100320b9c01dcdfb012e1762008c9e3114d002e0058b890002178c001400b80162e3c17c858b0061002e00880010006) (ReplayFast.packedGroup 6 0x1843b0876f073e004c2d983a10a9623ea009c997132a2a92007cb93071200340e9826d0b161efc3e484a5051e0a745c580210472003c012842d026200a41f18719002e004c14486ef172a04ac5c7840117062d9c0208033012a0234316802315b625c450e879f0d0101065c780e101de2582019c3e304da16fc63080de80272e24009858b001a09b43e487bf053e12945c58021004a074c1c4800f085a04c401486fd0e320f8c5c9837d17220e2c022876f0ed61db43b8804b08120f2c004899313b22e3c0198b1700820db2025c58b001a09b43e487bf053e008401281d30712003c216813100521bf438c83e304722e4c1be8b910ede1dac1cf8b8f08022e0c1b6803316ce231406c8139131101163e4871907c604c45c7840106da00cc04680ef044616fc02288f280271b9c012858b0f7e1f2438c8029053e2e3c200801280832dcc06c401787c629e45c4854315722afc5ca8547002e047c207803d98220dcc01e4033971e04c45ca8547002e047c14485b704321b9c22c80b30027004c2214029971e0be2012cb8f001a162c2528b8b17262cfc3df829b0f922ee4010800f04720a7c1be8b9107120e2c1c381d304da314401287c917121c645dd4025804a2e2c5c98b3f0dca0df45c8838b15b61c645758149113e0e7c56b821b132605742d94025972a10942a38adb0e32047c01b886316ce28742cd8095073e2b5c5a98993186e07b2010c3a9171e13ca00dc03300062e1c5e88b930002161c0148b8f00420e2400d8431004a0e2c0208b911532078c5b981130a9609a41634033808200845c98b91171200a40008587009e2e3c00d8a87004a0e2c1c38003170e2a7c54c84890526078c0ed811317162cfc163402995b600945c9800313da1ec200dcb8f004a00841c5804f008200042c38003170e087c02980331712032c244802900b2006a014cb89150e017200dcb9103c6000c5c98b87073e044c2d98121113e18a459687d5036a2cfc56d8b8b052e006a012c0010b0e013c214800313da00841c5804117222e4c5c38b8f06222e2419081e300b2044c5b981210a962c3c134802507f1008600080411722013c01481d300420242014c05917121c1400180410002161c5c783a500621d2c4d289ab170e0c3c5c88b7f009e074c5c98029074a2e442c38b7f161e2d6c51b8b731026012c0c4402980520c8402340598002161c02781d300062e1c54f805197120144478404f808200040bb817907522e3c1d28031000205dc0bc83a902e22e3c1d289a500822e44135800317262e1c02780010b0e2e240e98003170e23c446d829f052e2e2c56d8148809f013c5878a3703ad013e000858703a605dc0bc83a900522e3c1d289a500822e440f18b8900062e4c5c3874b0642011a018c1110061012e53d8682808f2e442c38b730226152c5e7889f00c6279a020c167171d00960008a87000600045c3802502462a7c0c4402580061d2c5c9821b004a227c2af88a7171500ee04280d101fa2e7a01bc1cf127a0852003c07b18c9000e0038002806b12c416e403197222e4c4878b871376001c001802f823a048408940298002107c2e5402180022e3c0728b888037001c5c581cb00062e4c3a5821b10f2006a003c007171d006e594808f1561001e00d8b89000200845c880e5000d00965f68b9280370004451800680330bbc0b7401586c63c64791400d8b162e4c01b8b89001a0054202870504f22e3c312889308022b6c5dd85f7053e01840338c58802b003411e803717121c145c782f90032005453c819306de2b6c5dd85f7053e018420081ae80332e240068b95003600dc5c4800d0e0a2e2c0ef8019080a09e412e829f177500665c581df001a08f401b8b890e0a2b6c5dd85f7053e018462c80410a160adc5ca8a79171e0be40c9836e802b0be41f18b890d761dac11e870500960adc1488045050e035c3f1401395b60882006c013001a2e245c7801518a22e4c5c881c117122afc0188b3f115600ec4878147136e2c646118ad7100a268c57080f70ba600a200acabf176a2b6c382837d0fa20c2c40685e316662e542a28a0a801b2e3c6288b9317122e3c0098167172219647818eb1001a197401b870515b61b9400f8b3f0cb63c646d68d990506312c1e786910012009417e890f028e34bc71388af178e05ac4e7842f022e00bc00a801317262e245c78167172200dc0128652802b37ec00a8b0d089a056401a82f3070e0e2459f86e517121c144f685e315721b0447c8065008e0064102847f137a2ada01acf950656013c5c98167172200dc56d870505e60e1c1c48147121e009459f86e511f20194023801904ae0a7c604876515ae00d410d404f809e2acc763887f0f6e3c8c1b181dd05de1cec1da8b751a3626ec31a83f501020a7c4ec814a809f2e4c4878b3f0dca2b6c5c48705009a2b5c08d876f18d20afc41e404d933a268454d4035874e2b82017cb9105e60e1c1c48b3f17121c145ca89ed0bc62ae43608b210ca623e40238019040a0c9a014cb89157e0bb2009c029171e01f45c5801318a22e2455f803103be2b6c5c9870515aa013c5998b95132e26bc4d089a9140e0da45c8803b073e308c5ec83d5100a0f0c05286450fea00e403085d30321004e0148b8b00fa077c5c78b8906160a640098bb507b22e442d5841f0a7600d435284af10cd))) (q (q (ReplayFast.packedGroup 5 0x1c045b38ab915590036004800500022e62005c167171d00265c88167171d001e0be8b8b028a191c43040058b1600141798b8e800b0f8c006826d001e001403783a9004e088c0158389005a145428d8a07070e2e2413588fd11f22e4c1be8b910716074c2c58adb171e10045c18007043e2e3c2f18b9515b60f8c5c982c906aa0d3c4768337055e22645ef8039009a1894264400788da178c5998b95112a2afc196837506de10e41898071047a22ec54586e5167e002c121879b15ae259c39340058b1600146288b8e800b00340e983870712003c47c8b89002623f42f18b950a8e001c00b808d012a2e4c2c5826900ae0f141e18adb07c609ac5c7865d06da006400e8005059200541c38389001e23e447e8adb171209ac1be8b91071609b42c58abf181a01341fa862500120a7c5c5804317762b5a00ac8ed032601cc1d48a7900da2ccc22e88bb140202c40358535069e2fec06d8061002a2e2a00ccb8f06da0e1c1c4800f11f22e242f18b95078a0f0c135837d172208641ca836f00aa2afc1a7804d055e2a040604015951620e2003cb95000e049422e4009878a0f0c1c38389001e23e447e8adb1f522e241358b9306fa2e441c5800d04da379c2c58e2707ea189414f8b8b1bf62eec431800914721b94186821b15ae0e7c01f801f002a191c4ec804d0de20aac0fc8846802f162c00683870712003c47c8b890bc62e542a38057078a0f0c1f181d304da00dc33181fb00f200ac01388ef0256088c06f85bd01ea0b245c7852106da23b419b843d092202fc1fa803b0a69004e00783870712006400988f90bc62e22009c00d04da00641e283c300260f8c007838707122e5400b8547006e009c11180248033162c6288b8e8027162c1c38389001e004c00b8b8911f20f8c5c785e3170500565c9837d1722196478c8ec71b5a0fb46cc828317121a44617886f139e3c0c4048b0d0a7a05640ba8785022e1a7c4cb8eb1038e21fc0dc87b7076a3c8c00a873b0031005e1ce8b948027004c17c8b8e802702341f183870712003c47e8b8911f2162c00b83f5002610045c7401387120e1c010809504d60e2c1be88530046151c0fb8b951572004a011c26b06fa0e2c37e8b8f06da110c01583a900da004c55c88fa80432e2c0118b8b0abe07bc3f2802b0041008e3d28023004b2e3c37e836d11f6110c036802b0751008e56d82e0802f0234007838707122e2413588f911fa0df41c5826d0b160a7c1478297053a2e2c00b802300da0ea401580208047023404a83e300262ae444a8abf172a150c1b58547007900864b08b8e802f10045c7401397260f2c5c88b8f0dfa0db456d844312d2) (ReplayFast.packedGroup 4 0x1c008401d88520c4401a4019971206f437086db12020e7c2d98629042e1c0c3a38c3c802f2e241348ab90a9604ca008c74b00210056002800903c61004000800b070e0e2447c858b170e2e24244800f06fa2e4c0018301053e0a6c14b8b8b167e1b94003874b0021004e5c4800317262e1c55c8adb17960622008cb3f13da2a742858010801f2e24002800100160e1c1c488f90036000c5c98009037a074c5c3858b09122e3c0f1800f000a000c5c38bd0801f140c0d98051053e2e2c37f86290c9228fc0b084b880170014000800b074a2e3a005c0050036000c5c98009037a074c0008b870b16003c4518b89002a005c00c88db18320a7c14b8b8b0dca002c3b787670da200741cb400b802e0054002800100062e245c38019183217745c98009121e002c01883010b162dfc0e98012803b0ec435a8b428033005c00a800500022e4c004890f001600c41808b870b162dfc0e98003052628ec009c74b0025005e3828b88802b00145c48ab90005004e0238b0f16e5003e5c7800517260024487800b006200041808b870b162dfc001800d17122f44380874b00262b0c563800f142628443de8a7b16e62d2c341400f97120014001801b001d004e5c48701000a000c5c38bd10016000418080090b162dfc0e98b9302662e845878046801f)) (q (ReplayFast.packedGroup 2 0x2c1c3838911f2162c5c38b890912003c1c5837d0036000c5c9800903a6078c00a8257001a0124003802f003200742c5800503a600240058001070e0e2447c800f002a095c5c4804903c62e1c1c5837d00062e4c0098c49002e2b6c2e6400788022e1c5c4848906fa000c5c9800106022e2c59f86e510a6) (ReplayFast.packedGroup 0 0x5c780050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000004000000080004000000000080000084020000820100084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000004000000080004000000000080000084020000820100084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000004000000080004000000000080000084020000820100084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 44, 53, 59, 77, 86, 91, 115, 158, 175, 206, 231, 235] 0x88000004000000080004000000000080000084020000820100084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
