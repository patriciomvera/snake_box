import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1576a7290)) (leaf 0x14227c4b81f)) (.fork (leaf 0xba14426845) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a6ed2a4)) (leaf 0x1622a453889)) (.fork (leaf 0xe616c2b853) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd619c31823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1656c3584)) (leaf 0x14227c48821)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfa1742681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744688b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xbe15c29817) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 47 6 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 57 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 51 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15e6b5568)) (leaf 0x1be2fc4f81f)) (.fork (leaf 0xde14427847) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13224444809) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1568fc)) (leaf 0x1622b45588d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d432835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0xca18c22825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1141f5)) (.fork (leaf 0x1422644b889) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x16f6d729e)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xe214426849) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61dc39863) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x10d18f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x87)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 49 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15aeae292)) (leaf 0x17e27c4b88f)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b617c2d853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043c871) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1816fb2a8)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439835) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c631461883)) (.fork (leaf 0xd219431825) (leaf 0x12689c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1696cb594)) (leaf 0x14227448821)) (.fork (leaf 0xe21442784d) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c434851) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10f1ed)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f470881)) (.fork (leaf 0x1422744d895) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 48 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 52 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x161ebc576)) (leaf 0x14227c4e899)) (.fork (leaf 0x19e13c25847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f22e45b839)) (.fork (leaf 0xfa1742d81d) (leaf 0x120890))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d638c5586b)) (.fork (leaf 0x15623445883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2b3)) (leaf 0x1da2c45688d)) (.fork (leaf 0xbe1642b817) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x151872)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xae15429813) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(start h 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1596ab292)) (leaf 0x1be2fc5089f)) (.fork (leaf 0xba1442680d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b61742d84b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043f879) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17def42a6)) (leaf 0x1722c454889)) (.fork (leaf 0x1a61cc2b853) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1686c929a)) (leaf 0x1c22844e899)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2781f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1622b454831)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17627c4d81b) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 48 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 58 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 52 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x160eba296)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0xde1442780f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba35462855)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742d855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19226444809) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1578fe)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d42a835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1131c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1508f0)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1a214426811) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b855) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5702e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 50 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15d6b3564)) (leaf 0x1be27c4b81f)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0xda1ac3282d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x184f022aa)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa324628c3)) (.fork (leaf 0xda19431825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16c6d129c)) (leaf 0x15629451883)) (.fork (leaf 0xc214427811) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61d439863) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e895) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 49 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 53 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x14c8e8)) (leaf 0x14227c4e821)) (.fork (leaf 0xde13c2580f) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742a84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15626c45883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2bb)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1ae1642b847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1776e72a2)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xb615429813) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x17a2d459835)) (.fork (leaf 0x1b21642b819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021f43d875) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4d897) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 56 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x149862)) (leaf 0x1be2844f88f)) (.fork (leaf 0xa21342280d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b617c2e85b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x153876)) (leaf 0x1d22a453889)) (.fork (leaf 0xe615c29843) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619c31823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x165ec4586)) (leaf 0x1c22844f821)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xae14c23817) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c71863)) (.fork (leaf 0xee19c2b837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 48 0 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 51 7 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15eeb656a)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0xde17c2884f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822e45b899)) (.fork (leaf 0xc21742d84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19224444809) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x188f0a2ac)) (leaf 0x1622b45582d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10e1c5)) (.fork (leaf 0x1ca19431825) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1706d929e)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0xc214426811) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1822f45689d)) (.fork (leaf 0x1021842c851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11318f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1762d459833)) (.fork (leaf 0xc21642b855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4f01e)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 49 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 54 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14a8e4)) (leaf 0x1be2fc4f897)) (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235469855)) (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15587a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xb215422815) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14e8ec)) (leaf 0x1c22844e821)) (.fork (leaf 0x1a21442784d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0xee1d439863) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1101b1)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021e434839) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce19c31847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1626bd578)) (leaf 0x1822844f89d)) (.fork (leaf 0xbe13c2580f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a81d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2b7)) (leaf 0x15a2944682d)) (.fork (leaf 0xee1642b847) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762744d893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x176ee62a2)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0xb615429843) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21642b849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 50 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(start h 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 56 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x159eac556)) (leaf 0x1be2844f81f)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61742d81b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043f841) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x154878)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe616c29813) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439865) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1a432863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x168eca592)) (leaf 0x1822844e891)) (.fork (leaf 0xa213c26849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b899)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d857) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10f18d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e43b875) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 48 4 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 52 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1616bb574)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0xde13c25847) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11e23445883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x18c7112ae)) (leaf 0x1622b45288d)) (.fork (leaf 0xbe1642b847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1736df2a0)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xae15429843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e638c69873)) (.fork (leaf 0x14224446889) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b855) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 50 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 55 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15deb4566)) (leaf 0x17e27c4781f)) (.fork (leaf 0xa213c2580f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1b43582d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c54869)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x185703604)) (leaf 0x1622b4558a5)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0xea19431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14f86e)) (leaf 0x1662ac51883)) (.fork (leaf 0x1a214427811) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1be17c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x1422744681d) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 49 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x164ec2582)) (leaf 0x1c22844f899)) (.fork (leaf 0x19e1bc27847) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ba1742a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2bf)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1101c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x152874)) (leaf 0x34c2d8570a814e28843026)) (.fork (leaf 0xe615429813) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea2d452895)) (.fork (leaf 0xf21642a849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de39c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 51 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x157ea8290)) (leaf 0x17e2844f88f)) (.fork (leaf 0xda14426845) (leaf 0x12222408809))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1b21642a819) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17aeee2a4)) (leaf 0x1722a453889)) (.fork (leaf 0xb615c29813) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x10d1bf)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x165ec4298)) (leaf 0x1822844f821)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xde19c2782f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2d81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xee15c29847) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 47 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 57 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 51 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15eeb6294)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xa213c2380f) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15224444809) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1887092ac)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca19431845) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x16fed829e)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x1a214426849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61dc39853) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842e851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4768e9)) (.fork (leaf 0x11018f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4e01c)) (.fork (leaf 0x17a2744a81d) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15b6af292)) (leaf 0x1be27c4b88f)) (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235469895)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x181efc2a8)) (leaf 0x1762b45588b)) (.fork (leaf 0xea1642a845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1a432863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14e86c)) (leaf 0x1822844e821)) (.fork (leaf 0xa213c26811) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235464859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822f45d89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10e1b1)) (.fork (leaf 0x1ae15c23817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e434859) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e470881)) (.fork (leaf 0x1ba2744d895) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 48 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1626bd296)) (leaf 0x14227c4e891)) (.fork (leaf 0xde17c2784b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3384f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1822e45a899)) (.fork (leaf 0xc21742a84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d632c5586b)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2b5)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1518f2)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1a615c2a853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625449883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e62dc59893)) (.fork (leaf 0xf21642b849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(start h 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x159eac292)) (leaf 0x17e2844f81f)) (.fork (leaf 0xda1742680d) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043f861) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e6f52a6)) (leaf 0x1d22e454889)) (.fork (leaf 0xe616c29843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x202304588a1)) (.fork (leaf 0xda1a432863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x168eca29a)) (leaf 0x1422744c821)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10e18d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822c456831)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39471865)) (.fork (leaf 0x106a0b) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 48 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 58 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 52 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1616bb296)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x19e1bc2884f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea3746a895)) (.fork (leaf 0x1da1b43284d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18bf102ae)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xb215c29817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1942a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x172ede2a0)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xb615c2a853) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c32863) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c2a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 50 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 55 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15deb4294)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xde1442784b) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d239c64869)) (.fork (leaf 0x14624c41803) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1857032aa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa15422815) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x16ced229c)) (leaf 0x16629c51883)) (.fork (leaf 0xe214427811) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61d439853) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 53 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x164ec2298)) (leaf 0x1822844f899)) (.fork (leaf 0x19e1bc2784b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2f45d83b)) (.fork (leaf 0xba1542681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2bd)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xee1642b817) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b62744d88b) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1776e75cc)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xe615429843) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619431843) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc21642a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de39c63867)) (.fork (leaf 0x1021f42e83d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4b88f) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 51 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 56 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1498e2)) (leaf 0x14227c4781f)) (.fork (leaf 0xda1742884d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b61742d853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043f87d) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1538f6)) (leaf 0x1622a452889)) (.fork (leaf 0xe615c29813) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x14d86a)) (leaf 0x1822844e899)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822c4568a9)) (.fork (leaf 0x1ae15c29847) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 48 1 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14b866)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0xbe1442780f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x15787e)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d432835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10f1c5)) (.fork (leaf 0xda1a432825) (leaf 0x12789e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x150870)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xe214426811) (leaf 0xda19426845))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc31833) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xb215c2a849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5602c)) (.fork (leaf 0x1ba2744681d) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15d6b3294)) (leaf 0x17e27c4b81f)) (.fork (leaf 0x3303605c0a013425044) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1aa34c62855)) (.fork (leaf 0xda1ac3284d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e23a473869)) (.fork (leaf 0x14622c41803) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1558fa)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa1642a815) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda19431845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x16bed029c)) (leaf 0x14e29451883)) (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c460881)) (.fork (leaf 0x17a2744d81d) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 49 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 53 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14c868)) (leaf 0x1c22844f89d)) (.fork (leaf 0x19e17c2784b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742681d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19623c45883) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2b9)) (leaf 0x1da2f45682d)) (.fork (leaf 0xb215c23817) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62744d893) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x176ee65ca)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xe616c2a853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16626c49883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b819) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(start h 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15a6ad292)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2981b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043e879) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1548f8)) (leaf 0x1762b4558a3)) (.fork (leaf 0xba15429815) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d439855) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x18e31461883)) (.fork (leaf 0xd219431845) (leaf 0x12681c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1696cb29a)) (leaf 0x1c22844e891)) (.fork (leaf 0xc21442784d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436869) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x13e2444788b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e22c456831)) (.fork (leaf 0xee15c23817) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43b869) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 52 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x161ebc296)) (leaf 0x3785f0a013e2684b08e)) (.fork (leaf 0x9e12c2380f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2681d) (leaf 0x120810))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d638c6586b)) (.fork (leaf 0x13623445883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18ff1862e)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xee17c2c857) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1d436865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x173ee02a0)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xe615c2a853) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xce19431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x16224446889) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21642b849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 50 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 55 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15e6b5294)) (leaf 0x1be27c4781f)) (.fork (leaf 0xbe14427847) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15687c)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1141df)) (.fork (leaf 0xf21d432855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1d432863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14f8ee)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xc214426849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x114a27)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1762d4598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce19c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 49 6 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1656c3298)) (leaf 0x14227c4c821)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742a81d) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2444688b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x63e)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc33837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62744d81b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1528f4)) (leaf 0x1101a7)) (.fork (leaf 0xb615c29843) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b635469853)) (.fork (leaf 0x1d61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x14620c11803)) (.fork (leaf 0x1be2844f897) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(finish h)⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 57 1 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20921b5c8f311e2051a1a8c35117c50d9e5f1895b0f5e1fb21b1c89516790d7e13c832886bb282c0a3423d847a2fa21adc7b1152a29ba1aac26b06550d463f68c9f0fd50d2650888f30f6e1de21a2ca0f028d0c861f083db02890ace1f582b286372fac5d8890a862f0544473886710bd0c460a888671122217a187c25f06650c1e1998c5b06590c0e27584e702910c0611b8be885f324cc465898c85ef2b04561814685c715b434542dd8fe22f8a15cca3f05710b1653e8a7917f10b06245848d02890ae6521814a856f1fd45f142b387ca0512152cbeb0d8202bc16142a398ba240214dc6c10cfd0a664f989f7028d0a5e243848502890a5623c847502890a365f1853b011e046a145c47d08f60512144c44d08a60522143d0af217d06c60d88ef8850b06c477b427b83623bd2138c1b11de509760d88ef082cf059c704425b82ce381a118c1671c0908be0b38e02845b059c700417582ea37ea115c1751bf108a60ba8df6843705d46fa421982ea37ca0bcc1791bb9085e0bc8dda83ff05e46ec41f782f2375a0f9c1791ba907be0058dcc83d706946ba41e9834a35ca0f3c1a51ae107960d28d6e83c705cc6a9417b82f6350a0f0c17b1a8106460c88d3483530644699416f9a4a06a40b78d1683bf06a468941dd97c21d720edcbdd0e9107665ee874683a329b465c8a70839b26e457f41cb8f8e25320e3c483028906de1e0843e836b053c3c189fd0ef106ce78683c31e1d06c677680011ddd06be1198be8835b023c04241a7958e2b240a3404f881e013c20b41a397ce230464988be8327352c04e8d4c816b1e7c05a8bea82f337440a88dd282eb37bc6f8817197d2068c43d8bea82db377c61e8de082d7382c706816983ae2fa20b3cdfd02aa37fa077cdbd1b76363c61a8d908017002c6db8da4801706b407781a51aee06646b481931ab205ec6a4816b02d205b40b8817502ce002c85e90bb19b1002e0058ce682cf059c67a417582ea33fa0b8c1711a1905b60b68d1c82d305a4696416b82f234ea077c1a5033205cc0bd81911b1636346bd8d751aca359c6ae8d551a8634d40d3816f02d6345468b8d111a0a03bc68141a79a4a34840d341ad834a06640b98da11b46363c6c881ab1b0e35d46b38d531a9630746a641ab9b22363c6bc8c2d1af506a60d48d01029a340a0d4c16b1a09069e4078be4834b35ac0a98d6c833305cc0c98d5682e706640d2817302de05ac6938d291a42345468b8d111a0a03b468141a5832234da0ccc17b1a89064e0c9819102f234e20c9c17b1a8d064669780031a6105ee69e814f1a7d05e60b481731a5505a60b681691a3505b60b8816d1a1505c60ba817119f905d60ba8179217642e466b4179801633920bac16719e505ce0b4816f1a3105a60b681691a1105b60b8816d19f505c60b88173217242dc66a41738016338a0b8c16719e105be0b4816b1a0d05a60b6816919f105b60b6816f216e42d4669416f801633820b6c16719dd05ae0b48cf702d605b485990b1199d05b60058cdc82d7059c675416982d205ac85a90b319a105ae0058cde82d333b40b3cbdf19d1002e5ed8cda80130024648800a82bb0024647800a82b70024646800a82b30024645800a82af002463f800a800f0024631800a800b0014604800682ab0014603800682a70014602800680070014601800680030004600800282a300045ff8002829f00045fe8002829b00045fd800282972f845ee8bf482932f7c5ed8bf2828f2f745f08bf0828b2f6c5ef8bee8287002c5eb800882832f2c005413f977a002a09ecb63001504ee5b0800a82732a8c0054137937e001a09ac995000504ce4c9800282632624005412f9116001a096c889000d04ae44380068253221400341279106001a092c881000d048642c8002822f215c00141158f46001a088c7a1000d043e3b88006821b1dbc003410b8eda001a084c76b000d04163b4800682031d9c00340fd8e6e000a07cc735000503de399800281eb1cc400140ef8e5e000a076c72d000503ae003872b000903a600387290009039e003872700090396003872500090386003872300090376003872100090366001871f0001035e001871d00010356001871b0001034e00187190001034600187170001033600187150001032e381800881931c0400440c78dfe0022062c6d70011030e36a80088183193c00440bf8c9a002205ec64b001102ee2b1800881730f5c00240b787aa0012059c3d3000902c61e78004815b0f2c00240ab87920012053c393000102961bc8008813f06dc002409b836a0012045c1b30009020e0d88004810306bc002407f835a001203ec1ab000901ee0d4800480f3069c0024077834a0012039c0cd000901c6064800480df031c002406d818a0012035c0c3000901a6060800480cf02fc002406581760012031c08300010186040800080bb01f4000405980f6000202bc0790001014e03b800080a301bc002404f80da0012025c06b000901260348004808f019c002403380ca0012016c063000900ae0308004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x23c23880848c9b05440e7819d02ed0ef60a7838e87230e445f24349829e0d22004c009077912265a28b5316750a6e244829a861f0cf4187464b8f9a23840da464997c61fbc64c82b68c8329b46528a7484170cac624832e837305542f481970482061c0dc420997ce082461c820a8c7b1a2462d8682819f054c067463b92262faa31cc90f17d518de4888bea8c6724345f54631800e2632317c8c317cd189600089968c4705645b2415b82b62efa30ec005138905760ae86fc823f047c5f1461b8fda2f8a30ac7ef17c518460a987a8872f00041cb456982a205da0abc1570ad1183e0aa888c8c1b053c042411982322f8a08dc11b17c5047608e8be2805f0534017423984722fa21ecc00507b1182e0ac8652846b08d45f4420f841e2f9a304c20917cd01d60018074840b08145f3460784162f9a106c20d17cd18060a8885e858f0b1c5f542c985922faa1c1c00707050b2e1658bea8be323045f345ed91762f9a2f5c15d178d179e0048bcc8bbf20a45f245dd829e1de22edc82d17c917664118be48baf20ac5f245d5904a2f920ffc82717c9079e0048704832307fc0f38dc51b8e03bc5f28da51b5636540c885d39af21f2c6bd41e783ce3692103c20717cd174653f87bd03a1173e5f189570f160b722e5c3bf17cd16e65f48195048208f22dac46b060612a22b2c5651a45079e0f38dae86f70dec84145b386f642020c9c1931a9d153e2a78d5e8b632d4c59e45af855630fc15745ada0ba2d6c82f45ab831216aa200c407051210040c485bb0b57027c15645a99ebe11547b045a79d26248474a45a39d26249c74a459f800a05222ceced303563b422cacea11d463a4c74a8e8718be39fa2c4c90b17d5161e20b8c0d082516061d5849e8aff2fac36280a9058515e6181857788d6149c253423b84762fa22bac97717c915ae5c48b8317f1159e1628a7088bb0eac35585bc82472f8c0918c0d023d0d961d586990b790c6e5f5879d063507be31f81c10c2507a64488897028d078e5e0874a83570d945f5897f17c906961418281028906663ce882282f3226444d814682eb053439d417393fa27e40a3416d89d213945fb41679ebe11747b040fb94de32f4535400b82da159c0b3817502f637b40bc81e903c6002c0b98199034a37346e781ab03de35ec6bc8dbd1b76352c6a680fb0fa22f8a0f7cd531ace07bc6bd8dbd1aba1fe45f241ef9aea358c6b98d891b3a36946d941e383c6360c0f780ef1b3107a60f780ef03d236746da800b1b9d159e0b58e1682db38ac71485671c3205b470d456782f637a4115825b042f05ac70a417b842e159c0f38db502f607a46cf45679b96079c6d78da483cf05ec6cd8d99035606460b78d7e82f705bc0f18d8482df079c2b3856b02f606442b2816e8ad7064c6a845678a9e35822b2cbe91a42017c68f45639dbe001c77045619e36001478e455f9e522754795455d9fd215647f5455ba0a618ac82a4557a13e057485041eba14e002485441e983c636240f5854f033235920f1c1e90aae064c0f145578a9e358a2a9c2d5012e0aaa161c2c317d515460cb824104750bd674982f51d29153e6ad80b51ab908de236839f094d08ce5f4823300f208da2a6c1530291152600083e307420e5a2a3cb3d19762cda2a1cb1b161114fe81b85f1207114d63d687410e7514c650187810ef114ae0b880b512120b0a234c7ab0f5a051a231c46908c60522261cbeb098614a60548148838f11fc0e342cd859a2faa28ec06500ce0aa228cc07300de0aa228acab11566051a288c8bd17cd04465f288270222143e419814a8a17105c02785c50b7a02dc04181488a071fcc5f14501983e0ab227acbe7030a090410644f385a6061415744ef8d460b5c15544e384c6021226cc9c9139e051a26ac5e70bd20522269c0db01be0512267c5590891031600280c501860f62088cbe5104e044441144c984922fa2262c32b066a31844a644c385860b2403d84c185aa052225bcb4d0756103a256c84d109e2fe2255cb13161e2c34588814b108e21245fc449ba06e2c5481c4497957e2cd224ac2a918320ab21c6c46f07190de636083788927288c7c344919196233c5fc448f80f205221a2ca110689122e84286c9210d119e355849e88cb310411c4461957a2aec0a3445b9c8e397222cce9305b23a5221cc835106e0f2221bca9514ed10ce64a882c885b15b41e344298ef60d2220fc5f717ed10765f4823d18860c0220dcb03196a2c1a205c64308891016434885e8807419c0ac906886bf0d841af43f79f5e13b47d843f5a06e40e458d8b1d02950fc6237868287df11bc34240b5816a2f921f5cf831f2d0f967fb81571ff10f3e84483ce87af1a6c34143d598ee1a1a1e9c91517d50f462b9868086eb0dd484943cf86ea42421e6cb0f161a2fe21e5c7b10fdd0f265d48ba317f10f1e34c8688878b1a2462a867e865b0cb46298328877f2f8c4ad87af0fdd0ef65d4897b17990ede5808ccd16090e5643b891b12190e4e44a8b3c87231f4c3ec8828871f1eac3bc438d8d321a0a1c5c69d0713099434243878d3a1a121c2c7bd14e10e062518c6909490dfe5f4863f06010df681b85eb20710dee83e86ad20fd0de6132868a86ef29345fc4375a11a056c847436d86da2f921b9c8f711ea051a1aeca0d06b90dbe5f287d50fbe20a21b6c823193e) (ReplayFast.packedGroup 6 0x1f7e5a28b4b17f11f6e0f48b368faf407c3ead02f207d1f4e38b856506ea1b4c10b83cf04b51f4648e814a8c23247430847cf86d22fda3e0ce711d0d1efe00081468f731dfc2ee412f8652311c1974129825e04a431d47ad84d61eae34e86808c3318640f747a98f3217723d3cbe30f16259c30d47a597c620c43c282dc8ec71d8c5f547a396aa2d0c59f42c7858e310416447a190ee18ea391c2790e451e7e5f386091876083a3c8c3a909ce129a1c5c6c107151e365f582d3032a1d5a3c4cbe309561d743a186488ef70d8419a47799126223c0a347778ae215bc0a2477582fe06742b4477382fe06ec2b447718822319c20a476f97d60b543b6c0a9058d101644784048ed72f8c3c3883105b91da65558aad028d1d9e4aa8765912a25323b1c793123a0f4e1e98ca90c6d194e55586528e47038c391475f84960944181475d96222c4c0a5475b97ce091401f82088eaf2fac1658c27059911965f4846506011d4644a8b491681194e4ce86528e972ebc5f54749873e0e5a3a3c18704191d1634e8091093d1cf64a682790e7725dc5f5427f84fe09f40a247398d3609bc3404737806e1c9a39ac3a3072d1cce120824506051cc61d08145030215f413e872f833615a2396c5850b060512395cbe70c52062c102c205188a081a394c241048a0522393c3ab0c52103a392c57d0d321a2a391c361068206f419a44ad815e0234256472197ce00fc12286068e3f1f042ee471d956a2adc0a3471b9366189238cc9d314d51b661fb8fbc8d9f405c81646cda02e40a2138d00b1fbe09c2365cfb51f911b1e7c58fa48d6b3e2c7cf46ad9eca3dea353cf3b1e9d158e79d8f548abf158c2af469f9d323ab2349ce991d651a361168e828cfb39b4741459d9cda3a2210cc2191cb905ae0b58e388ac3387c71c455d82d638ca12ece1f1c65086e12e821b0d9e403212ec55d2031086e10d82710d9a3f8210dc1e10d963f2a0f0c1b30d8e3eda0d9c1b30d6a3e820d9c1b30d5a3e320d9c1b30d4e3df20d9c1b30b3a3d9a0d9c1b30ac23d420d9c1b303c2086c12e8f02836706cc79e41e18cf6078434f8ec48cf719dc3498eae8cef156c3468e9a8ab708b433e8e84845b08b433d8e6e845b086433b8e5e843307cc1168e4883e705ac10c8e34835b053c009828b035905ae0f9816b1c4102160a780db011e09dc04242f992c2001c17c438f941a1dfc0a788e90f320e3a214c14f0f1e10a22abcbc311a9100e5e1876282df05bc36c41a982de36ac0d4855b1b8507ce0b781f30aae36b21bdc40306f51b46368837a8dab100c36a47178da21b5238ad03520891c4e81990448e2340d4821470fa066410a386d01320491c2e80990228e133f5414247079f5a3f0a382cfab1f851c0e7d68fc08e033eac7e046ff9f063e6237ecf5b1ee11bee7ae8f708df33d747b946f784623d1a0d8ceb903611bbe75d81b08ddb3a4475246eb9d1e3a92372ce911d4d1b8e7328e788dc3399c73d400b8016395236fc00b1ca51b666d581f282df1b640b78d808db335f46cb41eba12e07aa12dd09503d508ae84b909a842f425484d417b82f638f20efc17b1c75002e0bd800b1c7d06460ef8e2282f71b6410b825b045606440bd8dea8db3077c71346d783be38920f5d09903d50dd6845837486f741ec1bd46d5a0f20dea2d9d0770b651b4e83a85b28807414420146d1a09e100a2b2d04b0ac9153e824854e8abb1b3c80442859fce0a1213dcfe504f50f967f183e50aba3fc21f2c3e51ffd1b3e36686cf1fba15747f646cf87ca3fea366cfc70d973ecc363cf9d0d6b3e24356cf790d4f3d8c2cecf4d0ac306cc79c42319e1208c2117cf07045d08a678282288abf3c0410d41b384ba157c2b08eff03663c422b0c5611e3d157e2af8f2c83633b340d841f79d9207da0f2cec703c9158e76181e084bb1a7c12e85631d82167476a45638ac63b8a34fceab0d273a5c346ce810cfb39ac33dce5b0cef3914116ce31043305ac70e41f39b8206a20b5c55b02d608b410c8de31b7e07ca0b5c16b1c1d156e6d485579afa364a0c9cd1103250a1e687819283d70a1c0f58557214907ae0f590ac850f0a1c2ad85572145156e0f590aa8807100c832855b20b5100e201906e8acb1594831855b20b11596201906c8a9f153c830855b20ad153e201906a850b0a142ae8ff4850b0f94801427b84f615747f9427b87ca4002138c2710aba3fba138c3e51ff908c6118827103663c62138c5611e4d08c62af8f34845f08bc11881b31e2d08c62b08f24845f157c7994229845208bc0d98f14845f158479142298abe3cc210dc21b045206cc78942298ac23c8210dc55f1e5d06c60d8821b0b3a3b7210dc5631dd507de14281f70b3a3b6a0fbc5631dd1079613d81e50b3a3b620f2c5631dcd078613881e10b3a3b5a0f0c5631dc9077e0ef82310322379c11441df82d6384a0d4c1a9045e086c0fb8de4835305ac708419383ca153c0c981e10352077c2b246638e8a010c5f1465b956e21ac47386008b973f6429e8fda807300d401b80390b95196619d818b0559150e4d785428ca700044e389b5132d14c60a7808d010905de0a88571030205da280c14f0f5614c2279c2d3030a1404279465188de1a641c68c5b0d1114d60a68534880b054420244e3829e02bc04244ad829e138a255cb0d161e12b4255464f829e))) (q (q (ReplayFast.packedGroup 6 0x1d465538b590ea1288e7dc8a21919e3f341f24a199c82124472142599c82096472142c7858e2faa038c06f00e60aaa035c06b00e20aaa509cbe305ba324c2814a0b912a256c4f6894c940325dc4a649ef8a7a29fc1d5849c93db23b4475814693d7272c54a8a6a93cf2e5c2f5499b9396269a3b4c769133618924f2c515133a18924f1cf5f18e63d82365c6cb04e1277e4e8817893bb1a0463d868693b3226455e8b34938b2a544e1ca7f14ed27065f3820f182208324dfc9a3028e274453541cd96b207324dec7b70efe236c4cf41c9838a07240a249bb816605224dac2a700da0ab24d6cbeb1cfa169c7438e9c8faf159446587d68aa315445f4403b807626a61228210934f29d46508a6a89830b4c26049a58d3a1a2a4d1ca051412051a4cfca090f3617722d1ce931d2a168c4988bf8907711ec1cf83db1075266601a840e8b2b3a8c2ca8e7d1d0d265e55489958eba2c1a4c9c44518d6110a40cc8190c6e052a4c8c9fb131f29fc536441fa06e40e429f841e916f3a4c45b8e94931b104c6328410923b0bdc48e45818a7a29fc2c0492d8bf2052458d892c8a6f14dc5fb498b8a7a29c24c4c8cb203d261e1d28148930b0274154498398ca128a4c0c5f9029125fe477896b97622df24b4c4dd18d6136a247c20d1192123a4b0c4a7183612824a5c9770b1124e64ab878b0c35074653881d1099d24d64718b8f16f924ce4778baf16f924be0c182a6925b000c0a54929936e1892492c34b054d248e0c185bc922f14ec48b471994d61c644e88372923f2aa448ecbad16f924660c385e90b8d146628c8097094504763e187a88237046c035811c8a1f20c428749178756185c20741ff97ca07fc64d85d6922b0a9c04082aa92270e9420b491181720522487cbe710e22d242f6490d939623e2327c0af0c9d0f4634c83d092172f8c3d982dc9213185c22e4907874e16ea482cbe70316240e01b81c9040d23fe0778da491fb23f424e48a38132228c35588fd98ea127a47dc46f0d3a127a47cca9510db1f1c53548238a7a15642828a748fa72fa40cb8241047116b62d6882283230a1c7178be917ce386c12481911c6e392a384c5ad0fa51b462d686d08b97172c384427190da172c138454f8b5a153a10dc28710da172c0c987ed043640b21f2c5cb07c91b5e14386d68abf1fb42af42298fda08a233bc287032619dc759422f8fda08ba37bc7ed0ded077e14381de91ab0a1c0c8416b83260a1c0b5417b850e05ea346c28703261a322adc2870326156a0d9c1930fda0a1c0d9455d83260a1c2ae467b850e064c33d48d383260a1c33b8eac84330a1c0c9821883e70a1c0c981f281df0a1c0c980ee845b0a1c0c9822d1d111b8e00586e28dc3002c37047178b5a1c5a1bdc5ad06f51b562d686d48acb16b42b2470d90da1c32385c86d0e1509ee2e5827a850b172c7eb8284919f21b480748cb90da4042464c20700960832463c1cf03a60512461c1a1059523061988c33066522fe5f38629040e01040228350917b116475048bb96862d1c5fc48b7927224d40a548b582961d744d78b048c5f280450181468a232f9c3178ca70a2122ce5f3804106961caa1c0c46b06060e0227bce9305e63a52278c4f109ee2fda457c453007a10521f1c3e307d20512451c0990d561272450c33d04150e263608388913f36f441c8dba901b3e1c1fb880c8e3b1c740a3889d933a2ba2449c361066122360c982871c5e0862445c44f08a22fda444ca8d14ed1d3e14483b508911cfe3a7873f02e9221e5f48361034208ea40ec6ab103922162d48f6c910716a47b448818b5a40c441087150daa1594430c3750da60f3c43046338c6632b42c4416f92ee23b40b7487f923a1e4c31c487d81c60cf437a820a90bf152c23584d68dbf156454a843e80170a1c36f887d1c5a21ec42f800a90fb077c005487b84923862436d005157e401a143cddf031a37820c9c86d0326198c143486d97ce0a1c022819290c342740f5485f832205ea42ec7c30f2e1772216c6bd08591d1e120874688170f04205485b90021e440a44859975e2ae45be48578ab22a442704137826e2c1a42ac7c30f8a051a429c14708c221e41884851955e2df2427c5df020a1762426cc970c29212e41a883717f104465f2814b0ea60442424cbe510621e4c2ef48478062013401743bd8f2e0ef2422c9b91615210e1d1883a907b2fa402d8be90c8606840e981ae90770eec1cb482d97ca1d4c414482b806e00ba414cbe50f3a0db2043c0a3010d04de09b8afe904f20f441d8bf8904b1e7448b445788ae0522411d0310e2a1f4c410d03f20820df4813902a903f2664312481d81321fd212bce4104ae390a40cce9312563a5240bce2f04b9203e31386a502b920367c781a99f463ee20b7c7970b1103be0b780ef0351202e7b488079e7e3d4a08fce411192390a024c11f0092046a400c09509d60e02124ce410492390a27ccfaf09f23ec23fed01b20551fee10b825a8ff339a473847f583160a9a3f9c69b0d151fae0f487ea8c6f3a4c4978e94824f18dc09385888fe30fcc1f681448fdf09d413b814484d3099c13481448fdb3bec1d68efc8fd7218430047e997621e7418d81270c6d1f8e48c87e28fcf2fac48d87a082cb05940a447e582960ae44d68a3a8fc7247c5fc47e19f4e3ef2043c0870c1904362f6810d0be1) (ReplayFast.packedGroup 6 0x60460dc629040d2d3e0c18b4e983302e404f8148982b25dc609c8d70ecd303e144877083cf15540f349e38c5210323afc18b169d1b864f18f4a8917122c8428bb9210d122e2458bea8b2b301c73186e085e73a342ca424d8ebe09340b642e592420b945f542ef85e60bbc0a44c0d84d61f6a605c1c317d130260c0872e980f395c1368e58917b2fac73f8e8b1179301634c84770d012f0e5e1867e8b8b171461f85c0980705c43ab4c018d86079a5ffc03f08a626325fec3ab146e00942074bfb88d61bd41c549cd931240ba4e3c9c7139a051a5fac6c10719266629d899897e70c0c25042af89e60aba5f8c69f0abd2fbe1d58bee8cc7198c0228be6810b02bc238808497df1a642e24bed808a186a5efc3ab082d2f760b8813697b71ad436542af8982052404b82ae97b3137c61384e097af0c0c23784a88edb1b043b642e19d260b8474a4bd58d360ab2451c53b1145181e0c3860697a7051c4d1862497a3174c5f28da5113e07ca5e7c4c1059923fe47f85d38ba62f925a6ce731d0e2d325e6c09d05b90fbe36083ee979705cc3204bc9919e3d5a5e3c6990ae60f4462c8688978b02741534bc3990a1a125e0c8df11c2051a5dfc5730fb50ba614482e911152ef63ce8a3a97771f2c2a58b648a3311bc34e80970a3213ac63284a0975722643004ba5960a32dc58348a38756228a5d0c50305ba284c022834f040d2ade2928ab688c73d7c2318f60973f079474e8eb0973711b40a24b97811605225cac80d14412e4e12f88c0920f2f9c19d818b0cb2232410689b5011613544838148972306042de406f893e01bc253419f833e05da0f2caed03c9157e576855e83ef2bb40fb46ef95da1bba0d8caed03612dee34c856d0b8927163d889c496f31b1405484da876311b41d8839696ef14f44e5835b0a762f8a5bacab916e72d6459f407980f201dc10645ada04e0f9481785ad0e2a406c3849015093640fa194c36106512dc6347869515c9057634a815c96d3156442b84d7137525ae503896a80c3017403082c296cf06842f044d789c201a426b4b658a4e11ac2914b6386761dea5b0cf5911092d7e0c5833b04d202441534b5d8f5e255c4a64b5b956621aa5aac1890bd2170a3fccea10b2a169c3fc4b518d361af4240826b0d152d3e35582a6919b39044668e42969b116474e46978d2e0572420d03b207a126c80a86cc88af40dc81c8b1d1081059e7af8f6102ce115a59dcb8b123d25764a8895d17f12cce002814a966301ac091470b8e160972597c2d305592cb604e861a9657020c2e24b27867626d258ac2d705a22fda581c1d706bd1e1e4e98786960305c4188454191ce23a40a345378a8214da57dc8790c012bde46e88588f0f1f1455245fd8c8e17f459e476b97c61e1c649876a95db3afc1a78ebc82f705ec7178e3695d73ddc2398f74908340dc3be9038836b1edc0da40b3876613840598446907f20fc420814a841f00ac107473b83560cd4196825f0e75046e5f1833d02352b9e3ce884e921f2f9c4aa890e95cb091c1218bf6944f1e042ee40cf8292130404b806b00e2289c0674ae3967e32ac59a40518a4e0eac027402d805a014411a4adb834a28dc2b44ad99c3615845f38e4b1c9a0924716825c931f05cc4c74ad7976a179a56acbaf11ba2e34428477b84be1dea569c9770f5e177a3b2c9770f5e1d92566c17912ee291e3d7894c86ef291c1bb4acb88e6156463c89a6958f016c36f4ac5855a26d40458288958701140ba4ac181320a9a29ac0d30a692ade2968bf6956b0cf4071832a8f0f2f8c3c388310a0520a65f28a99105109561568c1f055d0936126825506052a965038a9114d514d60f4853495473a4c1778e94894b129460f84a69543015c2c04a9f93a2274c1b54a9d812216023edc69b13b91bb65a487da8dcb1bb43728e931d2a3a2c73f8c5f1cf9293e51b86990c79232e4e98b368e1b060c326470b97ca36942e980ee8b97172c3864285850a1c32114c2850e1507960f2822883bf077c727417b82f63942386c8cb0e190f96465902084630f947da8fce845f08bc3f682311e9125be1178f44919f08bc7a143e587ca233a13dcfd304f51f2e0788a4e8c8f191c5f447b38f662f921a9c7cb17c90d3e1a78be706a625bc5f147c98f922f9238ecb8b0e392396472889512aa1cf23b4c9ab0ed1279606b89e49087152c2ac8a8f17c911d61f684751085290e4fd8934925b035c52147478e8e2f9a43fc87f17d51fa63f48bea8e471bd4391485391c21e0c38f477583761dd21e3cab9157e0f1a0d6c00d035920ee06c88528f1f160c41d411d941204723bec5fb1259120e46d877d0f1e177213bc27701e2120c271416f82de2faa407c539101d223e46f8867111e1802329c9f90ca5158636b856095271e041a4c79b06912a3e53f87b114e1258e1e684ab12c60b72319c63317d52a2e4e989d1028d29d605f8bf694c33f4413d4a5f957e2ae43404a5b83a6296602d802e94ab18b40ae4a53867e0cdc5fb4a518e6a0512527c0f30289292e331840e948b2f9c3a0890e90d721ac3004a4381a627cc4db89e49483222c20b4a3f8dea1a1251ec6f5134d28e64298146946f15ec2be814490a7035406888d910a528d62e5870a946314cc5fb405f80be2fa2515ca7f14e1289e03280670555048e5f18093024528964e989d113d9)) (q (ReplayFast.packedGroup 6 0x33546568beb204e411c24d8cc920e623fc56c8c5717d6386c46a817b18b239dc73e8e8b0ff23aa475a81f71e6e233c2ca86e50dde08bc5f382491f8a3e6c7a585a90dfa3d5c7b68c550dfe334422d8e7318663ac40f2880b18ba3e547d387070db22984142870f1c5e1c5c1ba822b03d60f3c3698565207e40bc1f28a21193e1ab4353855f19a502ce0c5869b0e5618a439089c10b7a00dc27a82210cc228dc18380b300ba015c0a48cc509b9336e19882210316270266cc485090e2f9c0de833b03161cac4e08037043a2b6c14b4cd78c822f9266ac9c517c9334e73e8beb1b1e2f8c5f28da5192e227c469869f0b4e39a2668c8ff1c3638bc12e4ccf920a28da666ce73186524165f3833b12092ed64c490731769240e4818be6986739f44d68e87186514a627084dd076614a2664cbaf153e2e2c5be4cc580e60ac2661ceb103c932fe0a4828907b132ee22d8e731d0d028e658869b0b7632e41d980a3029132e627084d7122132de26082b0995f00fc2298412992f363c5f18be51b4a227c3464c7398aa3e5437f8fa70e0e1b6451a8a610e1e26245dad02f10c340fc2b2886096d30b5426082890d430ecc22340a38112028c306466f84e619bc55b814487af2afc55c83d6878b0f1437a42d784be1a8416b8658956f0ee41cb46918d621a443424a4187ba290252ac4d705111a5e5538ca9176a32ca1a6c34d0d2d1956286840e878b2fa452a8be3195e2f9c5f289c5194e09ac19d8c170c8a18d43de84810a9629fc32383dd019631cc55b89d113a60f745f38be5138a329c135833b182e1914240854b0c8e27b464b8c61151605e457d8879167a0634567862b18a208345838b0509ea08845dc83c3066a0f14223850d0ca92ade59a8b3f14ee252444d862b18c213d43ad8179000227941e1844716d21ac455b83350a1a1f2c34b817f18a2222a639c3dd04d612042a58beb0d822d8c1b080b30a1a1e3463984c2956f0c4c1ac8ab70a4531ce01f84530829032e1358be706761a6c0c586290b7a08342be857b04421f2c19a40c390163172052c26b17ce0cec61e869b0316241451b85bb041a03c405e833518e6148c06580a50cb2030c55b4a55995e2f9c19d826b11820cac065851f0a1a2fa43fd822117ce0cec240854b138206140bf87cb07720e5c60886558512135c32a86b114aa222a608c4171822105265aca370fe532ce5a388bb079a2e9c5834cb18d36062c3148a370b7919ee33d855e995f2f9c0de8be8995b2afc55387d58c5230f2384c70f13121f543844cab8c5630f2653cabf15723032652c5f90bf60522650ca370fb5327e7c88fa307ee3ee264ec87910d5325e5538c9690c7218c43a8baa993709f46044c9988061d3257bcb8f15ed325e5c58932992b120429780e30a45324e64786b492471a6c4914c91828e214e3cc8852991f1a9c3564c8d8202052a55ac26b1569322e4d08ae8991318fc5f44c83820603fc20742e59d260b9474a43bd86d60ef2640c78d098531fe002850e98fb18fc5f44c7b951626424d5c7431066192240fc9ab103d31e616b82d118f11d96477876498db041c20740e781ce31b263ccab718a531de1ac83370661289e4768a2698e7255c5e0833b0989318e6548c6298e32a545394c6d98c60442085c10b05b9202e7a58f370b52202a634ca7f0c35289e3cd8a268e37267438d4b3b962a0b2a38fc7810f321c7a2e9c37b0b66174a54dc9f51675220e7a58f411ea6220a2f3ca9b0bcd22264f8888898c7039407489ae8223212408840e781c2039c4d74c618f020ef262fc34f12b630d22edc0e901ce143c2ed8c9510910bbe74982ef1d29312e5458c45952229da4d7c75d1612106c4d788770295301e0bf8568839b2edc0e64b1790ee106a3d5c4770f552bb60a9814a938b272c4e24aeb8c92198c53acc4505b90d5e19c83570661248658b8b1917f1210662581468ff70ce41ac83308fdb236c1de45d386ea0f3c3fd4383924220e41c145ada04e40ac420448b8da60f3a05dc40f082602ec53a42878cc6104a138c9f115222a3a0f0c48b0b59064e57585d3180e2bb413887ed03260a1c0f08fc89103122c440488d980e174c446470989161c2210dcaeb180e174c576821a8d5b2bac35646778ba6301c33b46ff95d61bfa1f5caeb07d505ae2e9816a8d1b174c603868c8ab7174c603855a83672bac60385d315da06ca2aec5d30ab919ee2e98c070cf5234e2e98c0711a508662e98c07043107ce2e981f281df174c077445b980e116a116cc070ba608b2371cc070dc5002e603800b1cca39ea1bac48b06e90f3e24583ce98bb2bac7bf4c59980e398a62bcc071cc131565758f8098a7105c02780b7098131461a3824304192fb65f684169113272c4444c4d83161a6c2e3443397ca25dc28784330bbd312e230887915fd1a263448c590d012fb629e8bec94832adc52047d192361f42624ca7f188f1ef45364c458a7a103a621c1810ad130f60c5869b0b79222653f87bd111130ee3de894c90c3122c36a8860986f116473e4c3597ce06144e0808b055930ce74f8e690cf930c65a48895166d30be54a8c2d939629ba615cc070ba6157422d887b04310bae1758bf698532a244ae4c278fbe2e045be46938d260792612cbe700823072611c62b166d30862078c1f98de10321ccc14905120e6420a4c1d97ce) (ReplayFast.packedGroup 6 0x1ef45f486450c6a34a432380cb008a2cfc3158be7014624b459a817917ca2f8c5138beb04ca1e041a683dd195e1c7c49e8a5515d6115422f883310621d7430e8ba502aa05c43b68288814b2cd40bc885317c901165f180cb0f7a02946948be917ce028c3238045017e02f6314869b031616ec1a683dd195e18d43228beb04ca02f463c8bd5058e0d1c28e8a410bea17cc0a440bf97ce18a434d818b0b760f746578be3176e0cec3958663006e32c413989810b5626d415381490512027400285f918222e945848a8117ca21dc4db8468808b01140528be717d21914694851f17d6297405f404581462fa469480cb1136226452e8a6315162f945f18781182e2f9c08e8799127a250c16e8351106601140ec874d080607741b6451f97c6032c05186470a3e2b3c59e451f97c6289c4ef40a5814a34a2282c86f206d0cae3598ae4814b2f8c06589570f160f745f480a317ce191c5348a5d13a2274c30d8045014a05e44298be4814b2cf431486f50656147c0de85050a0e02940de8acf17d60cec3bd4d2997c6028c1388be49303062c19d88790b5626d44c08ba4959f274c4e887bd144e27b45458afb10f22b3c5d24d2793962cd25f6c48d17d932d646b894c98730b0c03382ca97db0b0451b8c9a969b32d45f34a5597da104a33bce9d0d25032652a8b4c817b02f4314834d04ca0f7406486b318f229041a38bd488bf117c26040bf8c520d3413283dd195e149c34e832b1822198c05f844f089a2c54690834f1872261430d461d85721d7430e814a83cb19dc0f2493992722f8a692ca9114e1347634c828b0d1123665f5887911b218e25c9c69b156b28dc340465586762e4a065cd1d17ce2fa40de86f5156a2f9c65680ca8a3f147c32a40cb9a3a1bd45f38be9037a032c1b08d1a909f14ac51d432b8c8e2cd431489d5081d032e5f18d1d0dea2f9c5f481bd0146191c5f5833b0196346c1358be503560cac3d98a9110932f943ce8bb71092177c427875d174a2c2443b89b10a1d348e5f381bd1a36062c11086d29a4313cc34e80ce9a3f1b0464047b78f6e1eec0a34d1d97d222cc0518be304e22f924cdca8d1335346e19d826b0661346634d87f49a2f28dc3444d15946e30f2689c45b0b391a7e34684590d3d258e4b18be29a2328dc66b45d38aca153c2e94c4b94fe1ec46254d0f8aca0f3a686c08d146d26861ed8ab68c3b26c44d0861c9a170c5418f82c2835306a413d4d09869e1e7a0c8c19118ad31767b58c5c992b1bd464a4d0597ce0d040e28c248f9b1f345454a559a0a3a721f1c3e3105511a628784690a0516ce1e08a54879f0dec2a783750b6608ac1e781ea99a303546684c09837630223f3c24500e91d8e3b187e70295341e2408bc29a0b169c73f4d03954e2cf2679ccf30abd153681b903907ea17ec2fc854c902b20543254d0182e22c1a3dfc7bf0f9533fe01f89e299fb10846084c9b8376326a67dc2790dea2f0a45ac0370825220607580e501d222d2430d02f11021c5480d90150936218267cc9cb19bd33de1f2902e992b152c1ee8c9499eb198c30d4c05946e3012679cc330d3d33c613c83ee99df21dc41f4c9d91b232722e0c5c1190a16ea676cf371e9616a46474ceb8ea607fa085c10b0c351df658e877c99d32fa471782490ab5334e70d8be717d238bc1248cd296a31bd45a84ce79ea6335266ccccd08b23a7260dcbe70082306a2c1c26b0b0a160c66c4ce597ce18a44814cab99be32aa36dceb503ed16d604b85b4869b1b6c296834c989b15b426a8c4c97ab062c5ea4ce382f2145459e4ce19c96315a66fcb39198e2cd266ec1c5033d028e051864317d1336e2268912980f09a460343f18d3a0fc266cc7cb0655335e3148c4c8f071e0c46d4cd59ed23172051c0a311662fa21ebc2650d820f5a22fc45f1629334e12e845a8ce709bc13981448cdf09bc339866e99a31edc4c74cc9815e14c246dc8db10b90f6622683d8994b23b4630486f994a40e2307c877162621bc48d860e85570aa461c82aa998b2f9c3e58cb582fe1b4a61ac45b1ce52bfe1e18afe9867116c33e4b6988d614a61818528883721dc58e841a8bb71e4c2ed4ad98a9e220e2d983ce90331b0465a45d19e823d4a2cacf6918ba3e3a1e2c88318b902ce1e48b7c81472f8c5f38a7f078a2fa405182650d8216543de85d1189229c44ea85590166062c369480b806e0822369cbe7067606f44e040b3844202ca350c3b3089a111a2cac0a30d8209945f483c517c629fc5f3833b037a0d8418387b319aa335c53889d50ab202cc0c589c08167305c122821d04822da416780a90d41028e5f483c517c62f9c5f580b31892028c3698be717c60f140598c49195a29fc3de8a7117d6191c2ca8be48da70cec5f3869b0316274c4e889ed0e5600dc658814f04e605e45f381bd1382088419a805717ca0a9c4bb8b5c8d430a24350814881472fac5f183c5016631245f48a7f0f7a028c53846ad85de001440c40a397ce32b44e989d113da305c2ac89d50c8e0cec0de826b064e20ac5f2897718c216540bc8b5d03161a6c66c86290e4216f461a8661014516564e989d113da1ef44bb8a97151231840bc8a8b167a253443c8953196502ce1358be717d206f419d8cdb17d20f145f18a7f19ae33645f18be717d20cec66a8843182e09ac0de89d501662f9c5f183c517d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2aae2268aaa98fb0fac3804c798766133a14dc9fb05350b9e226845305cd31ce0ca814898e32b9411d47cf823e23340a5435992aa21c42f842ed86b21f3a173c2ed05cd2aae1d9844890cb2aac4324c63813a0d9a62cc79d17d52d9e36181e68d8b1b145b342bb856a0aec15645d58bae328c2ea4b6787822d9a523c95b148d24b6127814888870154221417d82fa063c4964c5785b6222a62aca95138e03ea14cc29919210bc60b881ae85db0bc417681488eeb0654167426f84de1dd2628c817187b21ec67045119c5e156a087c7430c92043c28842b98f3a0ae44d88bb714752db65458a768e7f1cfc0a3475193961d42592c6b917ed058e0b1807496230994360868295c31ae40f34ad380be1762532c0af12d1289e1e189b90889250e5f586bf03420b0a461cbeb0d7e230a30fcd1f17d507be30f81ee902f158440b886e833325dc0cc422185a60882337c4c30a47015422989928443062424a41338a96148a090cbe70c8e2fac5f481210442250c56989d5026627c44ff89fd0c7e289c4e989df11d6118419d8afb167a15bc657818d17ce1a6c3958ae10b7600dc3ea866f196219845ea8c55054d0ac674e81f682670884323812117d6235c569894302662fa45f389fd197a29940bc8a8b157a18a457d818d056224e433181bd0616081a569c9430c8e04845f38be90c7e2764513c9f913fa05e46284a17961232a45824943928608820dfcbeb176e06fa110c2210c522f9a4c0caa715a50cd64fc89fd02f2125a110cbeb144e31f4323812113f227f40bc822119be2a9c4e98a8b167a27b45708afa84432fa43238121144e27e44fe817905622f8c5f5898113a62a2c23089ed15f606345f289ed0f7a2f9c4bb894d037a2f841a7820d12060884658826b0d360cd402b82a69303191c0908a2713f231f44fe817917ce125c61e484982f233e21e9c3d317d50ac64598be880e301c40a4412197d2190c5f38be917d6048458880c70de6260436e89ff13e227f43148cad05622cf459a884913aa272c5458879182e2f9c19d81bd09ea09ac34d818b18322b445ea89b5160a1ca414483c3018a285c3504b119a462fa250bc54515c921262fa8a8b19bd1a5e5b68b348a3f3db437f435390922f92183cd8f17c62f946d28c97113e0872111c7b30bb508765f885a70f6901166448044826315b435e868282432fa462b8c5913e227fc65e82b117ce27f437a86dd0676181406381bd17d618a40c5890511661cac27a8c190eb61dec5f18663043a0884111892d060e0d4c09089cb06b62f92090c643195a286c50b8a1d0606140c30d81310a3e2c94545812115d22c44589850f17c9147e07d8b3f0ab204e4568869716120f0c27084df0d6201744458321088d0ac662d8be7067606f43ea862903161a6c4828661146e30643ad85c104420c1c02b805d0562147c4b44c598c0a2fa4321804498af348c5f44c1997ce0cec60c4c5580a6147c4b44c5195162ce424b8caa87db0fb455b4c19831608325b0c6fd12de3cfc09b8b6118e522d61f088b484571bd419d8582826f3d2c2d48ce682532c1c09b8129029507ae11581ea97c3255c61d4bbb8d820a5c345493385ee24ca575ca7f15d509f613e819e90932a6442444378f8e10da13dcfb904f52ee63e5835e8cab0d8432a495392a60b725b1c96f1ead2d7e7dd827a96a31a74237837895d71ec46384adb84d60e1a513cc89144d21964ce892884b721943004217842e096a569cc6311010e1e237838694d32f945488848935b26b4661483f9b7a20fc6dd47ab8f56321c5344ab1990e1a0238dcab10e352b3e077825c95673db44694a4189022902534c477070d224e0de889294c72acc475886510e62eaa52ac8d716b9290635e867e944f01143218be893cb06f468d49438c0a250a4d5d01d205641042b2837b045607ac441854f06fa40ea4c0c605128525ae7348e710b3a33624a5cfa91f790f3e81d83ce8f6b39a42ad8bf1186e0292174ca910f8e29c2173c2e905ce222a17ac7b5144d0bae7498e9505ea0baa4a1c0450c862fa2428cbb110a10a363c7828d028924f654f896a925b005c0098ada8bb7176c5f243bd81ae03341de4863802a00345af476592b61d923b4c0cd19a11c3655e88df10c51bbe06980d70ed115c62b882670e1908be377822e836306c411746f78dde1bda1bac1b10ded08ae1ba822a842f0dd410b46ff98aa1bfa490cc551f29234e62a8f9283bf077c62c417b82f631620fbceb703ed21be7268c568d932ee43648bea9033099440c47ed87ba2eea39ec26d0e791e664d58be28f0727ec4e2471b93e61c6a3bdcc5117cd1db62b68b508eb32b4c5f24535819a14d238fc0d313c91a7e4fe87828bfb15f464d45f5955a32721a6c62d06990ec63bf87ec87370e6c1d8456f8c5617f223ac56f08e910164758aad10f210120eec05f03b9157e02f8be10eb103260648ccc8a3f01cc60c451d8d3a0a2c31e44698d3e157a22fca371a390e5e0018504837f21e40df436d869634621a3c921207106fe5f5879d1295032e34d868081470ebc1cb404597ce32b402288b317d1011606580a3008a22245f140bf837a2d8a05ec1bf03760512052c8d30abd011602288b317d101161a38d2917d2028c5f38647017a032c323804513b2028c05280d717c6312c5f240bd817e02f21a3cbe30196) (ReplayFast.packedGroup 6 0x60c6c3472f983603fc15381450742320a07fc7c90ad203fc60a872e81ff362c07f472f97d61cbc5f440ff855a0a9c03d80ff181d332e6828d869857272c665490197d207bc44a8be682eb274c0ba412d9c5e2fa45f18d8f113e30aa095c12b025a24026cbc64716b2264a42dc69910b5321e6438bea9b2b0eac67f4ac995922b326c9c3a5082936365f487330475362e0c180170ce61a6c4da4d8997ca2a640cc4d87946e051414b858987422ada171c6bd05c5045631d81150b1108165f3833b0409361612f875685ef191411a403581be00d417b423b97d208ec60b823c9b07225459c4d7f9b0207a46bf89d31671360655d89d1167d35fe0f4846116791a1e35d86e904f21a1a2efcbe50f3a2a444bb87c70bbd2bb608f8aed04ad21f6135887c940323bc5004d7d957215ba6bdca0f14220d140f488ca86531ba45704169912a05a41948be89367051c4d98bd2972f2e5c0cb81489af30a046214d7782a20d125f9c91517e535d604c8d4485d705c45d5415985d605642d142118482061c1084ccd8d3215b4666474f8e9e052262cc8c706bd262e293898a8bb32f940d5836118b217626adcab91ab32d6459a4d4388d6128a4e4ca2107ee3ee2110c25f04411c6e4e4871a95632ac43424ca38ae61bcc606461f97ce1de42f640b99946187a058c0b1017216ea6a0c77f028d34a633182b6964b1ac45924cc7908e0512644cbe314fe1e046444cbd8d5635625aacb5518ce32f2659c4590c6e2faa639c69b04d61962623c4a712c214f42938c4717c5313e2798d5a83bf077c720817b11aa386c70c8c4f1c85076633181d883b72f8c02181da841f083c5f3454987b6152262fccc71965312e6398be8821f043c5f34acd93e2312a3f5c8ef159908b606a87ea8433086411642f7802234a2068c0d105ed29564ab8c5e93cf08646a04851940e214239cc73917c526ae4f38be8925b09cc49646c58c861b120bec00f02f906660cc8be483df0f7c0f745ad935616b233fc97714a90f561ea867e810f121c14180db010d27de5088d428bab17545f242f593ee0bd2429c9f710a535ce293873686af09e41ab4d71812e260a6b6c01d0032095a67ec023003e095a443cbe9037a221a600c1ab12ee0b0a533c3a509ce12924a9ca110f71002654b8b5700111ce641a89528d8718ac59c46b78d861adc572456b86062f62059c56b0165011e2248047087d14860c585208a930e7c67e87488a4318a422e4205840a2f9a15dc69b0fe60cec15d450d980205b21f6c3ed14ce14346b68be50a3614842a487cb02a21ce46a18a8a87db2fac6b683ed07421f2c6a38be887db146c5f48d4707da1f2a6b7c189055915261dc85489adb03c40798a368b6716cc1e084489ad7191c59e4d698512111a5cbc23b00662e5a286cd690f9605440718be3013a146c2868d650f022a2a223c447182e11226b4c51b1ad203cc0788a369ad30e841f64d6792da17aa6b2c3ab08cd0cbe1a7895b065d358e0488263054d3586074879483730b4c0dc4d5f84ae1ed23cacbe50a1e052c3ca85d69abb1e1415b4d5b86762ffc0674873873e127a16cc05506010aa616c82a88fd721cc3f54d59812e0aa2107c7290292083c1804d5797d2075431f836118e5355602a805b029205f40a24c7388ca08ec02a8c7280d301cc03482ce9aa72d645538ae29aa32ae46a54033847600cc0d74ccb8f8e2a5407d4b3999962ce2251c09709d6128a6a7caaf18612f3e5e78bea97bf185c5ef4cfb890233ea173c28905ce0aae04b82aa9a9b28244cd4d4b96b2272c57144f384be0cec2794d498ab2133c60b84469a8f097c0e781830e5d2b0619e869d04d62b026a2c26b0d3a245267fc45319fd350e479885c92d714f420b44db878626e426d46a58a721a941d584a6819303244b54d41845a330a69fc195047634f60458756875f0ebc0a2477585a61dd269dc1450122260a692c0971a4a0aaa69cc9fb151d261e29e83031306129c04b8986922711341d98913152a133a489ca6f0a7a244a69bc4e70766215a486c90d1132226c1a2406d80da349269ac34515a933d624f840f013a33d2699c06f0a15247e5c68a07123d343e5f481c10c7e279a2d6d027203a40ac2d690411a1d34c61d28bd69a5f31bc2204ccb99962cda396c6bd0e5a18f2696c39f06422ada5e5ca8b179534ae0a283211a53231c52c4c7197d206f4638498393061282692c07313063472628c6d717d238bc71b8c509a4739c445e8e8d0ff1019603280690941347e5f1878b14fe0b7268ec07300da128267cc7b11a49339e1278be889530eac254422d91fe1b5c71b8ce11ce608b406481e499b32d2459b4c3797d625dc3f440a59cfe02921a3c347206d24960468924925b0034145860d8122183212bce411c862fa412b892c8a0f128423984a1093a27bc2838a6c93cf091402a84648c0f2f9c18187330c0d116e53e89e683cb23fc36b8e3719c2097422d896b1cd2156c0f28c370d2533463e38c9c99570f7c6554ccd8d7e1a0a65ec1890bd216fa337c78d155619ba492c18b124932d64ff89fb162131164f88c44995707542b9863f0de6185c3094ca980fa01dc2e04b2b965616f2651c26517d50bde17b8afa876b0ed42f042f183560bc264ec9771969326e3e38c14992325dc4778a469913143c509447f88fe0fb2643c0af1285)) (q (ReplayFast.packedGroup 6 0x2b4315805d17ce2d2422e80ad00ba2f9c44a83090f920c743158b490252291c0518be910121d944ad818d008a0eac5f586ab0526351c14f81750a7a23f20bac62b063a0c4c3e4817501e6038c14a852719e905d65378a7114222c8c5458c030c01028e02e8be70eca2fac0568309063a18ac5a48be907560c9c355845d1a8e062405185af05aa0a242098025177504a61d5876517d6225447188f711ea1aac22e85c50312028c2d782d518a60a2429e85270826198c5458a6d14de0d1440281748147027404c80970a160a2429e84130cc60d9a02ec0ad0c560c9c191831d061201740518be9008a1a64056862b06460c4c3e483ab025206041d588e30a7a149c3178b5d10122adc239898a8303105c22684850e9201bc2a48423030104a63e4831d064620cc41880ad00ba255c0228ab911c61a645f481290756063c3158c4318122e440b88beb132e2c84500418f8c562ffc19383130f96063c1d588e30d32255c3e48a010c5e14f439b88fd00ae361a0c7cbeb031e238c34c862f0a7a1cdc5dd418f96ba20240c78be900c6015c4c18303032a36320c7c145029a016c39b88b50b7214f44c5828914de11cc1a2806d163e1c343ab8bdd0a1d028e3af86ab0316027402b865901460eac290893f11de171c5a488bf17d614f462940a39572063c3af809703161aac31583a3090a028c2e385ab17fe05220c7c6ab0cb21d7c04b809d031618ac5ff83ab0a42171c5a48add0b5624145be8289029205142398c11000a310c29e850f057622fc49d827c83031ca4180412997d2011434c80ad0c560c745ff878f02520c4c1918be90c8615444ab88e30f921f2c0c0806300ae0c0c4c14181828a20f439b8beb0a7a18bc500412983021932093cbe9048a0b6202ec05d074611b455b405d863a2fa409380ad106e20d419183090d9218ac5d68ba917461f7c3a3818b1192081c1818025028a018c02e8968824f30243a540ad873a02b40938be9064e18641f68b38824f049c5f488951292251c056839d106220cc0228323063a0c4c18482370f9630240c08c43038e063c5f58171175e2ae43b181290d320014323820f09d60d761d58576846f0e8c23f412797d2226444a89491136251c056839d06460c240c589c106120c743af8097013a1ca4002850f024e0c743e48237186d049e2a5846b0e660ecc5ec84df09c202d43648126846f0d743d48c090f7d07be0c586ab07561b4c5628c10815b0e74022832706460c7418483ab0c5202b44a48941112a24045f487470d3207bc44d8899068a2ae434c8be9075618a46578009106e20d43e4862f0a7a2a0c20b873701660a245a9806f167e018c4ef83b117d630241818237028907be3af818b18320274562896b117d02b618483270f920e7418e8ab9015a07bc5f440ad91962cf432380ad12ae32745f5869908de1b0434540ad875618a4657875f0d56062c02b80970b8e16ac1448149073622d44b580ad028a35dc0e8462f913622641a283850c821ffc3dc89de8a372a0c52b80b2876327dc1d8809d0ebd0e761938be70eca2fac5a842c1912a2ae46c18b410c2e191c309429b87da2ce209ec77f023903fe2308afa808b2f9419380ff008a03c40798818822b0e7405140ff81fe2f8c09e8114838f19345f4413d92ae2fac193831d0f921f6c500889b113218bc57b4115863a0c2434d82c103160a9c04e8beb12ee011419380ff17c60c8c3e48a7f07da146c39c86810fe627ec47786c90d7a29dc54b8a89194e21645c38b8117f204540b88c43038d04565a9811502522c1c085813d12822d0213ecbeb12561e82081cc7f0291011619382c101fe2f8c18e87c9061229fc13e80ff17c60c9c1608c2b14fe0c8c18e87c906120a6c54786411086274c4e8804517c60c74193829b151e29fc3e48309127620242e7890b013a1aac3fa4045820601144ab8d1f178225343ff864b13bd09f65f58977020603d434d818b0fb60a9c4c889fb00ae274c6528bcb0c5224140a88d8681eb2f8c53f89571272327434f80f511322f2a022c62918e61a6c0c5890505aa0b4c4648bbb029209f41d3804515550b06193831d01fe2f8c5f389a90d362f9c19387c9063a03fc1608b4b168a2f8c4ff8be91a8e1a6c193831d01e62eea4ffc10314fe32d44bd8973128a29c453689dd15122c8c1e48c2693532fac3b287da9033120440c4103912a2f8c4ad8c3b0fb6040c4c842c18d362f9c5f482c119560c9c18e80ff112a2f8c18987db0eca2fac1bc86c113fe329c4218b3d0c8e19ba160cbe9064e0c7407f8be717c61a6c1608d4717d61d944ee42c1985603cc5f3831d064e03fc5f182c10d021d945dd8bea926b00fc4d441c781e6071c2c487ca902b0ee46a4410391ee23d454540ff864e0c7407f89ff13f6032a07fc0ff064e0c743ed40ff82061f24071862917ce225430b8be5185618ac06d80df06460c741848ab91b0615bc46585b117d227441b98d870a4605440be8147102a002455c8895150229e453e80ff174624d41e440ff96fa1abc07f481594e2156455581491b1620543b3493592ba1cbe4b981ca81ff060c07f410397ca0c9c1918309063a037c06d869b02061a6c5f2832306120c7406f80db19960a5c0c1853b01fd040e340868b0d921cbc3e481031b0e1b046128beb182a24ba397c72f13f62ae449a472f8e5e) (ReplayFast.packedGroup 6 0x134c5f18be505363214193831d00f623ac1f78bea80f7011403c857b0afa1f2c2698be317ca252414d8a37004a05340538c8500f60c9c18e87c905c627444f683ef17d50b8e55f8573053e32144c7849716722fa4323862b131a0eac29182890606025c28342d197c6053c63d8a8b1aca1aac431853d17ce190453783450a6a1d044028614853715f447a88f70cf22dbc545829b0c810a560c588c880f72f94189831d00f20b4403c8023003e25240228323062615ec2be84d317c62fa4394823b00f6065414a8c7285a32f9c16888ef0f1a2fa2168c313063a011403c8023003e2afc1938323061215ec2b98c85058211bc571868517d2191c360823317d6355446b805712290b064e889d3178227b45f582bb83122cba14fcb591a4d0a5633f8bea8523152c5b4428787ba35a203cc07901e601140788a3680f301e45f240f59396356a03cc045064e0c8c18e830900f215ec642857d09a62f8c143804500f215ec2be84d317c6321455f8327063a0c4c1848c2b01ea0f8401382910b32339444a856f148e2fa4291899312ee113405c4291808a01e42bd857d09a62f8c6428327063a241444a8a4712ee0fbc5f540f597c61f240a2829700ae1a143608beb12ee03d4153818b018a2f9a143c3ef08de0eac4078beb0d0a25dc35886b9018a2f9c0ba895717d207bc4c184a7013a14f4299835115ca198c3cf417597ce18a46428863199d031644a8a4680f3011455f8323063a0c4c3e483090d560aec5f1807913aa272c4e889d3052203142298175157e17fc314862b17ce0e4c323852317d105d6464895b17d20154291840b0c8e180c1c98b4916962d141d58453003205d420985bb106210e4025877d06cd0316189831d008a2f8c55f8327018a17fc2c585970c52189c310862b17ce0e4c3b2864717d22fac3c68b67050e2fac01083b3155632fc2a282ea850f130c36040c58f920c4c18e8323008a1aac5f18291064e0c241718be7041a2414143895714aa0ab44da8ac5075605241d980c517d2111c2aa8545101e2b92143c6ab17c62fa41d582870fd6053c51b407985760a5444a8be3148e2fa43b28beb0f920eac0228abf064e0c8c189830900f213ac273829f1aae0b44625407997c626443558507013a0b0429e8078852b0aec5f187c913220114191830917ce062c67289c117d21ccc14a8a3686cf340411d42eb895e12c458a82c885c72f8c3b2895b17d20eac143c78d17c60a1c53f853d11fa0b8420b42878f1a2fac171847313f60c0c4c1809d012e186c144828685c71b045388c810ab20ecc226844685c3025c1444291957e06342cc85a1031606245f38765112a256c5238beb17d20a4402784530a7a05d4209880900960e1411d82eb06890a46170818d08e627ec1a28bab060605c4148898285c31b0464083b3089a105c6a4853d07090a461488756814f029c014814485a3191c57142c194de202450942bb81be011406d8a36853f203c0f7824d0eca19145b38bea83df2f9c31481ee853732142b9853d0b02015c51b832117fa1cdc3158d8317cd0a4e4e58292852b018c02b89830d310886170859f116d07be1108be6838f0c0c4c14045808a2f9203cc69908de129a022c04513aa1f240e383dd07be0f6c55c800900f222542448be903de071c03c8327063a1d945f5818083df2f8c26988a31a8e03ec4fd8beb151223bc42c8a011702257203cc1c7008a27543e483dd06460c741848be70c5207bc60e8d05188600fc1ff83fb17c601e44c88303094a11ba0f7cbe70c52071c02289d50f920f741ed832306120c84269805717c626441d58be90e8e07bc2838698852724346ad42218e8e07be3998303007e1e7a0e3c31d064e1f6a0b0c46f07a1041e34c82e2808b01145f240e38fbe0e4a056c3ab082e2f7c361405d8c56185c59e4045864e0c74022869913b9011602e8be3008a228a04ac161012a046203bc53b00821c9a02ec31d0612017403b80ad128222545f48be7103a1d7c04e890b0a7a07ba056c07700ba02b403b86ab00ba0c8c18e87c9061220743af818b013a025c1d5862901c6295409440ad97ce1d945f5895b0d560c9c18e83130f920c241d5880f015a0eac355831d061214ec08388af04421dc422680ce815b02b404e85af054e245427782d505a2063414481750c5618842f686630ee214cc5fb8d7d16cd02b64ad8a130a7a02b2071c09d075618a4144896b174102b63558a011a522fac3b8844d08a613046b780ce80ef0c9c1918be900ee063c05680e3112a0a6a071c045015a149c07183ab17d2255c02e83230f920c245f38629195e1d1c094809d070102b61d5895700ba1f240e38293112a277c5f3877f0c5202b40944293863a0c9c33f8beb030108de1268c4a83031a642378180841f29ec28d4207871e2a2a0e3c07717d2255c02e832706460c243e4818f07562ce4160889b11322f9c34c83450c5232bc3208747015a0c0c094809d13dd063e30b863f0c250606360868a80ef18ac4ab805d06460c4c3e483ab015a04a404e817508a6060403b8c3f008a0eac18184a108dd01fe5038cf880ef01fc03b823a830318ac3e4805d12ae01141d58175015a04a404e832306120eac315869906ca2d24103840911f905d620b853d014504a66948a7480fb026c03e823a815b14ec63640a38826198c2c3861480bb))) (q (q (ReplayFast.packedGroup 6 0x11642ff4817924a242c5f28da501de205c46a817b1cee248c37b88bd1a4639a41798e731936334a172cbeb1cfa169c2ff422185ca35b44668220924b242c46a817b1d520dd4491881701de3692491c00b1cee1b92485c9231c36242c36b817b0016314473b86e50dee348c45e8e6919362f92491c90b0dae05ec0058ea906ea1b946288e7688ff11b423f490b81de36921aac54b0a4a19bc31a82271675067619d835482ef06740bb455b82e221e45f48beb06c20a92052c55b01492406009892c91e70ea405884a082a7054c282430986120512461c3ab08ee34ca45fc7f3060108762be8922814b087405248b7802a003433989248b632d142d84495813e1252449c647088122162358a668c63259431848759f362032426c043008217b2417c24917d11a9e66a8c5d0dc21a9a412c44d08a602e21b8c371059120765f88d6d119a1ab22ebcbe30a0604042eb48198d3604c23fcc145006e34aa1d0c015074232c23fbc8f318c1130e54284c28feb2edc5de4623961a188a233c09108cd1fce27e84fb15c91f6e02281328f930f7c0ea818e8f7f191c31f84ee833f1fbc0cf8144896309ac2584503909a140a258c46f0961068e5f38b4903451ee629e8527185d1ea67a585a90df91e861d381488efb272c5b941b78a9606da298c2690a61007600e8d308ee7348c36d445d97d206f422e476397c61ef431343278a9619ba066c0d3019a0c9a156c9d507ba2642040cbe7030a0204156475f860635c40a4474f8d8239f21dfc805077d1d2e22e87448e932fec73e47458d821d12164c64515c1019e5f580a900ce0b223a2c46f0a511cbe22e8be88e5b2fa469f8bea8e3305c46c6402993b62dd2013c029004d1c1e4db8bd28c5b18a444a8be682bb0d0c36e862d02b9161623e874484df161413746fb8d022afc2b98d588df31a7c53f8bca8da71be437d86e11ead097647f825c8d871e7454c882e835f06840d7469393e2270a346ce3719c1163e2c790368d1711dc51f465f93a614d22d1c0210046168a270c023003a1382326c279112518be5d689f516f9189e6348be287972f8c28783ca8c331af42b686508c272a0c16946038642262c39b45ff9d163a82023c047197117d635e846f0c79179e1698a7114122a2a26ec46f0e5910b64ea8bfe80e711bc216406780ce01cc26e4027804e10fa2e3c54509ca2f622e2c8cd15d915ae235856a8b5f11bc34e89828b47152c14345a18f161fda2cfc69d07020c744c3459792ae1fac2c5c77f13ed15de6188a25018904b67178be917ce386c096455387922fe45bf8b7c8a9327ec515451b81f629fc4e9817314e1142e3ae8a1686c72d241b1450797fe14a2277cb490725138618183a507b1137e4fd8a7f14e1130e53d8a7089631af44d244898c8e18fc1c942bf929e1cba0b7c6c902e20afc0b7447f87721d2222ec195048208ea11fc055048a08fa106cbeb034200cc461894300ce2e5a040c0810116083203ccf4b12de3d5c37c888507d6234c7d38707146a1c3c7de8a61131240bc81f856506f6085c441854f207640ac80d8a211f7201e47d141af835e2fa2221c95b112a30ea21cc9bd02f22f820d7c643035d100e4bb882487f7066c3b943d187a22a2a12dc87504b50f465e0813c8763148c4c3439d957e17fc611439b8512190c221874e870b25dc50543818046007c5f381850e521b4a1b3c6d3048a2f9a193c179053d0c8e20181dc863b18ac5a4875a862711346c9430981321a7443942eb968e257c5418b850bd5059e7a581670df90b8e59a8647035d01e679f807885a729bc6608a6c85a321c446242c1952204f44df42079346266a0f2c68d08b21a4a09bc8990be9029e44d89be80f72ecc4bd8b570bcd01e609b8f8e808b0c9c18e87c9008a01e403d857b190a15f43e584d317c62f9454881e5040e029c5f28c850c522f9c60a83ef17d5029e16089d5014e11bc5508a6e85831f2402280790af615f426987cb17ca2f8c1388a9103ca018c29e898b141229bc54581bf063a01ec0228c85064e0fba14dcae51381018e1d58c8517fa018c02b849e840f2f8c6428175018a25dc1f78bea83cb011403d857b0afa1f2c2698be517c601e413887c915220c241938c85063a07942378a05040e14f453789d313da0fbc5f54207875615f4642806f093e015c51b80a717fa05340128599178227b43b882ad17d60b4c14441e58f922a441d58c8514d6262c4ea89d113a60b045e089ed17d6154c1448771082e00942cc81e4819f113422980ce83cb358c51b407b80f21f2403d80db00c603c402b8be317ca281c548827114e214f46b2412d84920792064d03708ae16444da407b808a01ec0798a3680f72f9403c8a07008a1f245488aa514e214f438c857d008a01e44ea857b157e0c8c18e83130612134c0a28be3004e009432f83ab0e6e1dc42078be70b322254062856f06020bc4562888f040d01e603c893f12923e6c0228327063a1f24184807b029e036c03180f100ae2f946d280c911c623d416840c991fe1b5c0bd800b17c6314473b86e51f8a2afc8398bc30ae632142b686c1208e0a7c2c0902717d639f47a588d711d63a2c73482a715161fe473885a50316164424b8b3914de3a1c80a8be7206e04b45ab8b53151203245a58f370cfa07dc2d185a90dee1a4c5b0407b808a01e42bd857d0f96) (ReplayFast.packedGroup 6 0x17c0d580fd17ca25dc40888030f7a22544e889d512a6069c0a38151062e05c40ec402f88de1ef44728beb03ba053c017857d17e90776230814702a2223c0b881d98f7a239423782a5005f01143de89571276074c01a8a5b005e347c694853d013a127a0dac221173d00e636b88a31b1d00be01c802e828305040638be70f7a06ac02f846f112a06d437a86f30dd20c7c36e832517ca25dc40d8beb147a29bc29e8a4b049a0c0432384970d2e2fd20dac0c712ae2f9c3de889508de1a641d58be5100625dc40d88e517d606041ce857b0afa1fb4537853d0b0202740da8d29183e04a20dac08513e905063de8a7f17ca25dc40d8beb01f629dc4fd844e827315ec2be8d2a820b2d644ec40c792ae031c3c5810b0f7a29fc0828be5100625dc40d88110b42173c5f581b501da04e44ea89cb151607740a8804514b61d840f1846103b2223c2ad893a827329fc3de872314dd041608281010b41042e02086630ec5031e23782090a4e042c39982090a7a1ef40d589570a6614ec063897717c9031e5f580c713da04e44e580fd13aa082429d85390a66042c39982410a7a1ef44ab8beb0d6e050403f8be482832ae402f896917ca02a440182890c2a365c1c940c782822f9440182dd013a260c5b880c7065105060d582c916e2251a09cc2090a7a1ef4537881b17c9042e104853d0f7a06ac4ab805f0a4e14ec56281bd0602107411e864702e2042c02f81ab027206f4302830082172a9c1b1810b154e1ef44ab8c2d11021df40a089e1150e2d1c58284ab1626258c30a87851919042e085805f03561ef42dc86290d322ada09ccac5041214ec293853d0f7a06ac4ab805f027206ac02f837e827306f4180841d047a191c0b88aa706c604e455385270a7a1ef4616877d13c22b4458241398cb60e2c085cbeb12ee25c44bc8137027203f4545855f0efe1d8408584c90c3504e65538cdf14de2cfc07c8c5f0abe04e43b0861503c604040ec465b954e1ef44ab8aa101fa27441c9861b0efe196c5454ac5841214ec63285270a7a1ef40d5805f0c5206f411e869919522ada561c57d17212ade4ab8ab713aa2ffc0e3809d05ba200c5f24ab794de206c5f24aad860625821c9c1010726077464c81d895432ae45368b3513b203e41a2432386461d32104c209048a090439986ab1541196e0bc865a9543129c1d2875e94970eac34c84a68993078c0ec420989922a840de86630c520eac10488b9149627546c1439391720e4a550c1ab00be0dfa2a3c62b0ade151c4c9486b955a21aa4a3c27907dd0dfe0e0837e8993251c26448c587821102264c4c9075601142be857b0b0a1fe2264caa100be06f44ab8521154e132455b449f87561a6424f44c983560d8c4388b490c8e23142648300956f18a4555c75b14ce0e04554c69d0ebd2a860de81ab00be0dfc39983ab09492a3e1238b24950b01147544a81995e142467f4a758c2e18ac3168b3694af1aac2544a5593f62df2526cbeb1cfe11646794a498b522aca523ce87147f11645cf4a2d9cd2170a20cc3ab08312586253896109422f8c04e853d12ae186a289c9d50ab2144c535450993aa14f42848a6c9457091402a80748d1f1ac4347863c929f3cfc4a745a192ae16820c7c573031d230e34c85271185158e7a0856288e311c45cd4a258a7a149c5394a1197ca2a443e3897715cd282e5ab8ad691a73e6c64f42ab85aa0aaa370cab311a608d63708f528057012c0158234940728b47c349ff8f8e2a924fac03502890a565f3833b052927ce4e98ac293db2fa465549db838e21be4c38c628c1b02bc238860c82bf222c209415782be055a227c6c119f511262278545089114be540852f0c8103fe4e980ff1515136626c8ae28ac315844378e2f04b9273e3f987288d671acc35d888a938f052c3ae8c8a846f08dc5f445c39a262e7c4a184590b85270e70c84f31cf926ce5f28da5113e1572430cce110f603ba273c3e510c108de27584e7046d26a6619887b0cf919560de86548c7f191c31f8b3c934b09141208290932f11a4647498f8d7a0fc21acc35917cd25be47f88bc92d7056c5268a490295170e73e8c328b7f170c63385be92232fbc5958910905f2fac73f84591d0e0ac2077c0ef10de38bc56747738dae30d44178e188dc71b8c3b94925911a23fc37288bd1249167e237859e8e971d2c5f445539552154a0b5c92302d5234e7b788d292433dbc49046ff9ede1bfa4afcf6d12411b4e4b786d292bb25bc7ac48cf919e1b4a4a7c8cf1eb107de74f81f692873a7c66141df83be39da005c1df001505ee0bd8e7491ff05ec73b488d82f6002a2cec88d0b3919f6446867c8daf2234739456191fe158221cc8ff0dad03be07785608433235c21c420d841a2fa20f2c21903c9067e0e4819e92830054696418f87be063a49fc9c7136524ee1908d868f871f0c644410f821e2f8a2adc2830ab524b64fd8af68b132d6468144ef87b61622083c46f020d08b655784ee837715f46bc403587c200d206cc0d90459034647880d082ef06ec0bb47f794061fda281c50317c50e8600883a082bb14e40ae44e1876613821fdcb4b1506359a12dcaad04b5098613083fa9257003c6c5486593e621920bec1cf02f910de0b984368ee71b943b949258db606c23b9c7730361242e4e7890a924703bc36b490b8eaa14d22ffcbeb1cfe)) (q (ReplayFast.packedGroup 6 0x6f421580d706c200442a5874a8857035c2158ab9085910ae218842a8023035c0de843d157210b41b081bd008a1cbc3608623015e0042216c9ab0c8e15bc2168b34887b10ac06b8361037a1b04218889911360d1439787bd11c61d2c3118559016a269c4a989de8863226444d83450f7a00fc2298d95075618b42848412885701dc5f142938766168a014c29301ae00a436042939aa22f9a014cbe50526112c0de854b01ae0d843978431005e0a4402a89ab087a10ac05a8293052211ac2a58507007e18ac515802910721752225c44b00ee2f8a225cd5117cd10f642f89a5087a0c0217dc319118e02bc60041bb8bfa0a5a06bcbeb01ae050664d8be481af06ec4718beb028211bc2258be70f7a06f45f2897716ba165c302889b01ae27445078d350ad624cc29e86af0c520eac623816f03de32a417d8d8c8d771fc4663444b97c62f9c1a080410e5503de1b081ae805f1b840058be511c600bc0628be700be2d740eb86430fa601141e080f70a960f74225828908d62d9426b866481ef255c471802f01ee002c5ae805f121a1aec2e7864307822fac168859713a2269a370cbe30dc2325211ecbeb032a34f411e46e18dc22f943e388e30ece225415f881b12f62ae42d8870711462f8a383c9fb058a29c2370cbe700ee2f8a15fc8e3057d1aee30283448d6f006400d8462858b2e3c52a8ba305891a5e79b80c68d1330f42b0465b9666095a329c69f0ca6051a325c8d3144107867c383f717b501ce8398875144201cc0f0462388de0c0c4b4461b94c241cc3844095812a2f8a22dc959168e116a191cb531686188a168c5591a5e1b7a080cda508d103b65f180ed02020424168807717cd0b465a482d081db186c5f3887112aa2f9c5a48751112a17b4076832303b5186e5f18077808214ec1d580770c2b31bc4f140f984323a1a07bc0f901ee2532168c955112a0b421eacabf155e0f52303c1731389173e1b0800b09b2017c5f081d7035d15ae1a28a6c88772fb45e14431886210ec4d5856a8b73198c3cf45a18e1630d22c7c6a71f1d163671b886089cf252459c42a3a06e163c282858d00dd0a7615181711b0906d673f81b517d5086636b887b1869077e6d280ef17ca227c5e8892312de0e341248e190dae20ba005c00b03771bd4293847707ba1f6a085c78b0215069e14e85ae8323238c48f4139926e25aa005c00b0de607540c7400b89b2181400581a717c902ae4e58b5901ea125c5fa400b80161ef44f48c2d0a7a02ac23784d902722fac46b8c1317c22f9c0eb8629155505be5258d95060504e629e846f09b204e45f381bd0c522aaa055c7bd09b218145468d4d137e1d545f2400b89ce136410c8beb11ae2f843de8c13008a00e45f381c308de002c0a780d717ca1fe42cb800f037605bc527400ba08e1364302821917d6235c5f080f90156169c3de8c13032238bc0ef82e51cfa2f9c0e189571516002c5f244e789b218145f281a78f7a146c53f88051026168432580ed179500e623780170af62502005c89f07ee3e6c7c385a91e96002c3758f370dee1bf41f5870117ce092470d846f1f8a409c34c803907562f9c31487bd068a19045358a81188e160440281a6807341cc6d280391d0e0ac45e48ab31f4e3ef4530855f050a139c33b8a21018621d22afc8a3192d069e0d3860684330d8426c80ab02722f9c10c814f008a00462fe893b00221fe21c6cc35105d086626c8605015604e43de895717ca0eac5f38629151606f40ec88e3039603e41a28a6b150215643a541d984f22f9c0de80450d3217f4360846f17861a0c185857b03de29943fc41398d8211bc30287bd0ece09ac44a88e311c22a2c1b080450d320eac1c68bc3092e1ba436e83250c8e08dc4b48961015e198c09c40ab89b218143de81d909b20d842af80ab0d8211bc30287bd0ece09ac44a88e115160b4c29e8a4b071a2f0c24b86e90dba0c943238236815702ac5f341d997d626f410c8a8b140a29ac5488be481570d8402f85fd015611f423d828b064202f4022882a815702ac470813d17c902ae30a8aa707561a64314855f09b218143de805f15160b4c29e8d9500de292c2e781d901f2070c0bc89a30b721c1c144814915be105c0558d810a26224a0ecc1d91669173e2e78a9117c9185626c86050f7a186c5f28a910bce14f452582410c2a017c54589bf01f2125c0ecc1bd02ba1ba432381d88c370eac34c855f09b218143de8be51522179c29e8d9500de292c2e7861591c204f22e7c05f151626fc07c85ce8c0b237c44c8be08b9f1a643448279092e06f40ae845d1786191c0a486bb117d157e3de84d911c62f842af838f17c9157e44c8a8b154a2f920ecc1d90601156e7438a3e89b3251401744c982aa093c46844ab8a4e076220eccd512410f9e34c8d1680a3149c1d582c9149601444dd8c10873b266c6a68a051091069e04e81a687272ae43de8325112a2fac0a8819b1a160b8c05a895315150186030814486ff2e3442842c987561a6403742418c521a641d58cff00de2442110c9f5011f14ec047849e84132754190819b05c5031e79f80c683c72d6426c41dd8ae6185c1f388c283b30eac34c8a4b00de273a0dacc35148d069e0208d28828327ec57b40fd836a0792063c95d0dc100be0d5805f018e2f9c0a089d501fa27445f2880312ee00bc0a080c717ce) (ReplayFast.packedGroup 6 0x1dc2076cbe517ce2d24438895500222a445e08beb0d7e190c3c781af118e0c94106814f07aa173c0ec40a783822a9c66c807717cd025610c801101da089c0088095014e2f9204ac0ed113208640e1804111ae004410489d513be1f344cf879b013a190c29d831317ca177c54889770682025456981190fa60592104c0ed1132004444d89a30411089e11380a717c9089e29d8bb7154e226444d89a30082235c11389df16521f344cf8483013a2f942ef8a110682142c4ca8119136233ba113c8991136268c104cbe5152221b2076c8d701da2f842ba40ed80222f9454880ed041108665f38c9b17c9083618281d3039e0a320d7cbeb035e083402d827e83831bcc10c81c1031d08665f3887112aa0f7c5a48895109a245a050c0a1179d083e29d828b061108265f287c7033107663bc81470c3e18043ee852b0ba9029e54887bd12ee19fc4de8605014d07463a988330d8505de140817682db27441e8415f8976260a008c01113d9013e2998a4a805f06940834029887238dc344855d0432156a008c011005e00a40278beb008a09e43278bf5006a28da0a0c0351275013e64d8be4805311bc008802f02822fac014827906c20744315804f13aa27444e98b231782072c5f582790d822f0c192804506c22f8c3de86990756293c0b6805b14b2211c11e86631559013e0088beb04f21b045e1832506c200bc44a816717ea057c24b805b07c2191c027899283a30044017814117d609e43608bc3064a22546c189d517d609e43608bc30dba1ba41b0816717ea2afc31f8b3d046e1cb44b48289015e365c02d8a4e8397053c1528b01151505b65f187bd14fe24e433188250825057e13c86c117861b743748bf5149e125c0578647046e25a20a0cbe3112a19fc5f2411398ae0a2207bc11f119a196a017c01103b200ba06bc5c716e21372055c6f50115021629e87a480973e6c025407389aa1b12017c8b317ca1f1c5f381bd17d6386c46a888d0b4e39f437582490022411c7cd80850ac23e1c71788ff07ee11bc12e82e5186a3a1c158822f005e02ac7e2862901ae19dc3698f3707d6031c3808fa71f7a2984142807301861ee455540d797ce092470d855e81570114045802f97ca021434c846f0f8e2f9c0de80450dba0c2c01c83ab03de129c4b089830a66198c60e879f0ff2091c1218053005d022e2a583dd16c902165f58be30cfe226c4bb860512ae1f1c46b869f1a3e05cc53f89df02f211844198a77103e1f443ff83d280971b640258fa680df3e6c1fb87008097257c11a8920805f2c944b44029912a09e405540118052035c0088be712aa225455c85b107ba050464a804b08d62f8c1b0854b005e238c0228be117ca2d94192897b12e6149c1d5865f04660824037811280972ae44718b8f14aa2ea45f1889512aa1ef45f089fb1a3e0fec5f28973106e02ca014c01117ce035c44a804b12aa238c5f281cb00520894360803905f500a60088be701ae00a44718955008a2f941d5804b112a073c0e98471060a0c94407831903961f1c0a0836101ee14ec29e8411010a05b41448407081206543ab82db05be022c17b815e82db264c11381d081ef00445f380d717ca0b141d5804b112a073c0e98471060a0c94407831902822ae41b0806f01ee05b414481950eae0b6c16f808b05ee222a0e8c2a5127503de5f282c50756119c190408593aa0c8453784e310122f32025c4310f7a035c0088be7112a2f94162867f08de012c017865f06c203dc60b805b041e021429e84110226074444a89550e5a1cf20e8c1d10d81021606b801117ce25544718361112a2f9433f80f7182e016c10783ab157216c45f0897b005e197c15f806f0226021410441d18f7a0c0c0a48969000a0ecc69b80b503a217541a2870d0a1d083e1ed842f086a1fbc5ec872d060508261d58ab917ce02b43b8841713a2083c331862b0bda0d444338d40810b02142154113982e1134213842308a20a246258bd90e5a092c18f82ff101e143207bc01117ce035c44a8be50cfe2ae44aa836105c600445f380d7112a01145f2867f07562ae41b08085006a082407b84210d8214ec1d5889511c61ef44aa836108da31d423886990fde12741c981130989108629d8801009d0b8e210801117ce2ae406b8361112a275410482e3015e065418186c112d11086119853d0822013c2a3898d0cc60d4413c8699013a08f40e3441182ce1b02119c3ab00de013c0b6406f80de195c0b3416d8a8e105a0b3c0a909d625a207bc5470b0d013e2288289032a08cc11e823b0c8a1094210831f05fe092c5ec880f02d9012e0088be701ae22542188be515720b141b08e190052015422980f7204e012c042853b0821012e21e901507ee3e6c7c38019003623547178e371ada338447f88950cfe22f479b888d0dca1bdc0b383eb0e0216a47a58d8f04ba0e345e48ab31f4e3ef47e28a61050a2624817871508a62ae473f889f0f7a255482383ab009614f43d28457207e15941bd81eb1106153c81d902b2036288440680c303ca3692025c895009e275459a8a750c8e10340258464809f151c027443d8f7e353c4ea899288632f8c0088be717ca0b14451442b806a14ec237893b02fa216a208c055007a114c104854708210b1644a88e312aa072c4bd82bf0f8e2e3c55c85b114861c1c1628ba315120f243ef85ea8023))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c1d588631a2910965f183f50f3225944b683468847336c12f8c4e884305ec11940ed88a603b220cc26b0f550b5629382e482a7054c16a44118572052a204c34f1789101e15c850e87f70cfc44543e795262b32064c3f501920d3c3cc40ed807e03b21f2cb81145e212c50943e391ee2db21efcd8f13662f8a1ecc3ed01150c3e734854d07ea35b418743cf8c6e0fd21bfcb8114a90dde24d903a86b3240c134890686a33f1451142d5a06e115c2c882d519790c3e6198cb317e1098e80e826285cb11e4233423d940e266a0cbc7130b59058e7208e4304b2095c129823c82af199c330820a8027004c4594087810e24ea0a1c1ab15a504460cb85e90bc1037e54a87b1022101de4e6903f0aca1c0c5118a35203609fc81583ce8027004c06f807681df186481340df806a037c06d80e11275037e01a827906c2037a070ca371a8d037e18781cf052e332449d407791462fac4968ca317d620ec451801306b22f94754904706ee3d2c06f86f50dd21b747e2869f07262a2c1ec90151e6e16a403b881701c2037407283510dfa20fc06989f915761be45e58ae31b2229e453e8b5306fe1f8c71788ff02c60b9436d8bc90a3e03bc1fb8703146a0f7c80a87e114c2092c11381eb041e159481f89cd0c32409a03bc0770c32409a077d03720720d1c2fb800702ad01de2d480131146037c37a8beb17ca1a7c41d8a8b07b240541c98fc50dba1ba41bb8f4b208e0d64754807701a627e455d881f17962b8c3e88a7914fa3cdc0a1881707ee38bc37e824f11fe0b9436d8bc90a3e058c3818a350e1e089c0f5820f0aca40fc4e68a6107be1f8203bc0131146037c37a8beb17ca1a7c41d8a8b07b240541c98fc50dba1ba41bb8f4b208e0d64754885503d203ec59c8a91151218ac5a58f9b07ee050c0778701146a1c3c11381eb041e159481f89cd14c21f8471780770b1a36921efcf9b15221e745db8929136e287c51d41639e963cdc47f82e50db62f242d480771566257c3148a030926030c70c8a29135a09743128c3515de2bcc0ad8a1880ef3cdc2d48f4b11fe0b9436d8bc912be030c03b853b075626b470c830901320b6c67e85a081df16a479b88170dfa147c5e480770db6386417288ff01de36920a1d03720720fd42a6834716320154229803d000e25d40a18163083d0f665538871173a2d24376899d15d22b8c4fc8aef0c490f4e5488ae682af222c29f8457083e14dc278854502ad037e135801307b2037c1e943d9802622821eac8711692271a15cca9113e20ae21bbcbeb1076228c5f283770dea1a7c1ea437786ee004c01a83d287ab078c62a87c508c10f4e45080db1941079e32281e687a312bc1ccc4b5088d0e4e4be8a9714150dfe6d2811a85b31b7434a8684849b093416c830283cf0da40f3437785060a040a0435992463692127c24f0ac10d56823856485bf272c6ac411385be044a1a8c83b151607a417143418d322ad218fc1d503ae2ce218cc97506ed0c4e4ba897d17f10bfe503847319990be654c87c50eaa1762171c8550e7d0b6e34c8bd685a32d8c79f806f1ea628d466a870f00960b8a128ca8b0dd901d6128807485670f6411ec4fb09fa2fda110cb490c5634ca0e5d01505b506fe80a823c802722cc009801117ca2a443e38c9501f627444e98bc110a62a2c0df836108c2054464d88e5006a072c49d40438d3212a2009c01300ee2f9a009c0130af615f411040138022010c5f287c70a760eac01a8c95154a275445782b3002610aa159c28b1342088601a828b0441010e0218be505661bcc2378bc68567326c5f541438286209c17c423d847a20842b2820f05a207aa127c87b0d19047610781ea811f0acc699404388de010c5f283ab0a76326c5f5889512aa004424f8a4b0592023c04e82ff00ee18ac59c89d513a627441b08035115e2f041f3811d064a2a2c230815110ce0c444fa884d0be205c41cc824f04750bfe1d5853b0d320bfc4888309807a114c20642ff875615f451b83211331046e077887b02350bee3808ab3146a1f843878a6117690b6e80d82da85ef1c043f08a350c350b8e1138a61042e1f5c10742dba02a08f44108565041e085c168c37b058b1c4c12582bf86fa409a14cd01b047908c67dc8230851b1b3481e427f87ca1c42131c3e52061092e4c48710847b262481842399f4e1c1211ac88d0dd508ce44686e4844f41cc38b4219a0e61b52107d0730915083604e85dc841314b41ee835483b72d242cf41d99a1e10b20e8c00f180d02562328094801b00341f141c18f7627ca0d7ca9505a106b646e837e82db11bc347416b84c618320b2c13b0b3903561ed847e806b003401a40d181aa034209dc5610dad04e64bb87af03a10496132869b196d046e0b58ce082330fac38140ed8c521062021cc950085029e0d5872e812b08e41808171035618ca021c043112a01dc5f3404380ee2f943e381c1014e27444e98bc100222f9c4aa887116921d9c1ac810d12f625cc0218b9d13e2116c429829905d214546718b5b14f204ec0928af115ea2fe409c89c680872f943e381c1014e27444e98bc117ce1d9c4b989d500222554022890f0086296c4388b49021a0d6404a8beb04ca0d84548853b062603b455385b10232002c0b687dd02a2175405a81ad041d0466021853b03b61d342ab84c9023214ec08d41198512) (q (ReplayFast.packedGroup 6 0x1b6c80a8f3717922acc3818a3501863e3c4a58a61139a06fc389901b044e288c0f586c7041e33b42b28bf1207e14146b6851081130d841d58a0715222a944c589d5094a34cc27484e5097212cc25f862114a6111c3ba80ce80f3386475480270dea39f403c8e7d07561a6c23f846f1f0e16a47a584391cd205ec70c85611d521b8c37e83eb004e1bd47e28be90856411c69186db1ce22f9c5f28be3022e3cdc5e48ab3027e38bc12e40799cd2363c2b08e711d0e0eac34d847f07ee3e1c2d48f4b087205ec37186fd07d63f145f4842b208e348c36d8be317ca227c81390151e6e2f245598703146a369433e84831f1e252c53089cd037e1c4c80d8227144607ac363820f19da15945f88479207d009e013869b00f211bc1c4407997c62f943d88be700f2256c80a8be91cd238642b08e71087205ec69180270b523d2c21088950e7a3cdc37b86fd01121a6c4ee8abf17d60c6c064cbe312ee031447588ed14fe1ec428d8bcb0e820efc32f40898f6222544ad873d177e411c34d89dd0afa2afc8138f8707560e1c1f7846f07d611fc5f58e7d12ee3a1c0628045063623b44758a8b15c629d421f86471f3602241f0832108d602440af40899f8a3cdc2d48f4b0a46244c177850505622f2417d4079804e1a6c03c846f071101e60138c0d17ce2afc5f48e7d063639a46c78e190ac239c47438be50d36009c606826b17ce01e406485a91e9610e40bd8ea90dc61bf45f4842b208e348c36d8be3113e409c80a8fc504e23cdc5e4851f05a2250c33e8da480f316a47a58d8f087239a40bd8e190ac23aa437186fd004e30342be8abf17d210ac8238d230db609ac5f18be50f6239c45f3869b1f0e0eac56d83ef08de0c6c1f5847f0d721ac473e8fc517a2072c7cd8465087e133425e89d51496111c299845114a61002013c02717ce2f940448be517d2009c0048be317ce22543b28beb06c21ebc4ad873d1572036465589911a7216c44ea89d313a2156454483730d8219bc2218647091225cc0718b4b00f103665f18be517ce2fa40138765112a2fac1b087af12b61cf43c686c108de0604392803081132fa45f188950eca2fac1b0852707ba20941ec80ac80f30f241bf403188de00e434d804502d634ac51b86630062276a013cbe901b20d841358ab90d361b041b8802707ba12342a583790af615f45dc87cb118e082c0998277015e0a3c10480890eea0b3c5d7828902e20894218402781b21b045f4836108b22f8c5f287b10b523d2c21c8e6902f638642b08d2308423cdc37b86fd1d521b6c5e4851f0856411c1358e7117ce1a6c81390151f8a009c03c89fb14fe2644421876b055a34e454b8a89084a0aa473f88251d0e111c5cf83b301863cfc0378c81009628d46b68a610e1e273481f85d3207640ac80d864b19da2934717825c80f32f8c5f48be501b2009c7cd8fc50b523d2c6c784391cd205ec70c85611a46108479b86f70dfa3aa436d8bc90a3e10ac823826b1ce22f9c34d889f204e40547c383ab07ee0604559847f0e061f8451a8a611b4a2f444e68165092e030c03c8b9502a6065c6b686cb0d6a33b471780a4855327445f18a7f0f622ae45d787f7153e07a452a80ff0b622e1c5c0818d10960c4c5fc8409142622b404e82a90c61009e1b883610f6209ac34d8a07152209c467c846f0a7a0de421683ab0072129451b8c59118e12cc25c84e909ca009c217833081b32fa45f38ab901b20c6e14983dd08561a6c1d580390a4e0f643f68ae302fa191c29185b502910c3e6cb8ae281b32fa45f28be701b22fac1c98baf1cfa2f8c3d8826b08562ae434d8fc5061e29fc4c887f71a72274454f8c7b151207a452a80d110f216c45c38b81031a0c4c4258bf90c76284c4938984861f16a47a584391cd205ec70c85611a46108479b86f70dfa3aa436d8bc90a3e2fa421590471ce22f9c34d8f8707562acc23f813f1c5e097209fce871e6e3d2c2498497018503665f58be30f6209ac2158ab90d362a442378117027e29fc1f3876b0d2623c41f680d904160d3c3cc8410827f0a4c2a583dd0d360d7418784b908a6111a08bcbeb0f3a281c5d787b115722a9467c87870986274454f893d1506160410681e9028e16c407f81170c720c6c09f8312864f1b0419343bd941a0ef2187c69b0ebe00e40be87ec81932f8c3d88a7f0ed6032217bcb9f09ee125a0e5d01507ee1c0451a8e871f0e409c24b86970fc20bdc5308457039603745ca830f0789125e73485c3173e32cc07b443f8d921a6c237838917d6119454884cd097a16bc5258091144a24ec1908a05141228cc0a6805b1082191c21f448d8cf2351c242848d0f963162081c9b517c6020446481031741124e80a902707ee3e6c3f08f871f1e3e8c13d89cd0e0208a403b8b9508ae14140cb80dd0d6e1b2c1878c92881319242048a128917011405f44839286030a23fc46f012e13ac25044799966115a236c03f06761caa17dcf8707ee0bea235c28b12022e4a215c6f30855119626884c70d09116e350878d0291112e2c28144875302c41d484a6887b0cec0c5869b04d628dc65889b5086b1e840c485ab0b7d10c66cb8aff088d10be31a8a52885b2a74538442b8ae61f221e7d027202a3e1c1fb8ab30e061f8451a8a61139a06fc389901b044e288c0f58fa3041e3e3c2b280c3207e0f3c33b44278c52) (ReplayFast.packedGroup 6 0xcec0de8367087a26d468c8359027e015c029814900b22afc0ab8333074e02c45ac83610b82136c5f585f9142d04fe0c5869b136a10d43ea41358c5203641d58d14800f09ac04780070ada263a003c01f011e001c5ac869b0dea328c2408a5f13962b8a003c01f16b2272c0038beb011e11bc09a86f302c104d61eb8ae2800f023c34d801f17c62f9400389770f62272c485889508de110c47c83850df623ac47681350de6078a003cbe317ca1ec400f800714fe30ba003c3ab003e2f8c5f2808f0f6211bc3dc84a5185e2a0c53d839316b2242c4e58f87087239a42108ea91e6e0dd47e290270d3640540bd8ca307ee13948238ae3157a297c65683d7040e1b743748e191cfa3e6c2b08e711a463a1c36d88cf07d61c0451a80070e1e089c0f5820f0aca40fc4e68a610fc2031c0ac8b9e800f107c00383468263363c6d283df1351023e00f8be317ca1e0c047411797ce097c19d8367055d023e08b808f003e2fa41d586ab1aa22f9c1c0846d0af1045e04781dc81eb2fac1b0825f0f19023e5f1808f17ca1e0c00f408f811e2afc5f18be50f62007c5f486ab022e35443be80f5185e27ac5f3862b038611cc1c0818b0e42261a08bc573011f2f9400f8be30f062f8c5f287b1003e1aac1d5852117ce354430b890903062ddc4f588fd08e6024404740e3860612844c38b2c81c3060c133856881a3224406840d987560b52067c6f50915032607480f6818b06f44f2819d0356088a013c7af004d030e4198cea804f25dc2ed401f804e007c135869b08de04c200fc027003e1db2050cbeb03420d8435f8c38803f007c5f480270c862f8c4fd8a7f0ae202841e0884317ca34e432081af13aa016c34d856d0d7a0a5c5aa85b2814b0cdc1fd40a1803e2f8c1388be481132fac0508148803f009c5f48643003e015422980a30756022429382e5118e15c43e586ba8113009c5f485710c86007c02a845307562f8c5f287b10782148c0d7844113aa0c845378acb0111028e1dd83db0889022629e8466803f009c1d58be90ae2007c23a852705ca02240a2401f804e2fa42b883ab17ca1aac3218be30f62028c00f8021012e0f04275875f11fa27bc23984710a122b1c53840a3804e1aac26a84e102922d542b640898c86016c1f981b680f30ff42c2406f89aa0ed40a44067837a0f7402d80f31055012e7348e190ac239c45f3816503e60bda018c33f101d009e013862907561a6c0c585bb04d60cec21389b50b560f8401b82891319009e0258be317ca1ebc5f3895b17d200c444a873d004e1bd4192831504e203240338beb0d8201145f1846f0072059c5fa816b0afa01e451b8d2b00b6211c331845b0ec62874421406797c603245f586c1104a29fc3d7895b112a1cf455c89911a720ab44e989d10ab20dcc33784430ade20241d580a28097012c0188be317ca009c37a827101121b045f485a91e9610e4734817b1c32158475486e30dfa348c36d8be708561ec479b8bc90a3e29fc3b58f9b1f8a411c7389027202a11bc1fb81670e02115c07b8a350e1e089c0f5820f0aca40fc4e68a610fc2257c06185c31c5e0972025c03117c62f9401386f504e202243608be906c211642d48f4b1b1e10e4734817b1c32158475486e30dfa348c36d8be708561ec479b8bc90a3e29fc3b58fc5208e09ac738869b204e405433a89911a72156454b8a890552109473f80671d0e03dc5cf80c300de3cfc51a804b0e1e29844e6903f0aca0dec0f58ad9207640ac80d864b19da29345e840899cd2363c70c85611ce239f47438beb1d522f8c5f38be9004e1bd4215803117ca1ec453f876b04e23e6c7e29047113e02241c98be314fe1ec455c89910fee27ec4e88a9f03d221642d88b8707c9022604490151f3616a47a584391cd205ec2b086e30dfa348c36d8f371792147c1fb8701146a39c474384f7173e030c79f804b14c206fc80d864b19da2fc433e8da4811340542d48f4b1b1e10e4734817b1c32158437186fd1a461b6c79b8bc90a3e0fdc3808a351ce22f9c8138be308ae1c3c11381eb041e159481f89cd14c21f844af80c3092e2f4203bce411c8609640b182531462292a018c03908de01dc1d5802717ce1a6c5f28be904d601141858325006205ac15d8079014a051469588470cc621bc5f94031819e2f9c03b8be90856009c18a826b0dea11bc5f18be50f621a6c0188a910f620eac4bb80c511da23ac54589bf0bce139c0a6853d0c56161410e893a80632fac3c680310d821ba413586f508de1a6c338808880632c442be8030819f3e6c7c385a91e96363c21c8e6902f638642b08d2308422f9c03b8be908563cdc37b86fd07d6225401386f51f8a411c1d5869b08fe39c45f18be5113e409c80a8beb1cfa32447438da50cfa07dc5e482fb072e0f3a052c57d1a8d01e61f080e1064101de7c385a91cd2386475480270dea2fa4215904717ca0eac34d902707ee11fc03c8459019e11bc5f480790d8211641d5869b08fe0fdc7c385a91e96363c21c8e6902f638642b08ea90dc61bf41f580270dea3f1421590471a461b6c374826b17c62f943d8889f204e40543388f3717922acc3818a3501123e6c3f08a61139a36940b28b9f01862e547c781971f461b2c03b86b50a0a33b46b68e2f0149033e6c78be3113e36940b28b9f1e9610e40bd85610dc61bf41f58fc51a46))) (q (q (ReplayFast.packedGroup 6 0x3aa46c784391c3615844928f3712de1b6c46785a91f360fdc7a58bc90636172c5f1889f17d609e45f382491cfe36940f988070b2a3e8c5118e2f08d233b40f0826306ee01a481343fd97ca11bc5f586c102ce2f8c5f38d391a6e1ca45f381bd0c5230621fdcbeb17d22f9c5f1816107ea272c4c8836108ba11bc5bb816e86ef0fdc51181e1076a0d6480a8377072d0fd65f38beb0caa2fa21f9c6290e4e07f41b242758a4e09d21f5c9d514ba11dc67a43bf84f228dc0c04357957e2ae413c8bf484eb14f42f3419f84f22f8c66682ff0f1e09d423e8cf9064214f40cf421984320d5a1c5c46f07162faa1bfc5630b1d0d5e80a83d286ab15ec24284ee847f00cc03741bb89be2f2c3ff83be80d31b045f48361037a20f42b683c1034208fc03981bb00d22de21a1cabd17c61e2c0a6817308c2236c5f242bf8b4a16dc340420184f20d8437a83dd037a019c314812f0c9a0d5c21d80f106860804359873108250a3613182c5051909767548e2f04362fa45f382491c36097465d8b9f1e6e158a146c33f06aa0dfc81d82bf05190a764b38b8f17d61e2c4488867062e239c14e43e990762f8c53f87b7051e28e21f2c87103450a06140828312750f4e14c82c5044e0f4c0f54217a02a085a1ebcfb11445085e14c82c5044e085c1e9c20f06ce0d541be90270ff90f3e5c78ab917c60e3c31788e715990f265f189d507ba26421e2c17315d50efe474850083e707cc73f8beb023606d40f28ea9002238b21ddca6102b227343fe903b072d0ee65e4880702390ea61fb8a230ffa3e6c34b86b5043a1b2c5af828d07510ed61fb8a230ffa3e6c7c381e10d2e1ad4146821d16be0ea64e683978e260d541cb411d883a16540d9815702390bce1fb82f285a32e6416842779f8a09c479b8ced1f0e163c0ac81b302ae2984142821881f3288c0ac8faf09f233b427f8d5e8183046c07c404797ce2fa432183c117c6011c5f48be7037a2f8c4ea8321132202444c181c709d21394126875b01820bb2023c5230892011c1d4855905ce113426f82768753190c1e08be30a46133c205830309be016c69d4397866a0ccc0f543878f621fdc63d43858fee2b241bd437f86660cd410b437b8f6229fc49e8c4483c7078c5f141b387ee0462040cbe70c521a6c0c58081119226d40d9814886f30e041cd41d1866e2acc3f08a61050a17442ca8fa3144633dc389822703a2085a17ac9f117ca2a4453f87b10bbe0bd45b68a630a1d0dc63d8894f018e10747c3880714fe30bc7a5436b907a147215cc9770aed093e5f18be5113e0a8479b8806823b28d4530811c849729840ac8218838b2fa471781c4843333dc389822703d60746107849b06cd071612487b4823b2734125821906ce047207ec6f5037a09ac19d8583148103ae0e580fc81cb039407582b8802f005c0e281d0843710e41278be88327064c80e821a86ab41041aa4219a07e08621b3d03f06a90d6680e902a867f406c36743379e82257219ad04715b1089e82382268667411c368423987d608e218dc51f0e010bce37f8702827704ec1794315986a0bca185c6a71f210bee66a8f9083bb07745f3424d849a2fa217bc46d17cd0b96419840680970b9402540cf819e195206fc0df17c906de5db81b6826304c45f442ef87a62f92007c9a917d10036007800c84eb09d466e4027804e2f92172c11b0ee50b764fd86f517ca1e7454c8bb1040e279406286550fca06ac3f488290eaa0daa16ac6f501f50b465418b470bd50b3e47089be847f0684321823e85770eac3148caf18990ace6768158828f226c44c8be30f7a0acc28a8147127e00041d6844a8567053c3cd8a0911da05141068872851f0a3c5f1423193f62abc5c5897e83670e9c62640a383660fdc118403397d2190c22980550066028c463411f919a047c3ca42af910a1d7a103cbe9037a0cec5f28a99105a081c06142a9874a0aca150ce6917d2363c21c8e2f049e39c46d283df0095050e5f486430fa6050c2a8429b87d235ca13dcbe712ce09ea0cfc737033d0a3e3a087a68237046c5f4404d97ce06f41b3824502fe33140a2804d001909ee44b8a4484ef2f9c0de833b0ebe1a8c35482a10535097e1d5833b03de1292112c877176e2c4c5ac8aa71089088e1fb827a837f1e4c0df41a588de0a0c0d28a3707721cd210ecf9b07ee1f82104cd8f17c62f946d2889f0cf9012e5168249009507867cd81e0840f1ecc39d41e38f16189a0eecbe30a06198c1fa854d0f0a091468482dc839704ec74341c38f622f92061c0c317c906fe3c288310c2106de46b891b10ee100a0d7c36915c106a60be8302832f3e6c1fb81a882c31ec45f2415f82f219fa0acc6c71391055e1fb894a82a72a1405f413f954e2d641a9413596262c5a081c0c5135d034604e8102803f006400f408f9cd2386473e867d17d62f9c40e87b480b321a4068400784d6001a00fcbeb00421dbc6208c80800f001c5f18be9003e2f940ab808f17ce016423786e708da04fc5ac86f102a604d209fc33b027d023e5f18be9003e023c0038be500b22d6423781570d362efc4ee8d070d7204d40a9c9cb066a271209acbe7069a0e8431480d9026a12ac0a9415780b21ebc5f383a10c52062c34d8c2b185e14f423783ab0a3216141d487291a2a054e05e880a80b32f9c1d0862903161a6c13589050702) (ReplayFast.packedGroup 6 0x2f8c3d883ab154e01f43608bf50b261384640407d950207645028a0903d101765f182710f622a4434c83ab15722eb450386750cca01741c78aa5131618ac4e88a8b149635fc0f4831709da2be442740639a3a0b1a030cea91b1e10e470d8561124a3cdc4b786db119e2f9c3148be9049201a434c83ab004a1bd47e285a91cfe2fac5f18be51b4a2f4444f87b104e206d47c3894f018e01740cf902700c2405471784690ac6163c0d9811d02ae28d4530821902b233b423787b91b2a292c151824080c32fac03480250dea2f945f383ab0d3218a402e819f17c609c43d88be9037a1b743748361154e01847a58b5908de1df43dc8ad108ba36541648a4b174a05240b887f3047501865f58069004a1bd45f28be707561a64314805d033e409c79b8ea91b1e10e470d856112de1b6c5f182711f0e2fa41248bd1036a031c44f8da5124a233c7e285a91cfe201c2ca81b302ae2984142824b191e38bc234405d97c609c43d88a91140e19d43388aa50f0e262c4ea89d10a82247c699402597d609e40128beb0d3a0fba029c45506450096075806915722f8c5f58be906c22f9454887b1071e014c79b8ea91b1e10e40808e190ac225bc36d806917ca0f3c7c38be3113e39fc5e88be91b4a03040758beb147e031c2d48d511e96201c2ca8157124a1bf40d983ab1c5e1ec45038a9113160e3c55c8361025e3f142618aa50f0e01fc4df8a6113aa2a0c0a8889111ce0c442e5891f123a05c480a8b83004a2fac35f878f107a0182012d027004a2d5c5788a19207211a4031405386be2c0c0e985b100fa2f8c3d88a071522262c1e781cf03a60a2c24f809d05921a641d58beb04f20d841ee805317c61ec45038a9113160f3c1c7869907562ae44b389d313a20fac52e854100ba284c48e8b57106e20d45c480b280a70c7c0568221051219a451b819500a60b0a03ec787137e239c188817100f9018e67683ba804b1a646bf805d096e018c012828b044104be5f580f101e60efa080cbeb04f22fa41b08be3038619340978069140e18a45f18be515220e3c1e7898b020201a45f283cf0c522fac5f4836108ee0f7422e805082032a943c389bf13aa239c0318727123e07e41b240eb97d22fac5f3836113c901f65f58279054a0efa039cbeb06c220f40d082c30afe02bc3bb803300e501a67548d8f0872078c70c8561124a3cdc4b786db119e2f8c0348be5113e11bc5f586c102ce05842d483f71f3639fc06b8f4b17920c6c03e844f0c323f148138e2f01d6201c1b8821d14c2172c10c8a231f46165417d8f8719da29fc3b580f708d2369203ecea91b1e10e40f18e190ac225bc36d8be300d22f9444f8beb0d8209e42d48f371c5e07cc7e280eb06e2087453083f700d22fac13c86c103e63f147cd8f3701ae3d2c6c78ea917c62fa45f2889f03c6386471780eb100e16a41b08161047e3e1c2ca8fa314460d5421c8561124a25bc36d88cf17920c6c73f85cb00fa231c64382a5204e084c67b8e4106ee33b42348da480fb3aa46c7843903c638642b089251e6e25bc36d88cf00d216a47cd83f717d6035c7a58bc9063609e436081f31f8a172c5f18be917ca227c71780eb100e0d840b0823f1f0e16547d18a2308de059c100807d17d201a42378beb0d82059c06b8be50402409c7548d8f0872078c70c8561124a3cdc4b786db119e16a47cd83f71e962f2418d827903e63f142e58be3113e38bc075880702c20d8473f827b03763e1c2ca8fa3144633dc1bb8ced040633f4080407da04e405467b87fd072e40ec81b807d040508fe5f18a7f051e06ea101c46f17d61b040b380d70402409c7178f371e96201c6c784390ac224944b786db119e16a47cd83f717920c6c5f582790d8207cc7e285cb17c62f9444f8e7f1f0e16547d18a2319ee0ddc67682031ada11a46d2420397c62f9444f846f17d61b040b38e7f1b1e1d140a483031b4a155427086a508d217cc03b40eb9cfe2fac0758da483772ae45f1896714fe0a740dd8d1e84032fac360827906c2190c0d0856d190e1cb411f41f386aa11bc37a808b0e4a1f2a0f1cea91b1e10e45f18be900d22f9444f8da5023625bc36d8beb1e6e39fc06b8f4b1792078c0de86c108de09e42d48f3706c23aa46c78e2f08ba00a4403841d043a29847e283dd0dea230404585170406141a0f1c1f31d52363c21c8be317d201a45f2889f1b4a046c4928f3712de1b6c46785a91f360fdc5f580d71e962f2418d81bd08de1b040b3816112ce0d8473f83ab04020d5c31486191f8a409c2e5821914463e8c717845d00520a2440388b50b2a293c7c380af03c6188c45581d883e72fa40de846f17d601a4360816717c605841b08ab9075617f4314845d051222d449d814f015e188c54081d9141e07a206bc9cb16b20d5c571406997c62fa45f585a907ea3f147548d8f0872386c2b0896f0db62f9c1248f371cfe2f9444f8da503e6253c0348a61043a10742b18e2f08d101a67548d8f0872386c2b089251e6e25bc36d88cf0b523e6c1fb8be917ce09245f18be5113e36940f9894f063611bc5f5827907ea3f141b08e7f00d2172c71784690716158c37480d717d22f9c5f18be500d22fac1c5836108ba11bc0b089cb152a1ee416a816e81af33b41858fa3144608648138643078220f464380d7110d01a65f483f517ca0fec1fe8f871f8a)) (q (ReplayFast.packedGroup 6 0xf1c0b685bd04da0a0c14086c90d7207ec0f681fd06421fe40a6805b061a118411d83010f2e1dfc0b8863902520e0c05d40df80ae40545f482491b1e36945f18be5113e046c21c88ff1c5e0f7c18a82331d521b6c11780250b4e1a640898cf11cfa32ec5cf86d3020e3f140de8103009e16a41fb8f9b02e61b240be862907562f8c5ac818b1a3617040d5841b0a86037a0becf4b16c60c6c51a81351f0e1a5c10e8a61042e0584511417382262b6a0b0cfa30b2a3cdc403413590762f8c4b387b114fe0a3c34f83e91a3e05cc5458a73103e1ffc40483950a1d040619b8fc507ee3e6c5f28be313960f147c38ab3043a298410b8a231f46165479b856280af2fa45f280250d32044c0de81030c52057402783ab08de040456d87ad04d61a4419d818b033a31dc35c8593111624d4270812f0ebe084401b834100ae16142d783ff07a104be5f1896705a221c45a48aa707261ec453f8b9d0d3e0fa43b587891139044e5f28103204e18a40ae8025009e20ec1aa8699075616a423785a71d522f8c55c892d0b1635445458ae30c8e01f480a8ac30fda3f140898e7d0d822fa40d781bd08de19341b0823703e225a415e823a82273e1c5f482491b1e36945f18be5113e046c21c88ff1c5e0f7c18a86db1e963cdc5e48ab3043a29844e683f71f3608cc11787a918fa28d40de862919762e7c40385951f46288c3fe8397207640dc81c85fb0bf20cec0c589350ebd01f656a8a0f01d5013e1aa8699075611bc0128be702ba18a45f481bd00fa2afc5538ab914be0f1c0b68ac305060a0435c87f9006e0d0c17e860903de013c572407d97c62f9444f8da51b1e10e408d88ff1c3604ec1198ea90db608bc5f38be9049238bc4f386d30d3216a41fb8f9b004a169c0898cf1020e39f47e28307066e0c6c0978ea9004a2f945f38103204e2fa4717811317c6227c6d28d8f0872046c47f8e1b02761b6c12489e70d3233c473e8307066e2b6c35886b90d923e6c2d48233045e1b4c1fb831b020e3f140de815d093601f47a585d1083a087453082850e1e089c0f5820f06ce33dc5118fa319da0bea097d015146a097420e821d14c2085c5118fa30b2a0bec7c38ced17c62f943d889cb152a03ea03ecbe717c62f943d88b59026a021403e8981069e14cc29e850f15ca16e4281411397ce2fa412481bd1c5e2f94081902702ba386c34c8be30f620094754892d022619ac36086b90d621fec73e888b060e0584053812e82c33e1c2d48be317ca227c6d28d8f0872046c47f8e1b02761b6c5f3824913ce0cdc559821d046608bc36983f71f3631f47a585d10b2a3e8c0cb828502c23f145118cf719da0dda089cbe317ca227c6d28d8f0872046c47f8e1b027608cc75486db045e2f9c5f482491c5e279c36983f71f3600944968f8718fa040c81385a90f62079c0898fc502fa2f9c5f481131f8a2f8c5f2889f1b4a363c21c811b11fe386c09d82331d521b6c11782491c5e279c36983f71f3600944968f8718fa040c81385a9014e3d2c34b821d032a2f9c5f481bd0c5209e40c0819f0b4a1c820cfcbe9037a0eac237827906c21cbc0b381810e960c0c2c98c6b197d065673e83070ba216547d18197050a288c67b8ced06ed05f680a8a35025e3d2c0be8be717d20cec326417d9cfa0c1c2e885951f4633b41da416187ba152c1cc835c825f2f9c0de862902ba0eac23787b902de292c0c3874709d213942e083390bde2fda089c3dd00ce039e0d281f2814f00945d7892d17d206f42378be317ca1ec45ac8a950f72039c03e80a702dd041e1ee808b01e203cc0d28c04820709ac083410196922f8c4b38be50f6200945ac8a95018616244c088ab114a183c0a5850f1ab903ae553883b04a102b63af85c909c102165f18be50f622a540618b59154e26bc042807c81532b6c06286bd135d01f65f18be50f622a540618b5908de2a9c4c087d1026a26bc28781bf0f2607fc27688d90eaa194c525406f85da08ea034c319037d018637a84190205017611584b080672a445f2402997d60a240ca8113059500960308069004a1bd47e285a917d609e479b8be906c239fc7548d8f08722f8c5f28da5113e09c408d896f0db601740148e19039628fc1b8806f202a38bc0508f4b006601f2050cbe31a9a242c2308d4a80fb363c21c811b12de1b6c4a78925119e3e1c1d58e7f17d6201c2ca81b300c604740ab8a3501ba29842a683d31ada265c0ac40639f0e1a645f5811d08ae02a423786c100c501be5f58be906c201a413c80250dea01845f2805d154e352c0198be31e6e16a403480250dea2f947548d8f0872369444f811b12de1b6c73f80291c32072c0308beb147e0dc41388f87154e352c7a588070b2a055c49288cf03663f1453082851c5e2fa41b0827900ba092c64786c117ea11a42c98d6d09c23202019d0270c861afc0d080a10ada333441e847d051600cc0be806e80532fac5f4836100d209e401286f500c22f9402e8ea91b1e10e46d28be3113e046c4928f3712de1b6c46782711f0e1ec44b383ab1f8a16a473f81bd0c52067c81380ad202a03ac717845d00fa00a44a78d4b1e96201c08e90372072153458e8b1b0e8620cc1e582b70a7a027416d40eb8c522f8c3d88a9107562afc55e836504ea07f430a83f2815b2fac03480250dea2f945f4836104f2018402e8629037a) (ReplayFast.packedGroup 6 0x16540ab8a61050a092c67683071cfa11fc360804e805f1bd4083402d954e2f940158a91004a2edc1c98be30f622d644e5877d01861e8c1a989af168e01a2015cbe317ca227c6d280250b4e3aa46c7846f005e1bd41d58699008e00ac0168031173e2fa471783df018211fc73e86c100ae279c0278e1880af2f8c4b387b11ada33f4073404f97d20d841d58629037a11740c5833b051224d445a81c70122293a018cbe9004a2f9401786f5008e00b47c3802b0b5218648138fc50dba1ba423783f71f36363c21c8da517c6227c08d88ff04661ec42d38ea91e6e0dd471783df00621b6c467837118fa087453082850432288c7d18595100e158c7a58bf11396354c6a580d70f722afc73e8a4b059209040b18e19192d00b641d8be30f6229fc14786f8805700940238699075600bc2378be317ca3aa4496858b00fa38bc02780f3004a2f94237802f0dea0eac34c804717c6162c03e8ab910762a2c571804f1c323f144968f870b523cdc6a88f4b1d52363c6d2889f17d238bc1ef80310db62f24559821d14c240541fb8f9b0872046c47f823306ea1bf463e8a350c8e19943388baf11ba1b7437488070b2a3e8c5118299058a015c813837d0782044457e8367066607ac19a903b067e0784676807707822fa4088816706c2068436285c709aa0a24016802b0bc617945fb805500e901de73e887f060e1f3c6b680050ebd015e01786f51f8a00944968f870b522f8c5f287b1008e3cdc6a88f4b1d52363c6d2889f07562fa471783df00621b6c5e48ab3043a29842c5807d202a0fdc7cd88070b2a3e8c511829908de1a6455c883b15162b8c0278e190872046c47f823306ea1bf463e8a350c8e19c44b383a90ffa33b41cb903b206e40e458d85fb0bf217141838e7d08fe1d7c6a384570a461e9454e8320809f19c43ea404797c62f9444f8da5004a169c7548d8f17ce386c3148bd117d2011c5cf80c11cfa17f436082f70702013a023cbe717d209242d480470c32409c5f18be5113e36946c78439023623fc70d813b04663aa436d822f005e1bd47e283f71f36009436980771f0e31f402b83371566087453082850432288c7d185951e6e158a03bcbe317ca227c6d28d8f0872046c47f8e1b027608cc75486db045e1b4c5f38be9049216a40238619204e00bc37a8fc507ee3e6c01287b114fe30bc7a58b630636015c2e8841d043a2984142821914463e8c67682fa80af38bc70d80570e9e0c1a023ce1b17ce2f8c5f2889f1b4a3aa46c78be91c5e09244f3802f17ce19c41d587d5005e1bd47548025125a19945f3867100ae316c36e86e9008e00944968ab90c521a641d5846f17ca029c5bb891902dd011e7e28be517c6227c6d28d8f0872046c47f8e1b02761b6c7c38697043a29847cd8233045e1b4c11c828507ee16a47a585d10b2a3e8c5118be717d20d543148699075611bc3d88ced03c2098c1bb902702ee24640238cd680af2f9c5f48249037a38bc3148e1b060e39f42fe83610e5e0a54027c9050c4602bc49d40318872046c47f831510f604ea017c46f005e00c455f87ac806302ec3648be317ca227c6d28d8f0872046c47f80571c3204ec1198ea90db608bc01285a70d3200bc6788e7d03962e7c36981071f8a013c41d85a907ee3e6c09a8f8718fa037c5f18be5113e36946c78439023623fc02b8e19027608cc75486db045e00942d38699005e33c473e81cb173e1b4c1fb8f9b1f0e31f405d86b10d721b240838fc50c32409c0278967075616a4237808517d238bc7a581d1006211fc03b830681bf405451a80df1f8a2f8c5f2889f1b4a363c21c811b11fe04ec11986db045e1a646788e7d03962e7c36983f71f363e1c63e9015146a1ac435c83ab08de2fa47178101060e00c423f807682032f8c5f2890b0201037e7a58697043a298410b8161144502ee56d802f97c62f9444f8da51b1e10e408d88ff00ae386409d82331d521b6c1178025009e20ec4b38699075616a423783f71f361ec455c892d0b1635447c38a8b00fa3d2c3d48be91c5e31f457190150c8e03cc01786970cd21b0435e821d1cfa409c11481031f8a037c79b831f100e18ac2ca8b2b1f460ed467683071c8635b445880e2805f2ae4027802510762f8c5f2858b15162b8c3238be906aa02ec0899027005e0f040a683e100b61b7c1a289a682272f945f1804f01763544012892d1f8a162c03e90151f0e16a4754889f1b4a363c21c811b11fe015c70c813b0db63d2c79b8bc9156608745308233045e1ea41fb8f9b18fa28d423783ab0d3238bc07988070b2a3e8c511828d03c233b414c8be912ce0d543d880df0ffa231c1cb903b206e40e458d85f90b8a0c1c73e81670122115c2c087a482070d5434c83dd0fda0d7429181a881e738645f1896717ca1ec444f8da51b1e279c6b68cfd08fe039e4c387a501ed037e012804f17c62f942c5807d202a3f144968f870b523aa444f8da51b1e10e408d88ff00ae386409d86db1aa23d2c55c8f3717922acc10e8a61139a08cc11787a907ee3e6c63e8a3517d220ec5458ae30c8e06bc71788070b2a3e8c51183b50ffa33b41cb903b206e40e458d85fb0bf217141838e7d04f20d840188331049a069a05dc3dd011603cc073405797c6013c4b383550d320eac2378be50f6200940ae862917d206f40898cf100ae2b0c06f8abf14be)))) (q (q (q (ReplayFast.packedGroup 6 0x46012801100da002c0188be70c520eac34c8ac3006e226444d8be513462f8c5f488d70f7a00cc160806900ce0f740d2802d03e500de5f180250016255c6688be480632f8c4de89d102be2f92005cbeb006e2f8c012801100622f9c02388e311be23845f287bd04f22a4423789bf17d23334005865e808f2f940128be300221ef401b803117ce22544ab8c3b17d2136432f82c10e1a2a4402b806d17d600445f1802512ae1ef40188be7112a09e403782ff204e30ec0d5813d17d2136432f8461006e0b0444781710d3201441d5847300ca281c0508f4b1e6e363c70c81df179236942d484390ac225bc02386f70dfa38bc44f8fc51cfe405407b806303ca201a037c46f17c6004409e803117ce009444a895718761ef45f484d90cbe11844b9807b006e130c2d882e9150602cc1a380a11e963cdc6c78e1903be2f246d282c1111e05c45f585a9087215844b780470dee1bf47178a91113e01447c3806d0d320eac0d58fc504f239fc80a8ccd00ca409c08e880703ca032408f405781ba3582028c01117c600dc1388be4806f009402286f5011500ce09e8acc806300440128be30f7a00c444c889b00662fac5f483dd0a4e0eac60583610e5e0142019c03311c226fc5488be48067226444d8be30f7a0b045f2403180da18a45f58011004a2f8c3de827900ee00c447188df11c22a2c169853d07561a645618be900ae00dc1458ccd0016070401989be80af0eac314806e80630044036802517d601dc5f18957187606ac22e80950d320eac7c387bd1e6e10e40238e2f043625bc37b8be909b206f42fe82490b523f1413c8629202a2f941ef807b152204f44b98031071a02144678abd053e07647a58bc90136275419089ff1672184c169805714f6409c1a3811d100e39fc5f482491b1e38bc5f18be5113e36941d5862917d6079470d88b9111e25840b8818b0162022204dcd8f08722fac03b8e2f043625bc5f4824907be0e345f180250f7a004479b806d12ae011461d81ab08ba02542fe8be500622a4426c813d010a2af414f8f4b179206f40ec80470dee233c73f889f1b4a1a641d585a91f8a09e43149015013615b42bd90270ff201f429e807f0f4a018c40381e51c36223c0b8818b01120244479407d875601f4608409b957a057434c83ab17d218a45f183651a660634299853d0c0201fc0b886830d0e0cac11d409597c609c45f2407797d6033c5f440518c522f8c4ab80510216103a036c025002201b403b407d85920a22037cc1f0e4d01b65f58be3004a255c553801103221ef45f28a9117d201b40088be515222fac0128be30f7a01f4037889911360b3c160406f804a2f8c5f28be900222fac2fe819100fa00c41d5862915221ef413c8ccd001601bc46f88e1137e09d40e08c2080df0094553806f13aa30c404a406f802200940c88beb17c62f945f487bd06c209e422e807d04e2057454885fd00623334005813d010a21ac0b881bd0476090c0378beb05121acc61c406f8c5226340fa809480db2f9c13d889518622d2443883e511ca01141b0890f13aa274408686631782296c09e8c3b151613640a8870d10d60a5c3ca8171000a03a403783ab0d3201940368beb17d20d84229814919ce08ec1828325057e117c048812480db26342cd8bf480cb019403682cc812b00940088beb17c62f945f48aa700fa09c43de836112ae11740de81d90bfa00c434c83ab0c52062c102866301c502161d58be3137e09d40e082c90512278a03ecbe9019d014623b805080ef2f8c4de813715162f942ef81b702be143c50286ee80eb114c01f87e680df2f9c5f1878b154e2e741f2810f02560f52023ce7f17d6116411a4011804a00445f4402d97ca12f45488a25149500ae51b832105162942012c025005601d430c8e2f204e2f8c5f2889f1b4a363c21c811b11fe011c70c813b04663aa436d822f08de01bc80a8699005a20ec54889bd0f622b3413a8f870f22292c16484bd09da095c32881bf13ce2afc22b86d31a9616a40178f371e963f141dc407597c6009401589bd005a20ec5458be515221ec455c892d140e35445528ae3147a2fa43238102808f00ac237806f0d322f8c01289bd005a20ec5458be50f3a2a445db87b1008e2b3413a879114960b2425e802f17d219444df81bd0e522afc29a8ae300be191c04a406f804a2f94016812f154e2f8c01589bd10762a2c54887b101d609d42378a05136e24a43fa83ad09da1292034ca9117c61ec423e847305160c84512873680af1a642b68b7b0b9a18f2018ca9117c61ec423e84730c060a2a016c02b08de00b480a8be317ca227c6d28d8f0872046c47f8e1b027608cc75486db045e2f9c012879d15221ec40188f4b0f5216a40238619005e409c7e282711e6e3e1c5e48be91c5e06f412489e7100e047481b9039163617ec58e816f0a1e14f42eb81dc808f11bc31483ab02ba2f945488be30f6224b4503898b149605bc27484e51952061c2e08be90bde026c0de806e806311bc5f28a9117c626f45db87b116b2272c4dc87b90d262fa452581bd097a13b43fa8a07140a18643288841157e0be438c81cc805b00ac01281ad0d320eac5f18be5113e36946c78439023623fc70d813b04663aa436d822f17ce0fdc237861917d238bc813802d04923d2c3d489e70b5200bc7e282711e6e3e1c06388070232) (ReplayFast.packedGroup 6 0x33dc6768376802f2f9c02d8be300162f9419d826b0f621a7400b8be314fe2f9c0ae800b04d61ec434e8003000e27ec5c58859153e29dc4c880ab0dea2fa414989e506d20b9c40a805c802f00bc1d5817510c600e40c58629120a24ec5fa8017039200dc0a88121091e0a2463c851a80bb1fb4662817f006e1ca202dc46f00161a745f28007154e2f8c5ac89cb00ba03344ec860700b501765f2846f0d3a015c02dcbe30f62002c0038aa70f721df43158a6717fe1d7a02bc00b17c6000c5f287b1152a030c4e58b59000e2a9c3c182d515b61b240548be8808f09ac24086f50d220d5468380cb0d7215f42c9859b0f9604cc1058525014a294c31a860b1326087c10a832c806f09ac59340338016001c5a48aa70ef900b60de802c8063299c3af402d818a01744d7402b90d2068a007cf9b07ee16a418d400397d22fac132803106c2000c813883d199a15c414b400397d62fa41b08be5000600b40058e691b1e39fc6d28be3113e00940078459087205ec2ff811b0f820ac4210822f000e2a9c79b88cf0cee253c018802b0ea23d2c4038033006e38642d4841d169222546b58d8313aa38bc13282770cf639047218d6d04b2094c360846f07e20ca405c866f09960b642c982a8806f2f8c0058007154e2d2444a8d6b1b0627543a88a910d3a2fac13287b117d2116401b8bf102a60d840ae81bd067613cc37482e7024e34841d28c110a66262c239862905ae218c63988b518e20ad4527403780161a745f58265055616a420e8be3000e09dc15d9026806700c434e8477006500ae5f3800b0d3a2fa45f585fd031618a44318117120a0ebc015403197ca000c016807b00162f8c3d88007154e0bac50380311692360c44a88cb13a216c41b9844312e6154c26186f507b100c65f1800b17ca000c5f587b11522281c4c58be7006e2fac5f38be917c62f9401680030f622a440188a0713160f7439b80d90bfa24ea01bc9a713aa1a7431484228063281c005800717c62a6c53f88f507c500b60058beb08b2363c21c8e6902f617fc73f8da517c62f9444f811b0f820ac4210822f1d522e7c3698be906c2000c2d48007154e00940078bf1066e00b47e282711f0e3cdc559837f02ae06cc53082850062352c676803700162f8c5f28003005a09c43d88007154e00c46a58be9154a01fc4ea853d0d3a11bc07a84a30512292c25984b9088d00de12590270d7e15b42b8836a8063002c5f584591b1e10e4734817b0bfe39fc6d28be317ca227c08d87c105623aa45cf8025001e2fc419b85a9000600b41388f8715663cdc1bf8157084208bc36981b31f8a29841428be906c22f9c1c089e500623f1402382b300a100c65f182710f622a9403f867513aa14f403e402d80162fac5f4836104ca001c55386550dea2f9c5a48d4b005a00c2001c00b17d6000c5f482650d82007c2378007154e011407a816b051200dc02b8b491b060d8c4ea8d9700b6293a02bcbeb0016099401b86c102ea0fc201bcbe500060114055804700162fa45f582650d82007c07a828906c211bc34e8be30f62001c553801117ce2d246c18895045a12244ea89d313a2365c291866f06e6017c05c86230ab2001405a85490baa261c2878a7104b635ea008c16b017e19c406a82610ff1000e1fb8f9b0b52002c5f58d8f087239a40bd85ff0842116473f8da517c62f9444f811b0f820ac41178ea9173e0094369800f17e20cdc18d80371f8a011c7a585d1083a0874530828500ae002c003801116922fac22c8d8f087239a40bd85ff1cfe36945f18be5113e046c3e082b11d522e7c012800f17e20cdc2d48037008e3d2c2e8841d043a108411786d307ee3e6c18d8fc514c20a145f482650d82007c07a828906c21ec45538ced05f63e8c5118073204e33dc1bb89fb14fe137c42182ad0ed635243a2866f0786000c323875d1afe2c241db878116d614ac2ee405780a2288c7d18ced05f50146077821880531a741d5862910c622d449d401180162fac360826500a20fdc01b8fc51f363aa40058beb08b239a46c78e7f1b4a2f8c5f2889f004a003c5f8811b0f822e7c0238f4b0ba216a45f48be706c233b417d8fa31446279421c817b0bfe0ac419b841d043a108411786d30636298414282650d82007c3d880111f0e27ec42182ad00520de4813401187ee00dc7e28f9b1d52002c5f584591cd2363c73f8da517c62f9444f8025001e2fc40238f4b17d233b479b82650d82007c717801080a305d41f8403780162fa407a8beb0d8209940038aa705220f7401b86550dea148c5f38b490059011e54a89cb00161a745f5826517c61ec45f48007154e01444e58b5917d2002c0038aa717c61e0c6a8835b166a011c5ba405187de0b546a582df0efa30bc023cbe71816076a01bc65517f635445f3403397d61bd41c44011801639a473f8e1b0ac21f045f58459041219dc21c817b0bfe0ac40638bf106fe055c210822f119e06cc530828502b22f9c35a801080630f745f58265064d00b6323863f15c60fb40b4402997d62fa41b086e90dba002c13286c1003e00a40de833b17c608642a4865d055a352432c862903160ecc49a84c0804b38bc1ef40118016001c24d827f17d209245f18be5113e36945f584591cfe39a46c786cb04c60d9c19981eb066a40ec1ac8193204e06e4231400b804a002c0088c9b17c9)) (q (ReplayFast.packedGroup 6 0xb45f28be317ce0044813800b0006001c553827101ca0bd401380fd17d1009e5c5837a801b0e6c5f44005805a0044813800d17c6000c5f48be51532002c00382250f3a120407e89770f5e362409c80270eb210cc56989d71072001430e8075155100b6008802d04d611bc40c9026805b2fa400890270c8600b435e803f0a462f8c5f287b10782002c0038b4900062a9c02c8d7b008e002c003802d16922a9c00180591af6004481386bd007e0f045f48be517c600e4421848109ae0e6a023c69d08de0c0c02e898710ae29c201fc00b000e2a9c6a5402d8022409c0058be917ce09ac19d81bd010100a607c83d6802300b45f2800300162f8c0038aa7057200b40088d8f0872002c734817b1b4a2f8c5f2889f0236348c00384211d521b6c0d880471f8a09c47c38be91c5e0a84369804d00c21b7437480a11e6e3d2c4a78807018e16a42ca82f302ae2984142824b191e0eac005869d17ca2a445f187b104d6227c6d280071b1e11fc03183ab0d3a11fc144846f02de00fc01440639c32023c3da8bf51ada058c12b8593076632fa030c011005a011c0268be317ca09c45f4804f15b612f426884cd0b5e0b84223404f8016001c5538d4a809b002c5f18be5000e09c454887b100061e7402c8a070f0e2a9413a89bf153e08341d588fa808f09ac016801117ca00dc023869d0d16149c005869d000e2fa45538d4309a213346a58286808f002c0038be9000600ac112804680572f945f187b114fe1dac00180e50016001c5f48a910dea09ac0a582e50f860bbc3cc81ff03560d3c08489e5065e0cc41f681d710ca00ac171403797c6002c003800300b20f9c02e402d8022363c5f18be5113e36940058e691c3605945f3843902f6046c6918003000e108434e802d04e21ec454880371422177c0cc8f371072017c37b804d00c23d2c2d486fd17d238bc0968ce9049201d440381f70d5a0dc413b867b075611bc3af86a11cfa11fc266804e806f00445f18be515221ec4005869d17ce09ac0ae80370dd20b9c1d58029007e3042030c00b000e2f8c5ac839c809b2f944bb8a910f3a27fc03f89d106de0e441a487ea807f054413a403780162f8c5f2801117ce05741358a910f621a740018007154e00dc008802d17c62f94138807f0a7a2f9c237816e806f00dc0058be7067609ac34e878f156211f40e48080806f2fa44f283690bb206ac173805f1b2e29a2016c6f5005a11dc29387da805b00dc016801100162f9c1a6869d04d61bd43458be913ca0da4173854b09a2111a01bc01100161a7423b826b17ce00dc69282890a4e0abc055803f01e210541cf804d17d100de0058be50006001c5f18b8b070900b6008847700161a745f18be517ce000c3ce8bb7000e2a9c5ac8a9917d200dc006802d0f5e36243ac805f1072149c03a82ae805b2fa403086f5040d0036293803717c6000c5f4847700161a745f28007005a25dc3d78d89027e06f402f804504de00344e581471ab500b65f1800317d22d645db800b000e2a9c37a8207005900de5f1800317d226e45ac800b000e2a9c37a8063111200da031c71b17d208c416e4037818a03f4103850a8023363c21c800b1cd205ec6d28be317ca227c08d8d23000e2a9c001801105723aa436d82a1084206c436983f70b523e6c6a58f4b16c60c6c01b8069006e363c21c800b1cd205ec6d28be317ca227c08d8d23000e2a9c001801105723aa436d82a1084206c436983f71f3616a46a58f4b16c60c6c71787b114fe1dac03180110016001c5538d4b17d211bc29380ab05260fb457186470a460c0c0a4809714ad018e7e2803900c6107410e8a61050a01445118fa305f6019467640699f0e1a5c10e805d1f8a2984142806700a2288c7d185951e6e201a033cbe50016001c5538d4b1e96363c21c8e6902f636945f1889f0236348c00182b91d521b6c1508f870d2e087421081b10da60fdc7cd85a916c60c6c7e28a61050a38647178b4908de1a7402c8d7b1e6e201c2ca8fa3144633dc1bb83ab19da11fc04787b500ca1b046b68257085214a45338a8b10450176237869d0a4e0abc229805c80cb3864237808f0f6a1b040b380f680c73cdc40340379b1e10e40058e6902f636945f18be5113e046c6918007154e000c00882b91d521b6c150842103621b4c1fb8f9b0b52352c7a58b63063609ac3d8846f0d3a018c005833b04d61a741d5818b0c52346401b84990512105a031cf871a4a1a5c144821d00ba3f14530828500ca002c34e800304d611bc6928289000e2a9c6a58be9169201646bd83ab0c5201f4657898b00c61d7a032c05114463e8c2ca8f37100d018e1d98d4880bb002c0038be908de1a74553852701560abc1f68055061d00e6001800b000e2f8c02c8386802f33dc6768376802300e400b8be717ca002c237869d02ba2fa40de805d17ce06f4022800b067609ac001897717c61ec4237869d175e23bc008818b0c5219640b78d1904fa14f4068405d90c6062c314890504be293c60c877b0a662a3a01ccbe700161a74135833b17d2062c31482f71a3200dc24c8cdb0291005e6c78439001639a40bd8da517c62f9444f811b1a463aa436d8be700b63d2c70d812d002e3e1c34b821d084206c43d483f71f3616a45b1831b00722f9c00b869d08de149c07682ae80733f145308285038a17442ca8fa31446) (ReplayFast.packedGroup 6 0x53c4fb809d06aa005a000c02d0056000c19e8be9006a00145f5869b0002053c4fb809d06aa005a000c02d000600ac19e8be9116600d434d81e90002003406d8099002d003601689fb0012009c001802b067a2fa413588b3000a2fac44881e9000214bc01a869b004a1a6c01683871662000c0468915001a34c40a440258132005a002cbe9005a00140014009805e2ae4016800317d222cc44a80250f8e28044778baf13f629545c08008805f2fac016800317d200161aa8035000a27d44638a3703360382004c951112a1f1c00485b11852159a016cbe90de615cc3e4400581b60012015c007001500a604c853b17ad009664a8024804f009443e8be8804b2fa400181d50dea063a007c00f031216fa00bc269125e0512009c267169d004634d88b6801f020c24a400d80920e1c5f2400b800610ac5f4400780262fa2002c4870959000e00283dd001e2f940018a9100162f8c3d889d5000e2a9c4d38a09140a1bb41ee89d505a614f434e83e117ca11bc5f3800d17d205745f381bd07020f744ea8026801f2f940018a9117c61ec400289d50d25000e7cd83f71b1e2f8c5f2889f1b4a046c21c800b1cd205ec00289d5000e000c5f38b491b063aa43718be91c322f440258d230db61b4c0078f8718fa0044553877d1e9616a41ee86971f8a0874530828500a2288c7d185951e6e201a007c00b17c62f9400289d5000e000c5f38aa707ba29fc3b4864113f21bb2001cbe517d2003c00b8be30006002c0038aa7057211bc00283e107b619cc34e8d2507ba1ec44ea815d005206f401340179f360fdc0078f87002e16a47a58d8f17c62f9444f8da5023610e40058e6902f63aa437186fd18fa348c36d8be9000a0f747e28011004a012c34b821d14c20a140288a231f46165479b8806804f00b4017400f801600141f083db0ce60f745f18be50f62000c1c989d5000e2a9c53f800f189203ec3b489f91436285450e8a8902f21ce419d8b3711762e9c587815b12622f52007c01717d200442d48f4b1b1e2f8c5f2889f1b4a046c21c800b1cd205ec75486e30dfa348c36d8a7f000a0f747e283f71f3627540038aa7004a1da4320804b049e27e45b1841d0dda003c10e8e1b14c20714142805114463e8c67682fa802f2fa4237800b0d3a2f940038aa7004e005c014829f181600aa00bc02717ca2fa4237869d002e06f4015cbe30f62002c0038aa70efa1ee418e8030804f2f9400289d50016001c5538be314fe015c08280cd086d00465f18be50f6200144ea80030016001c553846f00220f7463783c90d3a00cc005800517c62f943d883c90d3a0f841ed867307ba27542378003000e2a9c19d8d25006e0ae45f481bd004e00ac190817f13821ca4016853914cd00de005800517c62f943d883c90d3a275423783e107b619cc69283dd0006001c553815d17d2005c0de802d005e2d2402c8d7b0a1205ba019cbe7169201646bd8ae31a9e2fa428986410c8e005c4c3806700aa2314813402f80562d34190402d8d3a091c12282430e52261c5338a6f0a662c9469b402b8d3a02440e3875b07f201e2008cbe30f6211bc0058007154e35443c1877d05be2f9c3158c0b17d20cec34e87b9063a13d4018400580220014014c00b17c6000c0038aa717ca0ae41c08be880232f94001800517d200ac00b879d15223e1c7548d8f0872002c734817b1b4a2f8c44f811b1a461b6c0038381054238bc00883370dc61b4c5538d4b1e963cdc67685a9149217441bf86c705e6055c1118285005a38640178f371e963aa45518cfd1cd2014401480a30e923f12017c00517d200ac00b800b0702013437a8007154e352c1ec8ae30c8e040a016c00b0702001c5f187b104d605540c281bd0676050c6a28255204e0274048809f005a092c7e283ab0536344200bcea9001636945f18be5113e0a8471780111d52363c21c800b1cd205ec08d8d230db60cdc1c08007154e352c7a58f871492087437186d3001e16a42e88595032e0a147cd8fa307ee005c32183c10d7a15b40884017a04e005c0058381000e2a9c6a586f507b22b8c3238102802f3f145118016805b002c0038b4917c61ec40018aa700b227dc6bd825115161bbc66c850f115222ac15b402b800a2fa41c08be502aa2f8c01585a91d52363c21c800b1cd205ec6d28be317ca227c08d8d230db60a847178011066e1b8c369800f00663d2c2e8841d043a16a40aa802d0c32409c0178ced05f500be1fb8f9b032e3e8c1428219005e0d42015c02b04e100b65f187b114fe1dac00580071692000c55389fb00b21fdc6bf82511516034c377871f19b2052c5778799114e1c72013cbe300061d941c0401197c62f9444f8da5154633f47348d8f17e21ed44e18130801b025c69288730ce50016002802d0022409c5f18be517d209ac013803704e2013c321869d08de00344c7403784d61bd43d540278016001c0028be9005a2f945488be300061ec41c9879d176e00448138aa700b200dc503878700fe130c4d3878f0c8626fc541893d029e0ef45bf88c707221f640d58975062607fc1e68b5300be0bc41808b0b0922014c5134005800a009c5f38be90022409c321869d00b611bc2fa800d8a4602b2002c005004e1a740168be517c60044813823d00fe2fa4321846f07610016013852717ce001434e8011204e152c6a1800c804f))) (q (q (ReplayFast.packedGroup 4 0x27546c1862b07561032007c005000e05241d380030d3600a2002c00f002e000c5f480350009005e5f48be5003e000c00c801d067a23b401789fd0036217404e80350d360d5400b401f9166000a00dc01b17ce00640a7801d969210145458d82803700ac001808d04e60d2c68c401997d2001c001801b003201545538289003a275461888b2803b2a9c6cb83630061006e5f5801b00460d8405c4019800e000c00e8148800f2f940198be7000600ac34d8007154e09ac00c833d057201ac02281228033007c5f4400797d2000c0108019006a001a019c003005609ac049836c80632fa44598002803f2fac13286c1003d001e19e8007000a05244958086805f228c0014013867a004a00ec53b01321a74011801c805b036c00a8530804f0cf40038d74802f001c00b4013800e004a012cac1000f001c005400f800e002a000c00119450036000863c801324540384001805a000c451800117c9001619e826b0d36003c6868914800300b40018099005a27ec004802706aa000c015833d04d61a6c48a82a70306134c006802b0d3609ac0168003067a0a9c0c68001000a2fac54f80ff005a000c015869b04d60cf41538183029e05045f4400d8a5e190453f8b31009234c40a44001800a2fac016800300560cf434d8be9116600d444880011516) (ReplayFast.packedGroup 2 0x4c002869b08f6010c00a80068013002c0158099002609ac002869b09a6036c2bd847b074614ec0218007864204544578008800b0cf40054003800a005c0038003005600441a5818b0d362fa402083a10c5202f4108803b02920e9c68a85bb016e22d2002c0030a762f9c0078003007a001c00282890ee2)) (q (ReplayFast.packedGroup 1 0x24450853b075600142cc866d00860c24181400588de00140058be90a760264009869b001a010c4fa8035097600b2002c02b001609ac1d5853b0132) (ReplayFast.packedGroup 0 0x50002000a002c00b013209ac012802717d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008800800100000004000000000000008002000a0a0000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008800800100000004000000000000008002000a0a0000820000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800800100000004000000000000008002000a0a0000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 77, 79, 85, 87, 101, 115, 174, 204, 219, 231, 235, 250] 0x40008800800100000004000000000000008002000a0a0000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
