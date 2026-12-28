import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea39462865)) (.fork (leaf 0x19224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22e44c889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239464869)) (.fork (leaf 0x1a228448889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xb1d5c2b6)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023846e8d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c244)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2744680d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1a233c668cb)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33837) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc9d8c240)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c43786d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x20238460881)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb9d6c236)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xd8daa248)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc5588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc32855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1322240c809)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc658523e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x16e2d4598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2644a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5d64234)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x1722d454839) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xd55a3246)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 10 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12223c46889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1d239c728e3)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43b859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c678af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5b036)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d88a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdc5b124a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12620c09803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc4581300)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1e22c457891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1181e9)) (.fork (leaf 0x13625c49883) (leaf 0x139842))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11a804)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123816)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1b235c6a8d3)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xcbd9031e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x87)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbcd722e2)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f43a83d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1d239434865)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12589a)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2444688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1ea3946a8c5)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc7d8830e)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde19c2782f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x1762d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb7d68236)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x124818)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1ee3cc738e3)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e43a839) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x140850))) (.fork (.fork (leaf 0xd219422825) (leaf 0x122814)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x73066)) (.fork (leaf 0x1722d452895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239452865)) (.fork (leaf 0x18624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622a453889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdd5b324a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21a432849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45a89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x101147) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc357f2fc)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822c457891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x340580a012223846010) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb2d5e2ba)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45b899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd259d338)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2444788b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de3ac678cb)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13a2544681d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcad8e240)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca12422843) (leaf 0x85)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbbd702de)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x102a03) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd219c32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd9dac248)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec35863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c53867)) (.fork (leaf 0x19626c45883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba354668c5)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb214424809) (leaf 0x19222424809)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422744d88d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc758723e)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16a2744a893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6d66234)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x1722d44c839) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xd5da4346)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43282d) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a473869)) (.fork (leaf 0x16224447889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc728e3)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43a869) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xced96242)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61dc39863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6b056)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d2394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1171a7) (leaf 0x143856))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdcdb224a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15623445883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822fc5d8af) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x18620c21803)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11f80e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1de1bc35867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c457831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822e45a839) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd45a1246)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee3cc6b8d3)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x121892)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc29833) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5702e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbdd742e6)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb024a)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744688b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de39c678c7)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x120810)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e470881)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8d6a236)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x133836))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd7da8248)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x1a224446889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb0d5a2b2)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021e434839) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e891) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722844c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11e80c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da394628a5)) (.fork (leaf 0x13224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45d89d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12681c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ca31452865)) (.fork (leaf 0x15226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea15429815) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc357f23c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622bc54831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0x1a22c448889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb255d2b8)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3985b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc54839) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1822844e821) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd1d9c336)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21b435865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac668cb)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac738af)) (.fork (leaf 0x17a2844e88d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xca58d240)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2744a815) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba56d236)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5589b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd95ab248)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15626c45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63cc5d8b3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d432855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15222414809)) (.fork (leaf 0x17e2e45b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc6d8623e)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2d459893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2644a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb6565234)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45a899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd5da4246)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da3ac728e3)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda19431845) (leaf 0xce595242)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc31833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6a054)) (.fork (leaf 0x1722d4598a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdc5b1360)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469893)) (.fork (leaf 0x1d61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc4d82302)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1be35c69897)) (.fork (leaf 0xde1ac3382f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc48831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1a626c49883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb4561234)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45a899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63d479873)) (.fork (leaf 0x15629c51883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x123896)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x121812)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5602c)) (.fork (leaf 0x1e62dc59893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021f43685d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdb5af24a)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2444688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be35c678c7)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102175) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc53897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2744d895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc8589310)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x1762d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb8569236)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x124898)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c69897)) (.fork (leaf 0xe21bc35867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c64869)) (.fork (leaf 0x16224446889) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1f63cc758e3)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a839) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422744c821) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea19422825) (leaf 0x122894)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc157b2f4)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3b472865)) (.fork (leaf 0x18628c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xdd5b3364)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62744d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc3d802fe)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c457831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1161e9)) (.fork (leaf 0x13625449883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb355f2bc)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4c839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd2d9e33a)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63ac6d8cb)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcb58f240)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbc5712e0)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021f43d875) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12581a)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce31c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1da394668c5)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ea1d432855) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x17a2844e89b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc758730c)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2d459833) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45a839) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd65a5348)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3646b8d3)) (.fork (leaf 0xda1942682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a224447889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac738e3)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43a859) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844e899) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcf597242)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x72064)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239462865)) (.fork (leaf 0x14624c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdcdb2362)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12222408809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11f88e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13a2644a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb5563234)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd4da2246)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c72869)) (.fork (leaf 0x11518f) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc6d8d3)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43b875) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcd593242)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5a034)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3a472865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc5583b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdbdb035e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b8c7)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe619431843) (leaf 0x120890)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x108a0f) (leaf 0x12c828))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c470881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643484))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb956b236)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xd85a9248)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21bc3582f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c4578a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a472869)) (.fork (leaf 0x16228448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb155b2b4)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x116a2b)) (.fork (leaf 0x1021e42c839) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822e45b899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd159b244)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63746d85b)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22844c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11e88c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da39452865)) (.fork (leaf 0x15224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xdedb624c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ba13ac27505150a3635a86ae85171d0c53b42898cb2173212eca2704b90a160ab8284850f3a1c1fb8e88850b108c1f7843b08c90a0e76584971d9909ee3e98af50fa109e676d81591db909b63bc881d0e621cba133c5eb1231098e570835284c3287412ec5eb0d49093e40c824e84b728f452b425981ee04f212bc66b0cd204e2129c3f7048909460e182188487226c121424f902e04e2125c7d90fb62a12122c3c315a60f12121c8a7115e29cc176834c826304c409e423d8f962c843e4423b8e7e27f448341fb83f629ca11bc77312f108d60ac84c0846715b453a423185460a7409b405b94ee0efc1e3805b07e604ea091c8550246216a111ca1f0d4908561118ac9043908264fb8a130411084653787d90fb61a0434489fb13ee2a14365820f8d920812105c7cd163a1f42104c9ef165e27aa102c7dd0fae04f2101c78d13421f220fcc86503f107fe17b82f9026d07ee094882f03f321a409e41f78bce17320fac4a709521aaa0f9c0df01c204ea0f8c7ff100604e2094ca73105604a441741ef83d607b617782eb026d07ae153818e80730bd41798136804f050403780730276009c01c80da83d33bf4786418b831635520f3c18b1aa507960c58d5083c7062c6a741dd83163532066c0cd18d507560668c6883a3033463341c9819a31920e3c0cd18c5057e0af8c5c838b057c62d41b382be31620d8c15f18ad06be0af8c5482d305a462041ad82d230fa0d5c169187906a60b48c3a834f05a461c41a5801630c20d1c18517c506860c28be0833f06145ef419d830a2f720cdc08f178105ee0bd8bb0833305ec5d7418183022e8a0c3c181174105b65c9818702da2e120cbc1871701065653c8a1b03271d5448c4191900229d20c7c35f06990636536863d15ea18ea02bc057026d062e6a480011a95060e35986b50d6e1ae409e87f70ff22a12011c0d10046035a0bbc07500dd05d6522897482df2ee45dd816b8ac629ba0b4cc35028630da0afcc5118a605762f68a6c829f31b4637814f14d5033662f815318c102466118c2115662ff2005c00b1822307a005c18b012206145f2817117ae060c5e3817b176e03340af816902d605bc0ae800b1e163c245a3400b80162d520aec15d16c505be0ba8b6c82d705bc5bd416982d62e2a0afc15f173503360bb8ba8812306140b8808f02f606045fc8bfb17ce2fa45f18bd317aa2f245e18bb1174603340b6816917062e145bf8b7301222dc2066cb93019a2e320c5c18502e2023c6068c0f17fa06245fa8be317aa2f045dc8aa1177506265fe8be715562fa20c3c18716de04fc5b8418782d22dca0c2cbd9028a2f6a0b8c08f03062f12047c185030e05c40b68169172a2e5c5c78b83170a2dfc5b9808f16e1061e0c08ba4830b05ec5d94183830606040bb8ba6830705ec5da4181973a000c5cf417b975605045d6417782be05c45cc415f82d6057c5c4416b82de05ac5bc416f82ea05bc5b5417582ea05dc7848f07168905de0058b5282eb05745b0417182be05b45c3415f82d6057c5bb416b82de05ac5b4416f82de05c47838f05168505c60058b5082df05745af416d82be05a45ba415f82d6057c5b3416b82d605b47828f03168105b60058b4e82d705745ae416982be2d940b4816b1e023bfc59e416b80162d2a0b4c15d16b1057e0af81691e063c0459f416980162d320afcb5b02bb299c5ab400b94c62d22004c00915e2002a0adc00915de002a0acc00915da002a0abc00915d6002a0aac00915c6002a003c009159e002a002c005152a001a0a9c0051526001a0a2c0051522001a001c005151e001a000c001151a000a0a1c0011516000a0a0c0011512000a09fc001150e000a09eca6914ca2a0209dca6714c629fa09cca6514d229f209bca6314ce29ea09aca2f001504ce4df800a82631dac003412f8ed2001a096c767000d04ae3b2800682531d8c00341278ec2001a092c75f000d048e3ae800682431d6c003411f8e52000a08dc725000504663048006822f181c00341158c0a001a089c603000d043e3008006820317fc00340ff8bfa001a07ec5fb000d03ee2fc800681f317dc00340f78b02001a07ac57b000d039e2bc800681cb15d400340e38ae6001a06ec56f000d033e2a480028187151c00140c18a86001a05fc541000d02f629f8006815314f400340a78a76001a04ec539000d026e29b8006813314d400340978a66001a04ac531000d024e28780028123142c001408f8a12000a046c0070a0e0012045c0070a0a0012044c0070a060012043c0070a020012042c00709fe0012041c00709fa001203ec00309f6000203cc00309f20002038c00309ea0002036c00309e60002035c00309e20002034c4eb0011019e25d800880cb0e1c004406385320012030c25b0001017e12b800080bb0944004405b8266001202cc1010001015e07f800080ab03f4000405381f20002028c0990009013e04a8004809b02440024047811e0012022c08b000901060448004807f01ac000403d80d2000201cc061000900de02f8004806b0174002402f80b60012013c0590009009602b800480470154002402180a6001200fc02700010076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x35c20e8c3db1afd07261eb8d8c836706cc0e483b91add07261ed8d7c83670f5c6c541b1836206cc1dc8d6c83670f6c6bd41b187ae36220c5c18b0362111469c41b187ba351a0d4c1e70352111469b41a987ba35120cec1e5033a111469a419d87ba350a0ccc1e303321114699419987ba35020cbc19703a2060462581b2832f053c63a4187830e07240d881a91891061e0a78c7282df06741db816f0332061c0cb83e089eb175c53744578ba6197c24d4419917a29d208fc11b023d0ff60a683e287eb0d8c22b43c793fe29dc5028a0108320f1a1c1c38310fa0d42081c143072a041c081430993fe0ff2183c0b5037e08fc26e816104490c1653b83f50609096e493892906120c1a025ca6d009626ac31940098012096a136c00104d9073e0e181ce83ef050c0fb4025806e009406d44f394de1a2457d868685370a6c06c4123824629d2122c24514ed13c63428a6e89df1a0c53744ed8d1229ba275c0070e4513a631c8a6c89cf18ec536431f863e29ca272c0010e5d055e0ab89c089bf246c53c44d1924629e2266c91d14f105660ac8a30899700143b644c7923229e2260c92114f1056e0ad84ec897f05142c144bd906229ca25dc85714e912e642f8a74896f20b4539425f8002097a25ac82f14e512ce0aa88c2877f0efc53b44b18286040a190c32114e50c9e1938a72895f050403744ad827e00a2254c3c714ed0ef61de8a7687870f0c53b43c1878229da1e2c3c514ed0fb61f68a7887d70fac53c43e987d229e2232c15708c905f60be8a6a82ff05fc535449b8286173212ac00704a912664868a76891b243c53b447f82b6294a23dc85b14e911e642a8a7488eb002452b44738d0229ba0d5c1410a99067e00484ee830306ac0cf8c2b012230b46088c15180206045f380b717d1067e608819e88db08fc112446b9c160b9c706417982f229aa158c2b1056e04da057c0b3015e04da1b6c36d11260d3a11dc23b14ed0e6e1cd813688d3002426884ee88cf268c231c97d164625d21f0c3e11721067e0cf8c1885070a0c768446185063b3a0b7c16f17790ede1db8bcc88bf193453642ab854e0aac4d5897488bb29cc39f88a91055116e537855f08a9116631a8a6c88ab29bc35b8684888311542208a8288af29cc1b6873f1065114e67986bb19e91146705886b1c19113632581bb027a112e002813a888b34bc1248d2c888734046798cf5159510fe6dc87df1b7510ae1a58aa906a910964d9844d14f11076139831e883707fc243441984e629ca1d4c205075204f220ac0b509b208921ffc9fb13ee2a121feca77140228145398273077d0fe61a88ad706950f9e4d5832f12e90f96433886315090f8e115821a834b08ac10d81a1839a072c09b419b94da17ac1804189866221ac53941858c32186c09c417187ce29e20b4c13f0a2d057e30a860f027103363b989890f71031e537868916021a12047c5e30d6a1aa2005c3e307ca03340af817b189e05a40d0819b0016023c0b88185186230cc0c480c717d2308c2c98bba818f2f045ea81a517ce30840638bc8834b2f8c5e88be117ee30246088c1a8337066c5f881a5012230120d0c1a5012206846048c1d001630ca1f2c14f18f10f8e63e8c8a835b053c63b417b835a0f8c0cf8c1d02f6068460543e3985e067c6088c18833f05ec6038c05031206060b68bec82f705b40cd8bf282db067c1f183e502f606041f0816c87cb05bc5df43e3876e2f3a1f0cb8d06562e3a1eecd3b000e34f21edcd75000a35da1ebcd830eee36121e8ce3f070639021e5cea3131a3a92141c2831d9a0cfc7654283850629da1ddceed02b63bba0d1cef500123bda0d0c19b17ee068c1db817117a5066e0d083bb02de066a1ddc3b717a10ee653a8d670eae35a21dbcbc904662f2a1dacc21184617042dd813c87671dfc44d851d0f610ebe4ff865513dd0ea639c87b8874f1adc35a820487171f841c543a592fa2c944bb439d8d0e29ba1c6ce8708023a221c5c7e702790e263b9898912f50e1e5378a010d050e1674383f91d1103e653780fd01f21a0a1b9ca6f018204f408081150d050dc6536863701f6030409e4365868a1b2c1254349905229ca1a3c67f14dd03ee536830101f618da1a2c6cf0da608121a1c977161225fa1a0ca1b13cd0cfe5078a6e867b02d41bf834e867702d426e834e866706fc0b084dd047e0862197c7850f1604e2195c52b14d90ca61e0832587e60fd409d432387620ebc09b431d884a10ac541431b8fea1fec09e4319905629ca18bc491072e121a098ca7510be04c442a43098b7a16fc5424307925a24a4493892b027a16dc2dc8a84860b042c12243018c6629b217aca7707ea042c1e242e98b861714542402b805629aa141cecb1d9a0a0c5018a7285cf21e4439813c85cb1b1454242e3926224dc54242df849e279a16ec85914e90b6e3bd87b085b3329c65e42d7906629ca16ac755136208f2169c85f15fa217208fca750e62047c09e856910a90b462018a82859b28cc12542c99d6e055c75c42c3958e086a160c23f01b504c60728130855b3a1c744893b127a04f2151c13d0e7220ca14ec39114ed0a6e55180d485330d3c56f834a852f37746f842959c960554726429393562602148ced7052109e613c8ee0852309e476f428f9252249c542428d942e284c542428b923e29e20e7c1cf051a)) (q (ReplayFast.packedGroup 6 0x37d453a8d0902a608ec31080fb0a2232ac195818b19821454668852519da110c14b8d15035207246ce8db11b8e376c6f68e030a6614d429b861d14ea3864706818903e60b040ef461d9c56078c72f8e6d0c3a1d542f087d30c520632173c5ef05ce11ec2b4412394da26ac53a8a1f13d6048c53746298c7e092a313cdff0c4b37846f446219942190c651461d94f239dc143853b1cfe3a3c2e3460d9aae09d46ac45f18be229d2305ce3306ea38d21f8cd570e82356207bc56908f603dc355412394ea287c500857d14e6048c20c858087df0fc41f746098972039423c460786c60dd4151423b99e61b4467a422f94ee26242ea823a845308bc1148a828b2329d405581c314de287c536857d1356048c20c858106a20dd42c8412394ea048c2b485ee8c0b17ac4d1819b01330264273440188022a0a301c6ab0bf71acc2fd4601845629aa2b6c6b50ad917fe24d81388bfb04e42e7849a8bf71ae454245f99c0638622fbcc45021a310a1b8c0870106026c1b8427f84fe097a2fac0ab06ce0d3415482a5034117ce53a8749097204b43e945f18bda07e423d4251847e09422f7c205027a1d243e945ed94ea2bf42b485928bbb0d8c1a645db8e761ed22ebc56b0d4917464d1819a8b9b39fc74745cb8eaa26843e945c9831204ea2e3c54107a209e428181ad052207521f7c3ef150516f616382cb0855073e0e1857d15fa073a2dcc74f0e6a13922dbc6b7027912fe35b84be8b6b0ad415781a08b670d4456c834c8b4f334467345a58b3a2c6c2d1c52713561f3a2cfc7b3162a1ed22cec52713561f32091c1230d6e1aaa066c205027a1cec0664591838629cc2c8857d054607e457d84bd0e7204f42cac6b70ad21aaa2c9ca7503f204f43a484b88b232bf44e381cf0545163e28f87b30ade02fc57b85b08b0715540d5458181560d8c1a8457f84322afc10f457d8bbe15ee35a86ac8af3046407f86ac8aef262439f855f8f6202a43dc42a394e607ec0fc855f0545048e09186ab0d6a04f22baca730e7e283418c443d887a10822b9c61707c629aa0e7c5df039d15c605a823f01a10cfe508833f14e515be05f80a90b59039e23980e7073911765398a0d08b915b62f186ac8a13124428444fd840a1b0427e456794da26c40cd45658a3a05a22b1c6110c1a04e20a4c149026d154e3e487cd02420dc22a8c395072604da2a7c613135625d224cc13d040a1d2c3e9448d94ee123424c873b0baa04f22a6c5d509dd152e39a84e48a9329cc2af84f101ee12d22a3c33f092227b22a2c92b125a04f22a1c38f074629dc4ff89e88a130cfc4f4439b87320e6a1d6c26b04bd0eae1d683ab026d125e2488486883b29cc19f89ff14ee29cc0f6835f08390cfe19f849714ed0dd61ba88a914e513fe15c82bb026d13f612586bd040913ee3a784e489f3379470044f79bca37ea226cdbf1ba911166ca8da887bb36546d743d787ba0f5a1f0ccf91a190f6e67c8d12835f06bc67143cb999a338a1ddcccd19d1069e0d38cbc814b029464c43b999023262118c0a5192507766408c92836306642228dc0833306641ed8daa833308c40cc81b103ba357a118c3b91b2d0666118819909fe3492118c23109fa343a118c1c709f633ea0e3c1af09f233920d7c1af09ee333a0d7c1a707c232fa0d3c177038e32a20bbc0a5035e32520a7c141002600e40bb40a5834e053c6414029801e003409f8049046200a2037c141014a01d40e0806e8593190c0da844c851318340a185e70ba60a220b6c16d0a11061e0b68c15030e0f2c61441a782da069c1dd8c1685070b2414145018a020a0a282c2c90a09150628085048a7f3a0c74a453d9d0a3a4a29dce831d2514e67308e728a6f398473845359c5e0792299ce091c3d14c67038e1e8a5f382470e452d9c0e3872295cddd1be514966da8dca8a3736dc6e545179b6e373228ac1d11b41062e68c818a8a27346c0c5451199e23412287ccef1a0914366788d068a17331466c400b801632d2284cc15034d05b6284816d17dd14265f58c0283473b940d141d59dc6068a0e2cee51dd106b67718ee882f705ec64e419782f6326a005c17b0016327a0c0c197190905ee28481ad03aa07140c0817b189914260cb8c888a0f065c64341a39dce068a13cced904f10a0e76482828a0b3b1c14144619d8a1182281cec308c10b2675082c88a033a7c16443b79d3a0eda1e8ce9b076d079e74c81e683cb38f40f241e39c76078a14ace39052a0f447224295852a3942222cda707b70ee46c941d19aca07420e4cd63039106ce6b081b287af35740d843b983ba0f5c1ed8d5b077235aa1edc3db1af10f5e1eb8d86831734ac0c541a99a5206a20cecd2703390f76691819883bb13fc0ee83dd1a42111469843dd87ba34fa27fcd0b09fb33dc27dcce109f3332c27bccbb07c332940e3cc91035f053c63f41a7984e061a0a7c3cb029e071c0d78c47184a069a0a7c14f18e10f2e60983bb97d62ffa0b7cb7f02dd07a65be816e834707a40d183bb1de5068e0d18efa83d307a41e583bb1de10f2e0d18ef885930b2475a83cb1d550b261648ebe876f0edc75983cb1d510ede1648ebc83cf079c75883cb1d4d079e1648eba83cb07941e88e4883cb0a5472a41e383c60f4472341e3852a394a0e8c1d103c60ee46b941e387b636020e8c3d71b1d07260e481d10772) (ReplayFast.packedGroup 6 0x64e4d081928dc7161c2aa86530dc51bce0a3814b026d0d1e58683468ddf33742298ce719f91bb605c84fe8ce719cc53946eb8f1e1392373c99713520f92335c56b0cd6088a372c811102a04e2371c8150ad606aa221cd030886337467346e184422a9c10c46df816212b21fdc3fb15050b767438e89071a0b4212cc5910d56096416e410d821a29aa36cc47f1cd915762ae813c897312e413d46d7846611e2266ca1f13e50a6e53c84d1160a1332021c04305351b5632e8a0113e51b4e500847281fb03f427446d18ea61392367c9b103291b363bc84e48d970924356417d943627ca01bc037005e05f2136c74504d904265378109020e11cc4ff8a7689eb29ac086817c808b035402280d0821b043427a8a768d1f10fc6e1443d86c60bc42d9412d8f72157c09644238e7e26243dc8577025b04b409e41bb884610f20dacca1194606d40dd813a82230444258460d83da177225fc4bf0279171e45188ad150915065398a010ce914d60cf869709c90b5e53982d7096d07a60f485c68a0307a428045158d1e14d20f3c1e903cd0a5634782948a0f183428343d787e20f5a0d9c3f1036507261f881c883030fc428a416f8c1a0602052c16f0c1a02920bdc60d02f5066630683f102de06620d7c60d02de06ba0e3c60d02de071a0d8c16f0c1a0fc40d88dd4846305bc3068230834f18340b781a682ef18340b7817680cf18340b780668a17002c285453983d21502141c1e9050514160f48504876f07a41db43d183d20f4229bce590a71133e72c853683c71a3c0f141e58d1e38c40f244ab9cb2397223fce591cbd09d62c2858902710936456847e833f1d0413a8a7282ff12ac2238381049a133c0cf4179823a12c201ac179006a05fa364ca7302721a9c399831882c305840b181368d8f1b54368813c8d8729bc32786b7018d1b063a882e68d7b12dc58a84b48d4f203440781388ce7225c33942a5854a0aa409b46678cce287c4f346a38ad20b722d1ca6d13560dc42d146a1943a17ac356454f948e153a0f5c4dd03d5087e11f80a1043d1a7645a888a8d1b09e428182910d191a6e3538b0d0d491a660c289748d2f1dbc3ba81388caf195c53746958ee625ea349c98912fd065e20c88b50531002e3068c8d032e002a306cc430c1a310c622810d14d5183653b84f5188907a6757865a82df05bc29081e887e30fc43068a728d1f38d44578e328d1b3bac0d1468b8142052c33f4689829a1a1e22484208d0b02ac2ee40dd94de1adc22a80dd0d551a0e50e89f28d031cc43a384e4824b049426045d18ba229b22ebca6d06d617ac2eb815e850314a4140467f809219e233eca4513e512e6096812109710a0612f8637050226ac3e44679805a12b233bca1f13d516b657b85ac8ceb29cc3a086738ac20c6216bcaf905ad153632c8af70a9919c653b8a6f010a02242ea848d02320e72336c7b70f7214844c6817880d329dc1e083bf00d20fba32dc9ab14d9153653786b50a99196653786b50baa0e72322c755124918f613586368c771ecc09387b08bfb1484256814b14d5176609c815f0bb217f231cc473021e13c231bc27d04bd18d6096812105b915ee01884ac80c7018c19b813a81f329bc07c857a815302fc05485a8824b049426344898912121a319c22b029a08722edc2050bb604f2318c205027a1cec3dc462f894e121a037c08100dd10be50c842e81cb11e42f984b901ca04f2302ce8f1d220a1c73a8e7a892b0aa41528580886739ec7454187886605b624a815a812337a46ff8e1480cf05b4048818680ab01541158a6a80ab02ac033821f047e01520cdcd991b590156055819b0b660d4402a841914ea287c07b80ab0c0a29b44d585730c1518163028a6c8c0f0fbc2544605935618062fb85ee81ef29d407b45f78fba16922deca6d0bc2130408b84e687d729e40b88ad507d5066e0cd80ab00ce180411f821e86eb39a473d419b86c629cc0cd8a0114dd066e2fb860700ce29b41bf89ab03350dae3028a6c858b06b40ea419b815629b42b9809914f20d9c1b18a73015629b42b98a6b06ea15dc53b834b0afe29b41b5835d0b7a0b14293830102ba08a41f4409994da066c2f580988c5b32843258ca28c0f29bc53686070afa287c53a46078c0e29d2315ccc919a118a653685df09ce0454357461d93aa25d22fbc5f706c629cc5008a6e8c1729b42ef86ad022a139a2fbca6d0bee1f742d28a748bef17dc537860714e917de5378a6d0afa287c53a45918d5603f4352442f934e0022173c73309c908a611c824707dd019e02a80ab0b660d8c5398a7500ce28045374123856a0abc09b4067943e27ac2da837f08550156055812306ce17d41a8834d05520a94537836714ea02ac50f89eb14020cfc4ff8a7314ee09cc1c0837905ce0c7c193842f086600f409b805300aa0f0403382291505048e09187dd14ea16945364581837e070409b4229845214ce11c821c85cf0c24500833f00a60c7c01e813684771f3458d87ce824729d40558e57197238846e88a6d191a26ac2c88ec102462b1c0df81c114de331c11d8a75143d08ee76a89eb14020cfc4ff89fb13ee29cc6f08a771cca16041b1860d08320d3400484ff1d2e29ac63e822b0bee347410e8181032e185c00f8c97001604dc658850b00be330c1938cd505ce331c5378eaf14da182c21f8d911b4a))) (q (q (ReplayFast.packedGroup 6 0x29d440085f70f4e19543fa87948acb1df430a856490cf147c04bc0970b5121663f48a7890a31c24096483f94f229d43aa8a6d107d1e9e45a87a68ce71cdc33947e58fca04f2299c2270a6520fe53c8a75144e14323ddc27905220b12281c5030521142620684090f76291c41f8aff0322214445385090cba29ba284ca7502fa29b453c84490ee60a4c2fb83bf14de14242b0887a90a30cfc4fe83be907f29bc41f86ff0cba291c37c8a6d0e2120fe3098a6c900b214442c41a790a220fc0d341e990ce07a2226c805089914ae402852a852f201414b40a5907e02920d7c83f10a206ba0e3c83f10a2071a118c83f046105de41f817680cf20fc03342d990a20b62285c8510a15002e428800b198a336a13cc86704f10a464338290910320146ec487f90a2330a43ec851198115d64028dda8527184c4c48a470ee60a4a279c8a70ae912b6102823a86cb031c2794127815207e409e81270979083e1b2820f049500ee01d84ac90f718e40fd4355869a2abc1aa487986fe02d41a5487594f21784496828a8b6f1ad42db4029806200a2439c10709611fa6513850c89e713c4279833f0fd121c60868472836329342c686f883332144402883f0332113437e81b08d1b219c282868c87b70f2c1ed819c90db27fc3af486b8efa0d0a37ec6fd1b49219e769877f1da920166e788671b9e29d44028dd090cf29cc1788dd090c30c94022837907020fba42fc15d0efe24541f5485d816e0dfc14c485b8c2e29b2428ccb70cae32e23c4c06d0a5221423c1c6d91cfd13ae3c1878902710f8638284ea82a3184c233414982a205221ebc3e107ad061e1168186877b09cc1de4859907e29ac0da80e9034d215e11f80b50afd215611f814d0456028426b822486a70d4c56d835090a704e437284e490a30cbc11d484f85f60d2a422c89b115e0d52415c82b107f2f9c05b8be8906712ac6d8483194e6229c2b08348905f1a5c13d46cd90221b32416c36301460d423bdc77b0f0204e2415cc1100cd20a64be8b2712f51b6e38486db0441209e30c849a85170a2c58f84c08acb14a42b2482594ee04ec138805a8acb162c2b24823833a33f4688447d890a11f410d480f901e279a410c5eb12491e4e22a8792902b041c1df404f863e013c19347bf94e6158440a411d823a040a0cec7bf03390f5e3df83d683531efc0d445138f7e144a0c5c7bf031506663df819883631efc0d8481f94ee12441c884a8903729e450e850c902b29cc5008318901f2c3c4f8448f9356057c4c0415b891e056a405c5e508ad1b2e500880113d518ae525881313cd110e680844308a618aa096c21d05861b2a07ac0f5104a208c09646c78d8e29ba3fdca75144e15ac3d546298c522bf430547f594ea1d2443282d28fdf36e43f78dba8fdb1e2429487c88fd304341df455d94e615740fd47138e1211ca03fc07f0e251f8e4c2899713011f8632f866102711f5e1b885a48bd317a424d47cd8caa1a0a3e3c76d081225f23e2c47f13cd1f0e19f849113dd1efe68f87091a3905ee0bd8c8d192d1ef62c485648f7729bc32e8a010ac2043437f84728bbb0bb42ee47af89ba02ac14c4425884a1124260455782a219fa0d5c55703551eb654286b9140e13c23d5ca7508f22ca425d47a9910a1ddc1a647a7883202d41a547a398fa0ee46568c8d03b91e86055822b05870b0c10e479f86fe048c14c479d943a19544ff867c8f2b116c3c9c63902791d5e50e86550ada16dc356453794da057c180447b85ae11ec20c82988a231d5c53a450d94f217ac4d184c6899f1d5453a447f903629d2110c21b155a08821f8c5110a1a33cc67a8ceb15963372073ca6f13fe039a0f2c1e507e106ce0f284ce833b06740d9417b82f632c21f8c47f0a6d0a5623f8e6e83a30a547088e28839307241f881d11b451e360e48d9e895707246ce4295852a12aa0f1ce2d03c51cb605c872c8eff29d4515476d936a29b2384c70914dd0eae00a83aa8ed701f429a45bd8b7a29e20e7c657039d15262a48a6e883b280420e463d855e0bac31e475b914e1d6a38fc8010e3d064e0c98a788cff027c33f46c18ede1b022a6c54d14dd0b9e3bd82e68beb2b242fa45b98ef616e22b9c6130ae50fee40b84fa829f00340a743859d0e3a241c283fa8d7b1af4539442f917610ba0c3c36f030d0ee628383b88ed3092411f869a8ecf1e443c7813881b3286c4f840d381b22ab40694765883222d405a83508ec702d42d94761940227b23afc65d13d11d7605684ae817702ec1a6475b8ac21cfc506883485a70b4c53a47599c56078a3a5c13902be1794328872687570eac31b4747849229b44d5815f0a52154a3a2c80114021d0e32a86768e831794393473d94ea200450f847a8e5f200438f472d817604da395c63b02791ca605580c48e4f174c24d47018ffe1d4c3804725934206521b9c37309d1181e53b815b0c0d1c8e3a6836b02791c860e1862e8e3f2804266c65509990e7e1cf83a1026d0d1e537834708e51c761bf83568e3702e42574719815a02c409b45158a2a133a0d3c1a719190cde19b8a7508a229ca389c0d71536036a385ce150e0712ac71382948cc719943318138866f382c19b8e0c81d3308c0748c20855b0a1c1568a788e031cdc27246fd9b722b746dd42038eaa080a37dc6ab16061aa219fc33f14dd160e329856b0b05) (ReplayFast.packedGroup 6 0x231e14f871c884729bc506875b0a9a21a421147d78fae29b2462c06703b9194e329874a918736c4460cdc710f922fe6fa84f6917b0bb445cc35f06a91f9617b82f90e5a1f92349c66b012512ce3b687730d250e2e1c584b2915b36443a344c794f2289c3aa84c6914b17ac73b42e78e9e0b9a1a2c3870d6e1ad41a2474787ba10fc2f842919d160a4231bc3cd06c916fe1bc83ee896716fc25940898112020c2ae41ab8b0a06aa164c2c91941085637982148aeb287c33e411599420454651451385ee18da13cc07100d61d1a131c89704c5072628981c88317062c0e44181831606020e2c279038906b613c81ac8a5715d4295487f8aea37ba43ec5751bd905ee0bd887e8353345c0d4485d995a21f2093c12714e51c1e05087068bb31f842ec45d18c3617422c9c59314e513ee3ff84fa90ab163442e4789838621523b5c06b0f110eae00883aa80f301e43b5453580f201f429a48858ca22212279c4f314e51b6e32b86da85170a2c53c47c7931a1f1a31ec3930c790b9e40682e68053052c01445d194da14a438885d0914724e412540e18fe61fc42fd404381c2010a383c22b0e0d227e17683630b65097e13b825e913b08ec2e5832b083203422f6c5ed1d0d104e388864f0df10da6511841284c70da413187368fd31fa453c48998bce065244acdf51bfd224e176818e882b070c11f841491230d8c0f685b290a329d442844578bce115a3eac7dd0a4e1f52447c85b111b057c10a856b0ed1221e26c81cb0b6a07fc215485194da29e42f5885083d314ec0f4488185b20eea438c29f06791eee11f81c30afd1d4e26c875283cf0f440f387ba8d5316dc35447538386215a286ca79144e1d4c28647a38f4621f2402cdc511011c1e379846c8913114c67e441194de04a4244863908210936519898b0e0e0932162c2790589118661180ef18410a4614181e704f211840e2829103451e3e3c8878f0e951c4e53b84a9156a0f020f9c10d0e2500a6058802881af08cc0f980d68a6f291c23d40938272024c29b47ad8f5a29ba3f7c12d0e1213c23f2c6f3043502460488702880b1014254479d852a39fa3afc107026d089611382248e271c241a346658b0e162c12d400597fa31f433282d9000a20122d5cdb91b761fbc3f2409d813a16aa347c68f11011c0605583e28d4f36b42f846a3948e1db43b986928d170ad4345469182be118a343cd1503511a0e655887c8cd326344be466597fa31f416c81a70c420ed2321c14702390b261648ca28be3370c44043a9914e0ea22f6c4071d11173616c8cd28b5f0b641e542c5858a168e0f384610521165e6e188811bd1164e4fe8642851b0a344f9455993fa27ca0cecd110339152616c8cd319cd07a62e681e8880f1014203813a875308141d445098a3e1eca22ec38914ed0d160fc85ef027a081458d87390995083e1a2820e87eb28043e640f586ce2624506845d07ea15643bd80f489bf291c50d86d4889b111422644bf812a04f224dca79144e29b4391850c88f728043af445b85321af2212ccf30d7633d202ec21900ba086a147ca790e9a0a3a209c71508e902f605e85a88823152409e440f82ba0652206c6690813179424d436589520f0c19f8870851f24ec26f428194ea21a435141ab8cca06aa128c0b504a1096e537874b14d900ee01d880114e900ee441803b14ee27f42d1803b14ee02d44418887050229b4207841304a229bc4fe840d081210443b68683143a1e742f58971147a28cc53a864504b60d94384870508fa1e2c147436594da17ac53a8645124e29bc2b0845b068e0d9421288f50d661a441f2847a884b29b42f58a270e0219142eb8544850329e45368a6f0ac2103c20980b5110600ec53b89fd0a9a1094443840d08221db428489f30d4e25c453a85930e12086c23e821d05021e9c124859706e212fa2c9c40f082202d42098883007629dc4fe850913e625c453686a714de15842a68425110e1db422d85930492086424285f08b4719dc53a459394ea164c20c8b1b032e1cdc2d181fa8b270dc42c94509943e29d204ec09d0b5d109620784131106221c4fe840d08121044343850906fe29b453c8683143a17ac5378a45084a15842f6834b11ea1c4c23e488793fa291c4f98a1f14e9220e32a8a6e8feb0de41ad834e8bdb1cdc14c87be86e329b41b8859c897f1fd42f681f9097d21464288a788f1722bc44b834c850322143d38883027e1e2c14081a0910b183c2f28726910707c40d5832f11051fa63aa87e8835715ac0d5488389f61d2a39bc8af112e0d3a27dc73709f513ce2b084f28d4f25cc30a860f0d4e27ca3ddc28308c21eea3d5c9890ee62602325cc7d034d0a3e493892d14ea1d5414783e5116612cc3d585690715190e39f8318822b190c325813c81fb045407e4851944e064a1d4c59f0a3e0ea241fca0114dd142620684090822104c20786870f2a142453c403b807629bc3a28a748f2b200453a46c98caa142650e89ea807700ec41f44898cbe19843644449893e122201dc5090822104c207844914da220c32b848514de158405a81910be100ae015803a8be31dcc5378a0114ea17dc3d38a1f0fea17c43ca85b70bbe2142441ca6d08921424209840f114e1dcc05a821b14de1c245008561110611fc1768a750bee195443d488394de15845378a0108921dcc5368411081e)) (q (ReplayFast.packedGroup 6 0x88c2c886ab14da038c172840b06e10b9674b825d0bca29e409c840b0ed617bc3ec87db09fa0b9212bc30d061e12a210cc4dd0431008653b838f07de091200cc0190f022344537824f14da179440c8817165a3a5c44285d914ee29ac205877313560b2c3b440199d2e00640a68a6a803300840a2801914da1e041278819102e095c0af8409021a3a5c26e88d1100229cc53788850bb229dc535838f0852091420b8e970f02093c536888514ee205c12b85e5103229ac21488d1071e057c204810d09ba20045398b2d08fe291c38886ff0f86104c1df867b0f9e09cc41d884b0ee612fa20bc41f12e2102c05a821d0a6608b420b803e883f1e041278a6d14de22144008a731032205c12b815f081204344688e9714ee0e3c5358429048a17640a280190286204c26e8b2d08fe1f0c1df826b0e5a0874116822710c21dcc1958219007d105e195886088170e3c26e82b30ec108661598878807f26ac2564021816a2004539847f10263a5c26e802114da1e041278819102e095c0af8409021a23441a6836106b229bc74b888514ee29ac1c7814d085210841228447064a0fbc1138034804329b43c0824f1032205c12b815f081204342f281431d2e1374468880114e61ddc159841f0816105c27f86ed135629bc44285d914ee09141658325006e008401f80810f260862010c0db004a008427a45cf94e60d8c03a831e897f3a5c5238185104e1c9c08685cf14ee091410287c307ee1f4c3e883bf129a067c3da84cb097d0b2e2b482ca8cf7088c35887210cf627ba066c2050ee6142406648d795e61ed23c0c8131d2e13744008a7308fe02d446b87810a5229b246bc879053210644698a6c88ab156c22a48d5821a091238dc07b0e351e065368e97016a0acc20f82b90f0204fc26e8819165a205c4d5815f0ed61d6c3e4884b11aa220c37d83a714dd235611f85810431234e29489ab0479234642c8a6c863704f418d8508919f1974466c9ff13d521de4c4834290df21bc43b8a8484df1cd4368405b94ee04ec137805a905314441d646d78dae036a40ace170e051fc60b5831e8da71b4c53747938e22088a328c81514ed17fe53b842900b5131e4ff881302f911a62f385fe830711a43f8818281c329bc27880e10f25110e42d8a6d134620a210ac6510811034e6688ced088501461158214808f29e44d884c6808301040698051009a0c82020c041008e0c82461c8b50f0e1d543e4488f8eee1df414c487b826e02bc02480448e3b0d8c38e44fd8d7e13f21a2cd9106890b861708464836b06d4535485584660342428ca4510260d0221ac6570cba0f8a0b6c43502d920c617687c48fe708fc2c0857e81bf0ffc06f47cf856621523e3c42d0d111d86214868882930524216842088d317ec3f9818286fb0df425284688e670a5c296470594020a8a380c65d140227a2219c65d0ec1056653c8e77050e10ca06fc159150901fe06f807e8913331c668848914dd158e2b1875a8ddf12ac46146a5948e1cba311c22b0e0202ac32b812c8abb277c4ba452b94161eb2289cb29106111ce15d87ce88bb371c295444d87ae114c537442394de06bc22983d687531c242b0847281c729b453c85eb01321a9407186ac86bb028431940f981f2200453a40ad839a02b42bf43459b4a10fc226412594f2287453685eb04c21a8404c80e381c6049216bc35d06f20d42165c84b0c810b1e1c8845c853b092405a857e83e7334437740f990a203e453681f30c26291c3e341f3859602d453580f903e6108c53b843709b2263453a803b119a1db453682c7143e29bc5008561053a12142da837f06950a763b9897b053a185c58186230fde0e9c11d42c794de29ac2bf824914ee10dc50f898d14da16542dc82c68597195453742c78ee60ea214eca6f039e16541d441f394ea1d1453740f994ea03e40f9874514dd07ce211829c838b0b5c2ae40f994da29d453588cf0846136401d88cd0ee6153c05a8a6f0ac220fc3b680f90a260b1c165834b05f211bc37983bf03e611f207cc773107e29bc12688a70ac2195450f85f7068a071435e887b03f61ccc38485df01f2223c4bd8717130a1c121a2ca6f0caa29dc40f849107ee0efc0868344919f29d43a28a6e917307b445c470590c629bc2b083e50bf61c1427848cd94ea29bc522872e91971c4430981b0916f22dc512871708e9144e15785128af30fdc40f42d78e720b5a092c4c1024a15e409e41c5914e1efa0d1c1c5034518fe536859d0a4e18fa0d8c6ff03611f3e15c87ce8c9319245374653840a194a464c7110c9e16e23e7c1a10e011ef609c85d30739108e01d84228eb714a43de41e39c2a078a38ec0a30e391abe0a687a08d471e346d846538a4e1f3a324c5610dfe18e22dcc5df0d6a16e2320c2050bde149c11d44598c9211622ffc5630bfd139e57e86ae896729b42f5809909ce12cc09e42e998460ba4610463f818213a2244c3bb091107562f58124835b06b40ea44c794f217ac26346018e3211b2211c6a3084516e63578afd0af915de377819c896718fc3208a8485032c6c140442389661db453a84d914d6291445380b50846195c0e681cb14de2834279875b0a9a07e43b988c90aed108e05a88a70afe29bc50684f30eb60bb44348773084629bc536841906fe09e430085b90ca61532211c3f913c2108a464c2a51125) (ReplayFast.packedGroup 6 0xf6a013c9ab0f55006e05b814d0036009615d802a8037006c0128027085205341cd858d09ba1f3c3b98a6d135616142c480030de21b7405b802f00020ae413582eb075a09d4537834b084229d420c85d907da17bc1e6855b06c900be214814d14da26ac37880b70dd21bd409b8107006a00dc0fe82010d560574180832b01b629d41198223020e0e6c0a6858102f2103c355402794da26ac37a86f70f55009653b829314d900762c2858903e9006e01784e70eee1bc437b810f14ea287c00d833f13dd006e53a8777021e163405b84dd05de00543e7800314da1bc436e86e90dea1bdc00d86f7085229dc53a8a1f075e29ba00dca1f03de29dc1c789ab14de006c53b8a6f05de29b405b836106b20ce400e8a1f0b121ba411980810d361794127807a803b008c1148713040e1b0a00dc76506a60e041bc830d0b02020411f802514ee29bc1c780150026007400d814d0eba05ac3008027045a089c142802107de2a0c0868257094208d4276402f94ea00bc53b821083eb1a5c13a824f03e90846273858514da1bd437b8211021e132c34b4211943e0ebc537402f8b1a137405b82ef0696106453a834d0f9e000c53686f10dd21bd44d5862f09ba0054177814d0f9e29b44d5842907020d641b080b70026161437886dd0dea1bdc2c080810c0212bc113816b062a0c4432c823f004a1064267875506d20cac160802f09ea07dc108882e8cb329e41c783ef0e421c4c0f7462f943e1dcc1868a6e8c17093c09844e794da29e42f58a6d14f226c40ca8a7487ff27fc2a642358d7608d2186c60b0b2a17ba0f7ca1f075e29ba087c58d09ba00540d08a75074602dc00981ef05de1f3c2c28589000629b437886dd0dd21bd432c830d0c5e093c20485e509ce088c0878569109621341ff46598006001a265c80b14dd0ffe102827a861b0cfc248830f14de29dc32c8205027a0c343a4873b131e264413d88bb116620dc2fd84cb11da0e720fac74f0a95001e53686f50dee26ac36284dd0f9e29b44d583a305de287c37886e90dea1bdc24884970c5e29bc21782930946182c2ca824d13e61f8c2f788b30eca0ffc2fd836106b2001c0fa83ef04661b0c38946c594ee1eaa361c3110eb901ee37b866680e701cc03d84ae859b0c14166430d94de194c39a873b027204f42e9851f061a0d1a360cb170f6d1afe15d81ec8d5f0de41ac83528d5b29bc2ad86c287630ec40ff46ab826e0e6c43943e38de60f8a34cc9a112e9080e14f82028d1b268434c40d99436036458789e68acf09242b346838e0622fc70b467d8a520b52140ca750ad221a450f880105021cf22acca1f0ab113ee3c284fa8ab320042ac457b94ee0e44166ca7702760c941664521867e19f215ec521057a1eda057c011001e0cac057857a8cf70bb438e466994ee10a4182465391ae1ee2308c24f0681172622383ee88d31c2437f821a82df05ec63e816e81eb03d4539406d80da11a20e2ca73114e0712267c37f0832133c11e45bf810a194a2cdcae10fc915d6409857485cb22d41724443829a110a163c3a3058d1646308875a8ac7193c4654369935e0da2044c08b0111155e216866889bf200426f454d93de2cb44f444e789ce1ab227ec24910a912fe40686c0856f0adc2ab424d93f609320d5c803035512b640e86ea870722bc1c141e183c2382a1dec4d5054e22f216fc07100fa286c16f428d8f4a3642030c33f14020c245398ae50779015e1ff828c803f018400f8056891f11446f084f688ab054c235441f87ee235220bc37f10f50fb64d5889914f10fa653c83ed15760fa21b8c4dd0d5d0cce1b0835907dd0b9620c80a306a50b36138871283c3383419b85c883b706240da417180da11a42f388f30c89006605a8018814b29bc4ff854c80330b9474b847f100229cc40982cd14d629bc113822d0e12220c00c884d0a222cb410c87550e9202943b98a6f110627fc2a6830f027a17dc53640a594ee029435a81710df629b20b8ca79071e137442b833302fe07040ed81e109fe05c42df8298814b006474b847f10260b9410c875514f229dc1438e771c4237d441c8e0d1002378421f8d0914e607ac6c882cd14d6331c285822b17fa20ac283817b19aa0fc40c08da50a4a0a5c2968e650a2a14ec214838f060a1d243b9870911060ed405285f714d9029609e8145061e0cfc4e889c9104a3b04608801d014a06d434180d30d0e12ac6d88dc710fa380c70c87590db239fc747868d076e056473487031c2a37fc6f485f11b5a36640ce864b09110c3e22a8a6e85cb3a5c409888308fe006442682190ee629bc3a48a6d10322cb440b87110bee158c2db824f0bca1ac2166c88305ca0b341498a6c861b166c3d942cd9d2e29ac0a6881309ba220c1728019109a211c40c8b2d08fe205c10e82c304921aac1118a6d0bca04e43bd824913123a5c10c82790d7e1b144d5842f091e0b343b542e585ca29dc5358019109a20045398819165a11fc40b8e9709ba053418682c3030a0c3c74b814d09ba0b0c3888a6c861f29b4187838f0ee6158c1278a6f081217943e1867a861f1d5453c430d9d2e053426e830d049208743888a6c861b1aac1118a6d1d2e29dc12e85e514f21dec20585f70e9216dc53742e594ee29ac00c884d108e206459688171d2e138c52389dd146628f44b8897312be053410e82c30492)))) (q (q (q (ReplayFast.packedGroup 6 0xc6604686c6862b0acc19e4311900210ca184ca73061200ea186c0810fe50c260cf8318860f29cc41f84b485ff053416142db8342135c1fe42d981a61a1a167c9890e6a0b6a165c11701fe13a215ec8af0b6508f619582cf0479089611c822484ff10ec2238a8284fb067c15e42018c960f2a0f0c45503c107c63aa89b10fd907761008e0a82b708b4262843902b5075e28b851b0dfa36c20d8c3ab04fe29d442c409f8a2209f442c404b998e034a017c1d703be0342007c82b03b9001600780050f460834065400f9822019a002c82b05fe31f453587a3005e032c5368c8d03ba0b645378c11000a003c025877701960c1c2a7404b9592027c09f86ff0e223284651845f0c8e18b431086570cf219fc19585630bba29d45398561035607e4309804b0bca0cbc0f881390e9e1f2420c88b3117614ac22d400f8f46032c0178a6d18fa32340ee8c11000a003c38881b10595003e3d181a1019600bc5368c7d191a077416c8c11000a003c17f87110c5a18840d881ff06121dcc00a84ff0a9d0c2653a8ac9014610ac2ee841914e60a04180400f801e005c0d0430785720aec0d043038ee61902180c7730bdd0bfe4d58a6c85970dfc44341b18c26195c0d88a6e833b0814284863081973424065819c8353032c0d4402f94de331c24481c3005d0b0623f8813043104161ca810485370e443904151948e0542142c65514dd06f60de8a6a84eb22d43a7847884cb33ac680425f8efa21da12bcda5087e1a9a129cca11946191c3268a848483268c4104235825e194a113c73b0ca5026e04d87d2844704f42db85690d61085622886248423382c1968e0c840f1dec43b420190de38320fec9f7142a27aa088c43706110416082811083eb2634213897c83e70cfc248854c83df109c01d842083d3099412f41698f2205a2085ca770922101c0f48245021604ea0f4ca7704e210120eac1d514f105f653b839107de0f120bcc2ed092d05c6120844f06f9043e400843d14e5038e124836a81b7068424340cb838629bc66381f2816f04e43a788528103052c3d0402d94ee041c1ca83c2804f11ac00181e0803b29bc500856109e1006e12487110439001e0038a750de21bdc00d83ff14dd006e53a8a1f003a29e400d86f10dee29dc214838f060a032c536802714ea007453c8a7708161ba437886f509ba26ac3148007143e02dc37b8145005a1dcc32082050832065c11d832b008a081c123823901b629dc214836106b20c4456f8021020e020206dc7650f8900b60a28a6d004e29d400e8a7914ee102c37486f10dea13744d58629071e10a405b802d06c20d6456f87730c82081420c819704760cac0228207048e08e411480210e26041c18a8080805b29dc00e8a79028a1ba43788a750dea009c01684dd14da102c4d58629000e02dc37b866708fe0d343b287770c81032e41287c281031c6c27f407794ee09c41f98364805b29d40038a1f0de218aa013c58d14ea006c00e8a790dee1bc40038a6f07fe29dc1c78429060a078426e8027050e39940168bfd198e05bc66a8c1100ce1e8c069800b07e238846d28ec11cee02dc2a6833f14020b346f080e90c9612240d481c900ee006423f81eb1b2210fc25585251b620a5c6e3887d0a5e14540f486d90eb238646fa8e0280ef1bdc53a80070ccd00b653784dd000e007453c801b0de202dc37b814d04560d8c183846d038213fc34287af0c1a0bc401686df0a86032c394807705fe0c0c2ff886c804f13743e74007803a29e426b80070386129c53686f50dee0bb418b802714ed001e2c4858509ae29d453686f10dea001c2c687cf077a02043a08a6e81031bc436e86e904ea1a5c3a787350a9629bc35688c9040a194c13d898f132222ec459884b1092180a03dc5950409001e00e8a79074629dc248801b08520b340a284d714ea29b437880b70dd21bd43e782ed13561dcc3148641040a10640cb8b1b0eca08ec15c82bb0b7e0d841ac832b034201141238239004229bc0868107042a13fc127800680db29b412e8569144e17ac3148099027a15143a68924806b1604383401d94ea29b437886f70b1216144d88035143601b453a814d0dee1bc426e803500f60ae415d8a1b10621ddc3e7875514da26c400d86e90dea0e8c0d0808114ea29b400e828914dd020653b84290f860c5c166872107be051431482610d5616fc165800680db0b7c2a6813900da179c0b8810d01b6191203dca6d0b1a137437b80b70de229d44d88299099e149c0cb85850b1200d437486f5143620c403d8817049e01b42f3810d0c8a038c37a858d09ba1f3c3748a6d0b1229d437b86f1016e00d40cb89b10532133c2938a1b106201ec12785e7031a191408b83a3021e1c8453784910101043e4d882610ee60b2a071c54d02e2036e53b8429071e094a040c28914ed01ee50d875514da26c40be89e7067e0e8c39086290bd604c4322403580f629d43aa8a6d1362162437486f50eee020420c87d5006902062c682bb057229d426e875514da26c42c486f1016e1ba437a86f7029a286c0ca883101c60a6c2f383530b0211b413a801d049e0d841ac822705be29dc2a38535072e0c5c3898449094a100203dca750b1a137453689b10b1202dc37486f50532065c2678527006900de51380e2806b1d5453689b1143606542de829b0bce182a017ccdd08a6) (ReplayFast.packedGroup 6 0x143a005c00b0a1d0fc61dd83f089e73b0429c44ed9d821412244cec10a0510465798410809f013c53943a18caa0e8211bc429046d0f062448a7284cf099c53c406193fe0182162c3c114ed069e16281a6879b0f3453c440189c61ea2162c3b9080101be177806e80c722ec521871500c50a0e74783d11cd20a0c0ac82c48353289c0d440ef886e03ba12bcd9104ad01ee51384a300f50c7e18f8a7689d708ec32d44e781d211842bd433d8a3e0cf2270ca010c9101de03b813a89a3152c09c445f9b22369421f86ee84af366412b443393460752215c42b08be10ca267cc230b823082262cda50d46131200bc4d9002d0cf62e0833c8827184c20944cb9b3636b4347408599ea021467944c5887e2302250c65d09410f766c888ad07ba10ca0d4c4a309fa023a025c405009606a2261c3d70689127e24f8486802f0e4400b44bf94361b2a257ca01100220d21b2c24f06c912b6440844a894b226c15e437d86fa37a2251ca270ad9128652383fe81ff29e43aa89a109a203fc0c944798cba292c2634475931a10e222ac26b0e25005e17684910e41005600b8015054a22e221cc19f04e6194a1fdc5f108650f0e2c683c281b729cc40080da8787292c11e43a193fe15d2027c2730922013a1cace0b066a3832190cd990641025e3ff809686871734440432791421eb2190c40f08710c7e1d0865085a707340e582b0857f29dc1cf84a884871dbc1fd423d90260fd211bc98d046d063e4c684290685061621e845482d70f6c4f9416385da0d7c463411f8946127454140ef84e60afa06dc70514e503464d088c2811b099466480d280cb04e40c285e880c7267c5118474809b056430281e6804729d4011849105ce29ca011ca7500c6008c53a88170e9e02d450f876f00020bb41b182e508f218241198065057606840a7816114de023426a8001057606843b7874f094a29e41d182ed0e420d8c1728a6d0caa232402686e0811b081413d8a6c80cb008c1b182ed094a29e426a80b50bba036c26a8a75143e1d3c17284a514f20e8c390876f14de1954535822b14da17dc256801b0b72047a031c2e714e501361248a6d04f616e4102402394da29d40318a75016a1dbc3a7881709aa0bb4011838304f61e5c2724023894a29e426a82ed0002008c15d83a30942128c0d08a75016a287c026842914d5013603284a514f21354176800105760e8c25084a30922068405a874f102e013403c876f07f60b9c1df810d0952023453580b5029a220c4d58225072a0ccc3f8406594d60bb43b78a7507f61d3c40b84a514f213540a689ab044a03943b2833300f2207a031c2e714e50136026814d14d501362348a6e804729d405a8a1f0ede1d3c40b84d502c6065c169847904f618241198205031e129453c80b5143e1354121816305ce054c3b7874f032e09ec24882ed07f6205c1d189ab0f920cac27285350f3612a4011804d048e08e4199832706ae01941148607045a29aa026c16b095203441e1838106f2013441280eb01de0ccc11e860680470c7c190835906c2018c114802307860e0407583ee847b1c242d4416385ce29ca06dc491074600040b08163095e036c0a7877f14ea08cc11e44af839a05821fac89b07e912ae6cd83dc894b12ac53685eb13621d4450e8925033e12941d184bf0e6a29cc53b849107ee1c4c5354449889229d2255ca75102e025a252ca6d0ea226c4133ca1d04cd128624880da89330f2c2d780e905910fee39a83fa8913229c2c94473885a0d2a236cc7d077110f6646843c8873230421c845f8dfa36b2021c37f008510465378a730ac2280428f851d0821115663e8400889b135c1cb842087730ee442e8c8d001d016e17a805a889729bc4118452889322d4072444787ae06d42d74445849e0362009c8b500250f061e28ad1078110f60338c9710ba31f4462443b94e61cfc506851309e50b6628582d887e70eec20283f104ca0fca1d4c3a914dd10e66e4887c8867372443f442b9b8e21fa207c78d1b65075e25581d682df05bc66a440782de335a005c16f001505ee0bd8cd4880b05ec66b43bb82f6002a0d3c1a707750f2e0d383ca8803069c66943b990560ee21b7c82b0a0d03d61b180f4806f00dc53c411d8de60472092c12514d902be15480ae816f13ac05b406180c229da1a6cadb08e509d6404834c847b204413a410f9026043a03ec6cf14f101c6038807c82b71db411e40b386de056a012c0b300490c663ba8590810b021418c426f8ef2204413743f58ee21a721efc8190b050b661f882d886a71dcc2a742ff84560bfa0c5c3531a120f7c66b818b0d0e331c06943f38d0e062a16cc2d903150fb64d5838880cf019c283426599ba114c13243df8016335c1f843db900229d21d4c3a904350f3e53785610da5071e0e3844c879b179c36740978f0a1b4204ac095012d0d9e1b382a7069d039604d80e48787035420c86d68757130c1b08350874f03a4230844b07690e6e10286c103390e5653784ed074e16dc433823a831f10a4535407f814208fc03f407d80fa093c368409b81361f22009c7710c810036009800d03da063a1bec5f1100a1bf4222412594f2268c0924369879e0f1a1b2ca1b119d082e102820b1362149c24c435382f620ac283434d948a0fd21a5c2a709aa108208ec581023a04da19ec5ad0b610ce60d684e10345)) (q (ReplayFast.packedGroup 6 0x9242ca8a6d0b72065428f85f7094a0e6a0caca77091a04f439d823482f33044100416d86c208b40b64095884a31f40d34071994206f4651405794d629bc0388a6d00ae29d404a88c90cba0a4c2538a7707220d4c26a817914e62804324409594f226c42f0819480af29b453a853914ea29b4537807100ae0a4c53b83910582135417084a702f20252170c2c10cba1c4450f8595040a26ac3b9823b0a4e094406d42c18ee6153a04ac7730dfe29cc06d8561114e1f7404a84ea80e329ac3a98a6d00e229d453c875504cd01c6537865514da13640388a750b720a745354071858201c402b8a6f14da0b8453a805d14d50bd62b486b70df5017605a8a1f00460e8c32a84d91356053414e84290afe017410d85950ee6091c11682050c82004c11d85270a52036c1768491032e1abc1f7817d0e260434083843909fe256c0a0840d0271036e53988a701b50b8632a84d914d609b414e82ed062e1dfc53a8595040a0a42160ca6f0caa29dc052807114de29dc5368a6b029a27fc32a84d900ae02d4234830f040a29d4148c9ff135622143b5824f099901c653689ab05c229bc5368a6b09b20a7432a82911b2229bc6848a6d00ae29ac6468c7d001e136414e8c1102e215dc6cc8da506de11b420282650d0e20cc12b842b0ee621dc74b843f19ba114c1dd81810a4a117423383b7198e29cc6f082ed1bd201c453a4291852216e453a429194da015c3b9887714ee0a1c1c88d9114de34245358c8d18fa003c26c829d182205c42bb8d991b4a0dbc236840504ca1a1c4198257085602d42bf8247047239944d58e97087e337422983bb0302149422e86551cee0b041768491092e1dfc53a8df50bee11ac2ca86410bf2004c3b28e2106661d6438982910626189a170ca790bd6065453a42c18ee629cc2b088a707b6280453a85f703f509b653985610731094637f8007082508962368cd080af29bc02b8a750e3d075639c84ae83730534214803b0899063e0a3859a82e32ff423681850b9a03b66118c2101d216ec1644057831e13540dc8251031e0acc53982ed09aa0dfc4228a6d037229bc37f87cf00ae063c26a8a7314de06e415982ed14d621e40b880b5029a03b411281d514f211e453a405794ee0c5c32e8a75094e184c43c82c114f21be438687150efa09343f180571162222a128c85714d507561d18689063a122c24f41b9831e29cc53781b914d9074628f858f0ade1b020dcc2b309aa0ddc53a85630caa1b8c1d08a7714d60a74205850d02be04920c7ca7514e60e9453b84f909b229b40c7801714f2119c30b8250831f29ac536818f1356118a0d9c0b506fe29dc1c884d905da12443b183ab06b20ccc2208a8308620b340dc82e0831f13e426c8a6d053a37846848d9106de11b420283f10302023434381d7052e287c537865508a633746468a7305da0e9474b8b0918221dcc66380f319a20f5c2bb8d99064222b46f4807114f214340ea86a10bae16da038ca77031e29cc1e08e65080606cc53786550b72287c2ca8cdd092237841c8828705ea37d4243802709ce37fc0f1850703a20f4c13087130ad6067c03841d198fa114c6c88bfd1cee0a443c18e211d1e1b8c0f3815f02b239a40e884f7033209b408a407180e2057a1d2c989074a29bc4ff84cd102e20640af8a6c89f329b43b9854e893313e43414403912a140a1e0cdf509f90e6653983db07810b3e1678138838b0714539426988320dfc07241ef84d20e640f7438d8cde20644f343579bd213e4051ce650a1e29da042c085014503b61bc835681d73a1c744838d0bda100c07580ec891f05ec1f843b5984630841da85c30a791186159837687b339dc7328a771bd637fc28187590f063a3c0f381591cd21c2c247881486ef02d41bf829886af0d641ab421589fa145c28982150bf10d3e1bb834e878b141c19cc7830505058e05a816281db03b454140f3991a29b45358c7d001e03ca19ac98d10d50cb61ea83d9078903ce63e80f2838b07e40e2425994ee399414383388347136445e40f397fa09642d740f1984630840f080f101e617e43ac81a284b318841e5849901160ed20f0c461099e078207bce0b1c1a0cb419a827e8107022c0418a75143e093c2b480f71636096219dc3790675151e38b870f0495099e53c89b104cd150e52383408a7b1714171441f883e191229cca790bd626c40ca450f8a5e1c2c28a850e8a2737d427e8dff0a06145a1c2ca1f0d95068e53c8e77070a068a276ca1f049e203a1dbca010caa28740b543399cd23a3c0ac84ed076e122419c450b9d2e144a223ca1f088d0ca6734850a85fb11ac0018e0b066e0bf4194450b8a1218142854447948a204c40742959026291406c42918f063a3c1e8852f0e16145473482951cf60a420d3c1a710450cc674b83d081473784539870b102a382c706833709ee0cc4223834480b729dc21b805a8087028c02143c7884e0f1a27acdf509e9068e29d81a28a2714fc289450f9cd20a54282860509e6143a29ac489035914c629f8507050e39d2295ce690a09146e6d2843f0a4913d627e8dff0a2a13d429d8759034713cc3c181a31d1e142a28bc5150eb214ec3c1851389e63a3c287c1ad0a170f4424441d19c2a074214ac2950a79142614a8e808a0f1b6429e45058db23a02281ce051c3513f6701853089eb380c70d43bb8776) (ReplayFast.packedGroup 6 0xeec2dc82f51bc210bc14381810c8211ac09e852511662c6c608846d052e1014132868708be14bc28a80e91cee01c466382250aee095c6f484030eb21e0c05f870b1bea37fa038c36f08da1014132868708be10fc6d28d9119ba114c1dd81810a4a0a5c6468e970a2631f46f4800f00e2095a074c6550d42090435982e281bf29ac42b8a6b14da0a7453a809301d2102c63e804d0caa29d41c28de11a12364466e836f08a60eec0c08a73012618f471080571cca29b414e8e9708da1014132868703ae0a5c6468377056a0dfc05a888f18220a1c6fa824d143e15f417a800f02e215dc6cc832101be39dc12e86a10466041423f82ef03da1f143a185510de6041c0818a3d067e0f54196818308ea1c4a082c04d1a1238847328e97050e18f464680df1cee17ac4d180b5053a287c6c88bfd020a185c379872306d6119c039892508d628f466382c9076a17e406081990eb20d5a082c763016a0a1c74b8e211a12013466380c11bd2100c6ff87590146382c013830b020a1d743cf40e9943e19542be8a790a1a0b842f582230bad037e27e8bfd042a145c45685f907ae382c706833703c2076c0d740c1915a03cc1eb40bf94f239dc143853b04b1015e0268a7514da015c4ff84e309ba153433080c080af29b453a8093009a015c05f40c193fe153432f8206817f26241268a6b13fe195450f88850e860ebc14e82f508fe20641278a3d0b721dec28e80b5062618ec3d887b3027a23dc3fb87f9030602fc06086fb10760f8406f40e18c1e115a06ec63d0239033e4c482350e5502a6522825e8127024c0268a7714ea2914121881307ea162c3f083fe812729dc026809309c629d41ff86548127015c049405d84860172049ca77009a29d450f809309c60eba049ca75009a19545368a7714d60a742dc8a1f05ea27fc4f588171032024c0268a750caa287c53b89ff13d611fc53682f514d60a742dc843b06ee02d43bb82bd13120672049c2050e9626ac3b5408793fe1d0c40b874a80af215c535404d809a291c02b407182e215da026ca6b00ae013426d885680bb057c1f6404d80ae27544f084db14de01345358a6d053a15f2026c04d00ae25c45358071009a015c4f089cb09b629bc0a682210e120c3c53a805d13c2277c4e584db148a28f423080a880bb081453689ab0c8208ec58d852704ce04f402e8989044d01c6026805712e229ac53a8a6f14ee013402b89e11396136c0a682210e120c3c0438057139601344f084db029a0884384830f14ea29bc53b826d08c2226c3718a35147e024c28f81d10b162624038409394ee26240ca408794da26242fb819480e31ecc3d881830e6a1ef2026ca6b00ae291474b89d513c2342426d8a6f034e02d42bf82490472091c536857d00e2216c55f8147024a166c1c8877314ea0bd4049816d0922125c24e8313009a021c28f85f70ec603741ac83331312047c220831b0f6210c4232819f02ca0f22026ca7514de015c4f084db148a02d42bf824913aa29b42be846b05ea04f4038885b024a069c68489df1d2e051c55f859b012637d42d587731b22114c1b78cdd07760604236840504ca1a1c0eb8c8d048e08e47108a3d049a31f40078c1102e215dc6cc840f08ba14b40ea8de1064217e43ac81e5009a04841ef89890242033c160404d88d60e4424b849d1bea1dcc1438e211d2e399406e850704ae26ac34a8de90bde26146ff88b30e1617ec73486a10a12013206ec0b506ee048c03981b281270a1c6c8845317fa0dbc66e83bb030211b420282650d0e075c6468a6d1c4229cc6ef826d01b6114414b8e65099e18b40718e771bea14b428a853b182206142bb8d99064217e43ac87831d1e079c0ac8e690e1637fc6f4874718fa108a038ca6f00ae278426d80b50afe09244ea8a6d0afa28f412689cb08d203743b9811b14de015c26d80b508d215fc12489d513c2272c06e8a6d0afa28f44ef8a7501520bb41898057148a29bc4e589df13c228f426d80b50afe09244ea8a6d0afa11a40d38a7501520bb41c884971bea0a1c60880dd0b5634246c8845317fa0dbc66e83bb030211b420282650d0e075c6638cd10aee3664207845d044208b46468247047238841268e9700e20bb41c88497093a124405a851f0bee0ddc31e8763056a0d6408f8431046a06cc0be80730ebd01c609e846b026229b42be80a909220e4414380dd0b5634246c8845317fa0dbc66e83bb030211b420282650d0e075c6638cd10aee3664207845d191a3884126813d08d614b463e80f307ae0f7445685f90eb207940708e6500e2141c1ec82610bd61a844d183d30e9a1a042b589250d721acc0c187130126057c4988a85087210340aa898d01d104c629683df18fa03cc1eb83dd115a17e43ac81e502423994038850707b21a843a686b304820b8c4598130823729e4092881b05c21a844aa813d0306147c3da811b0bae29d2189c4a5070626ac18141219312221439d863b0ca6147409084d0846b262411a40e9821a05f2038c49d05da34246c8834503661d8c0748359033201c408f40e193121cec31d86530b320382054c24d14e6104406d8561114e007435e80a90d660f944c2859e83ab15840fc81d485c310cc53c42c18e7618d432942358abe1ecc48181bd83060e720d3c05714de27544f089cb09b629dc136898905da29d405a857f0ee6))) (q (q (ReplayFast.packedGroup 6 0xdbc24781810a4a0a5c1e08e651cee388428a8df518fa17e40078070810b3a5c63e83b919a23234007807d1c42144c6f482571822025203ec9ab0ee622d4522823d0b0e25fc348874f020a1b32038c759095a1e0c12b8091017d011653b86570aca291411e85870bb207cc000874f00f20efc2c0815b02e61b7a012ca77071e06fc0e084ff0cae156c02280250b0207b413586370759012653a8a6f13fe29b40388a7514de013432b83ff13fe00ac1218a6d0ee617dc4d58041038206fc05a8a73029a13fc4b982c3032e1c2403e80490602175431c839d0aaa015c07e407d805629bc0268657131227fc3b985f70ce20654187407180ba20643a140578a521762024c55b0ee609341ff898901ce031c51e8903041e194a020c0411cca29dc6f0802b087e36946848d9119ba2ff41b78a6f08a60eec0c08525052e29d450f804d0cae09343b984471c4229b417a85f7055a32342368405011a1a1c22f83c10a2a1fa4038804114ee10a4537802b14ea111c7108e651bc210fc6d28d091b2233741b7845307760604292829714e6013432b8a6d08da1014046868708be0f0428a8c8d13561dcc1268a1f016a0e3c18280490b721ad4124870f0e2e304437d81030466331c2bb82571bd2100c3ac80570eaa0904451889c80af29bc0158a75088e38847328a771a1239dc3c180bf1bea015a024ca6f005629d42238e21008239946f0843f1b4a34246c88cdd17fa0dbc22983bb0302149414b804d0cae29b42368405011a1a1c22f83c10a2a1dcc2fb8a1f05ea26ac1268a77007e0c0c09e83a70f8222ec4598c11030a15dc12b8cc71bd2080420183d70eb20d1424c8e690a1202fc0748049048101c674b8c7d001e304403881711cee15dc06f87550482095c51e8de908061d6428384f3035a12241e88e8f0a0a39a424c834507ae01dc310893912660ba40d74077943e1d5412087730bee26ac181813d116603a4024c70f05c501160a2855b00ed010653a8a6f13fe1d0c40c802b0ee6287c026865714da021c17a8529014a00fa015c04114ea29bc015804d0e8a2b242da848510f101060158a7514de291439740379402291450f816a805700ac0268ac909c629b401b8a6f14ea024a017ca791cee0a1c27a402b94da00dc1a98a6b009a00bc0e581cd14e601f453a8a6d009a00bc53781c30cae1b8c0158a790a1a268c2f5815f009200bc53a8a6d00560114026865714de070c53c8a2705ea1b8c01b850d02be29cc53b81cd05da16d402081a1073e0eb404f404994f2289c1bf80b503520cac16584c0808302d41bf8a79113629bc024846705c2222409e80e3067a0352015c02f14ea00dc536804514de013453b8a73039a16d41bf80b50c7a068437980490dbe00ac32b81c314e629dc24882ed143e0bd431e83910efa226c0e581cd148a0cd416684170082092413e81cf0409011653783a0807329dc4c489ff014a0652017ca6b009a01145378a73037e070403e803914ea0a5453c837f016a0374024802e80fb048c1bb404594da29d403e804d0cae29bc01b803914da29d450f82f514e629ac05a837f111e02140228e651bea37846848d9119ba2ff41b7845307760604663817b04ca1a1c0eb82971c42304474b8287191a11b466885771b320c8406083c11bd214542018dff0eb2028c2838c7d066e078427982c9033206b424c832880fb29e42f5807c808b09344c489ff07fe22140528743147a11fc40b8819049e0c4c022851d15ee1ecc3d88183120613ba042ca6f088d01164c4830f019e147c28e813d02721cec2e981bd0ca500e65378a7713fe00dc5368a750e86206402e403794d629d4042804d0396073415881c3159229cc5378657029a02c41cb842902aa06ec2268a7914da1db422785eb0a1a1184371856302be00dc23082b1131200e201bc03710b20a2c2888159008902c6042804d1592072c0e682b101620ddc5394045849204dc38c80490dbe00ac299801b021608b40b98045048a0dec168415985e60eb2058ca7714ea29bc0268085039a1b8c53680b107460c8c53c813f04de1d2a058c085009a072c0e682b114ea29dc5368a6f0dc629cc4c480399136221401c813f009202c42fe82ce807300e409b800103621d2c0cf83b282ab10a41c78688810b137404282b306ee29ca042ca75010a29dc537829514f2102c5354085810a29d4537804d0cae29141ff408589ba0acc1bb8a7280af2ff46ff8084809b013402b87730a9e29b2098c65d148e29cc500854c809b29d402b83c300990486539865d097d013602b8a4714ea29ac02b812114da013453789ab0ee6094432e8a73114e28042b08311100219241838089107a1902010c02106f21abc35f811e8243015c537804d0242291c53a88010e010486159837f14e6047e26e80b505310476144836481e337d40788a74810b1c2c0f080270462021208dcde117fa1c2c24c8e0b1c1a0cdc0f08345031206d40e3405780ae29ba082c79904f5015e0268a7500ae111a081c46d020502565fe80948207331c66840ed83aa04f204ac09501da12b202bc04d14da015c27184dd1356118c307861514ea13b206fc4670c1e18542224093943e203c40b881913561a4202bca6b10ae037c536877314ea17dc4d5804d049a10fc6d280571cca38840498d091b220dbc66e84530caa287c3a2829d0fd2) (ReplayFast.packedGroup 6 0xbc6d284cb07ae3044079402f9bd237fc385879d0a7e10ec0178a7880f729bc50f83db148e1b52030ca73003229d40e1823f07b602d4030857f14d5018650f8a6f148e1b52022c2a50f1500665378a75003204c453a8a6d008a138c00c8a79001e128453b821700d5011600c8a7502620064536861314ea128453b8a470cba29e40078a6b008a0d7c43884370a9a0aac03081070061011653a83c3003329bc5358a6d00f601142718a75001e2914046801910ae06fc24a803114e61d12018c9ab06be22e40a580af00621dcc11d87df01dd006653c808d050e2ff41b7846d080a29d403d80b5008a29147108a6d1b4a138c6848e77001e337413283f3010e1d1422986871cca378428d8297198e37d46688577098a0f04047874514e6061c1af8437016a3a5c00c82a7029a0e3c19d87430a6610842e483c6811f145c10a85f9099607840bc83d6811b29d43a28a7500f60114271800f14da02d453b8087148a215c24a89ff14e60d7c1aa847f0e85021e4ff89ab09c6287c32a8745110a1d0c17a8a7308fe205c40c824f06be1d94200815f0a52154c3e48b030e92213431f86a8810b0a7c1ad834e801b02e4006407b94ea01ec3a28a6e80f701142718a4514e6003c14f837680ef29dc23f82ef03da1d0c2a8833f0ca101c632a88cc808b29bc53a8745001e29e453a8a73016a011453b8a6f14da01ae50f880f008226ac32a8a1f101e153440b881902be0f9c0fa8409009b0434030404594ea29bc1ff8284808311fc40981ea80570a843e34025826a092a007c00f004a0d4c5364025804a003c537804d0cae00ac0078a6f14da29ac5238250805729cc5008648804b010453a800f14de0134012802b03860482015c02514da003c0a8802b14d6009453a800f14da29bc18c804d0cae01141e6824f0a85011618c811d14ee10a432b838f14ee286c4d88a470c2618440fb85e7083d0096020804d03860092015c04103860132012c773001e29b42a78a6b001e01341098a6f001e01345368a4714ea04c453c84a114ee0e3c3348613005626ac11b80b5008229dc1c789ab0dfe08340df81c109fe065c21080250605010653a8a6f0082003c53986a48083003c0208a6d0ee6153a020c77314da26ac0158a6f009a195c0078a75008213545368a1f05ea2324320804505760ae40d04045816a065a020ca7514de003c098800f14da01043b9854e8083003c020800714d501060078a6f14da1bfc01cca470825004e2f18a27125a2684322400f94d629d40158013009a003c0e18a1f14de09343b986570072178c4d084a3011e19141248233127202d444e854714d900e60268a6f0056003c53a801300463a5c0e18a1f01fe195c05284710d6a054c21f8da51a1236445fe836f198e123c0c0852502f60994343883308ba114c66e8ac914da01f44d585df0df6388463e8005182215ac6cc8257085600e42b082e7070e057c2ec81010a5213a201cca77050e39945398de109ce37a41e584c31cee37841e08403093214543ac83c48047195c0e180a514ee287c24184850d6a072c0e68ac909fe008c0a687a714da177c05a86fb025a15ac38485d9003a04fc4698a7310520682009ca6b005629d40208a6f00261dcc01c85f714d900e645380ec8027003c53982ed005610fc6d28d091b220dbc0268cc7091e06042928a6f038605ec1328687106611746f0845f078201040228e650ee600e453a845319ba072c0e68ac9090609340098e210a2a017474b8a6d0bee26ac00282ad0602304412b88bb01e637a403b83d7080639dc1a287590a76126419c405d8ee610a40a684ff08421e9c3b6864114d9004e026800f090600ac01c804114ea072c0e68ac9002601f453640138852053427f842114da1db40094041809a195c537800f038629d40204045805601340078a6f14ea0112020ca1f008101160e18657143e011417a8a6c808b26243b980cd15e6176c2fb8a6c807329d4026800f038600ac537865714da287c3b985f705ea00e2020c2f514d900be53b8e65050e0a0a007ca6f001e138c53a84dd005e037c536402f94ea29bc3a2802b087e36946848d9117fa0dbc0268cc7091e0604292817b14ea003c2718a6f0cae13741ff8e6514ee3a5c26984c91bc20a5c6088a6d00fa38845358c7d0772034c668868708be0f0401785151bd2095c04a80f102ed003e537800f14ea1d12010c70f00f5003e5358a6d14ea1fa45368de1005610fc6d28d091b220dbc0268041198e123c0c08525052e05ec53a8a7314de195c0228851182238840108e9718fa0ee40698cd10d0e117c1e0805d14ee39941438515191a003c04a82571bd2100c3ac850709e606b424483d11d1e1414734811b1bea37fa02ec04900d60172010c65710a207040df80b5029a13fc0bf82c30a66065c08f822d0cfa0b541bc832b009229dc214838f07de0084210817304fe1b7c24984550b01012650d89ff01c2093c4f5404586de331c0bd8de11a1200ac022845f0d0e11b406940459cee012453b82871cca29b46f0802b087e36946848d9106de331c24781810a4a0a5c53a8a6f010a29cc0248a7702da00ac5368a750ee617dc4d5804d0082331c0e081bf016a29bc0a684ff08520e3c1618533032e32342368421060a1c2466880f7004a0c04310807110260112038ca771bc210fc6d28d091b22)) (q (ReplayFast.packedGroup 6 0x21e21e840680f70d0c225404f831e11f200eca6f14ea013c00e807b0c32186c3728a4d0b1a0fd203dc01d009e293400187870d31013e03d8a75003a000c50d865d148e0e3416f8a470ee61a3201eca7714e606ac0018a270c9e158437f800f032619141c883f7022e04cc11181f90256025c027810d058a0cfc01e834880f729b4001800f09b2007405a807b11261ddc3098a470d3101ee00e800314ea137c539403d89e21acc046402d94e6283443a81fa803b29b403d8a75005a000c0078295003a29ac011803c80f729ac0078003003a29d4016829514ee09cc21b806b94ee17ac4d18a270fd215e43224049916a07c201ec6e30f1e221400185eb13460a5451380d10eaa136432285270a52214c495854511d623c447a85b70ab6110c1a386db09dd00c621f8088805b29ac53a807b016a007400780b1005a138c05c8a6c805b003c00e8a7500f602c421b8273000602d4513835f0eaa00b43b2819705e20aa4038807710b229b2016ca6d000629d400e800f06be21c43aa89a100f602c421b82730caa02d451380490bd61fa412082f500d60fdc043802d00620a943bb82a9040605042e5809b0a5204bc09e87570bb200dc40b803d083a1b2205cc06b0fd102c600180b5144e003c1af8a77075e01c427182f1000a02c43f98a6d010f003c1af84e310e202d4043407b816a000c53a801d001e0d7c03d82ed09b2068c01183510eee10642e589a10eaa026c53580030eaa136405a8a270ea615fc1248a6d0bd609040978756815f145405740b3816a00143f9404d81fe0392024c0030ea6268c00e800f0092138c06c88171032057c1f38557009901263a98003001e001442b87f30cae06fc24a813f009200c453b404d879a197c2a6804d03ed02c615480ba814b12ac1be408f811e096a04fc9a1013d007600e8a6c813f106413487fb065d01162b4801914e61ff44d184bd10ca218c42184b30c2a183c3b38852803b0074539800314021e54364401d94e629ac022806114d6011453983db0a820072030c00f112e22a426c8870803b29cc5008003001e136414f80b504ea195443c8a75090a0be417b846f0902007404f40458006268c53985610bd6287432a8a750c8a002435a8113070d00260018a730ea629d43aa8281076e28cc51e8655143a17ac4d180091142011412486a101d204f42fd852708b10026539800304ea0a0453a83b7146628f432a8a1d0bd602d426c83db1402268c2b081fb0a4e0184052861712de1fbc00485a4814b29cc1ed81290006003c53a8755050217ac05a84d90ace15fc24283f908321f2c1b94045816a136400780ad0afe12140e58044813b14ac298809d035a029424440af8bf214ec3ac809d0f06028c29a40a5814602941438e7506e9027e26c8a77086e1bcc1df810d0751025604a809f0359029e537865d09c10296748833081473a3c198409f9d2e168a04ece9709e5025674b850081270a5c27e408988ba14b2032c5f11bd501763928a7880b70bf453b404f8cc60192015c4d7005500de388829c804713640b140199482022200ac4c902d900460df8642800b004400a40038126001400c800f02c6000a004c7eb0bf5000e0018019000a0bb4049800f016a0fe41bc807b117a1ddc1de8a7914d602cc0118a6b0032001400182ed0126003c05a83f906be29d43b2807b14de195450f88bd0eee0ef44ff8a6d135622142a7829d00121eec2bf857d0b2a09e412784cd0be609a4519813d0e9e16943eb874b0fce1fac30b83df018617ec23480c6804729dc248827307221c4c1148a6d0a9e15fa001ca6b0126006453c8a75102600145378655143e14841d08a7705da00dc007835f05360e44139804f116a1e1c21b805b063e000c53689ab0ac60bd404a81cd00fa008c02e4095853a17cc2be813c8127136400c4089935222da03dc1cb039a0a940d1402f8ffa213a00eca7307b61584007829f016a0dfc39b8a010ea6195401481a1053a16e40fd84b510c602243df83a10ab201ec5198a3d028e11a41e7801d024e00bc47e88f50d6617ec373815681231464291816880570e8c015408f94e628344038672811b29bc2b088ab064d001600c84d9000901ee01481ff10f101a608a85ae80c3218c45988a1071500be05380bc800b29d4007801914e601ec034848314d629bc1ed8485016a072c0e682a50f16150403080f9010a3a5c2288655006e37d443c8ddf06de331c0bd82651a121a1c00284c50bf2123c0e4851b052e14b4710875903ca3374229802e810b0534239406994e6006405a8a6f0caa00dc0078a6d00d211dc1fc837f011901a604689ab14e6006403d80b514de195401b8a1f00c228041ed856114f2003c1bf829f10e2021443c845b0e6e0be417b848108de1504535857f00520a743798239048e106c2be8469028604240fc80690962027427d815d0d25023600c8a7300f602d4046800f054e023c124842f14de195450f80610afa091c11c80370fea29e41d18a0107b61584535814d085a08841a58469075208b401d830909e204340cf88ab04c61e2c35984b707ca106423781f90fd616740be89710521023e2bf8a6a811b3a5c1b78cc702f629bc0308265091e29cc03d8d090d0e072432a80371bea38842288cdd08a6377c28d82970a5a11b46688577098a17e43ac81e5005f29cc2288ddf1cee) (q (ReplayFast.packedGroup 6 0x29b400286130002001c17689ab0e2229d43eb8a73140229d417682fb038900265358001000e0bdc17c86f304561052003ca6d000a00045358a75001223243c48007014e29ca004ca6d000a184c53a80090ee61c444d587d701b629d2004ca6d000a00044d58a6b04560d8c3b28009082a193c1818a1f05e900261b18765000229b400289ab14d60534003864f0606287c17a40078c2626ac1c48a77002e054453c4005815629b4004800714d608ac30b801b0caa0012004ca6d135600040558a6b0456007c3b980250c3a001c32a80090afa04942ae8a750fae165409e874900520b1c02a40098002001c2298a6d182210f4535803700ce012c6d280cb0d4632340438d090156092466382d90a36120c238801916061c3c38b89ab0456007c3b9802512f6263430e865519ba29d46fa87e905ea002453689ab02e9002671085f51b2210fc4c489851316066c63e8a771cca07741fd88c5050e00c42fc85150eb2141c004843f0b2e01946ef834506c60f5c0118068801337fc385852b0146025474583751cee191400483f70f4e017c2544025800202ac535814d069a001c1158a6d0036007c32a89ab14ea007450f87a70b2a0c0a00fc485009d001e05580010f7629aa000ca7514da00043b9854f0e8a29cc535800114da001c37f803880031954535822b015629b4000861700360b0c002c60f0c2a1dcc53a80830bee093c2dc813d007e1d2430f866b02be1cc42724001800229cc3a28a7480030d8c3b9843f1a12195453689ab1b4a323453a8df50e8a287c2fb8de1182210f4043818b0a4a001453b8e65004a10bc2238e21005625ec63e89851316231401e802b015629ac1158a6d13560d8c53a8005088e38840128a77002a399421f8da5182210f40c58525010e1d146f087730bee37d468486550f42020410f823f00de0c340e981bf01661834663801f00020bac0698765105a0b5c02a86870702206422f802d0c8201040a280eb05ba17b40db82548083287c32a864108d6022c01d88a5044500f6132812505ea16e434382870c8211ac3b288b308fe17ec0fe86a104a6331c73b807b098a00ea016ca6d1356015c07d402b804a0d8c53a800514ee1dcc5368a1f0caa26ac535822b015605341b88429024a0bd42dc80410c82081429487c1032e00b417282bb08fe01dc0f6819f00f2050c083866d027216842c1402586c629d40028e6514ee10fc6d28c11087a062c2928c8d010e1d146f08a1f1bea1dcc684865508a629b44d58a6b045602ac12480370e2e1c3c581801b0c6601740a3814b12f60a1c0f68c7d130a262c3b288c503ba1ccc03e8e210a2a00ac71082490c6629d450f8df50ee6342434f81df0166331c069868708be00ec73b8755113a191401284ba8057337413282f50d0e0c0c3108549104613142fc803b0056172c73b4005943e1dcc32a8a6b015629b4442803d07da001417a863308fe093c3b282788057262c732843f1b4a0a34125819b0b2e37fc0f1809d00561c2c1048e2080831dcc53689ab01f600fa01ec0ab052600f430b87a0807b26ac14982ff071100ee39980ae805f195435a8153015629b42dc8a1f04921bec1bf80d6805b106445a8366805739dc53c8a771cca0a1c015402394ea26ac17687730eca1574011402b8f06142a014c8130891009e0f6871c80471d2425c402180ea053c06480c4803302b402840138caa131c53b8a1b102629b43e6801914d627ec009822b14da268c0508a270bd6124426b8029056e0d7421483fd0046009c28682db0492195c0e6802104d60dac111828f057d00a626b815505a60ff200ec01b0039009e4c4822b088629b44d185eb04de289c05082210042006c32b806c804729b4115814d07fa006c0e740218c2e223200ec1cf0435004e3b888b50011003e53b8211072a009c541843106090036536846b03ba266c04c400985ea17ac4d887550416191413d89390042092a002ca1f00e1000e00e84dd003a00140018a7500260024537829508c100160048a750026000c5378295001e0074153800d1342008c3aa8a1b000a047c05a81610832010432a880f13d625c4026800f003a109c001838f06d21082011ca6f002629dc4ff800914ea0074001800f052a0a9c1af874308fe0d52009c009001e008c53a8a6f0052000c0098009143629b40248a750dc6000c3aa800f04e60074213824100d623dc44280b68053007400483bd001d004e53a801314ee0e8453740138012003c1de801c801329bc0048a731402000c53a8a1b050a0222004ca6b0012003c00e802b005205345398061054229b426b8a6f0ac229d4001837f016a00bc0098a7514e602d400e84d70006137c3dd4013944e17ac01686e3007629d42868a6f0dc6057c04780130cca024201dca77037202340cf86750342282c5038037008a1a6a016ca7514e602d400e84d7001e0a841bf802f0052018410c82f905ee0ec40a4803b140219d2009c003134629cc2b0802d14e900265358a7314ea200400e814d016a29b426b8a6f0026002453680030bd6268c53a861300c617443888099007a0632004c0030bd629d4513875514de29cc2b08a010caa002412081190fdd004e53a8003144e003c00e82a714e602d43aa8a6f0ac22834023888500260e8c04f808504c60c22018cda50d4600c2046c01d03de003a044c19113d5) (ReplayFast.packedGroup 5 0x29bc0018001000a137453684e3135629d440b88190d21001653a800109b2138c50f880e800329d4003800114e6291c38f4001800e02ac0008005113e29b42b1400794ea00140008a6b045602ac536801f0016001c0078655005e00742dc814b006e068411785b5090607a2003c005000229ac5368a73000e0022005c0ab000a29ac115801f14ea29b400580ab000a1eec535400b8caa287c17a8009001629dc006801109060e442b98037093500460558001000a29ac115801f002216d443c401181560014535822b003e1954000810f14da00dc3b98054801f02ac00287bb14d50036522871e801702ac000810f0742002c2d9400994ea001400080ab14da29cc44f8a450012004c23385730b6a19ea004ca75015600040028a73113e0e8453b8655021e287c290836314d608ac00f8a790c7a0e443458019034a0684379802100e600cc0b382cc800f02ac0e1857305fe227c52280a908ce001c53b400594ea003400080ab021e00145398536800b002453a800d14da0014464400d800229ac34580ab14ea043c0048a6d001a00041bf8a6b0d1602ac53a810f0012054c1158a6d00fe010c10f87f3058604ec32b81bf055e185c13b802714e628044f5877f143629e411783250726217c1f483eb0eda07642b8832b01fa13a4080856109dd003632a87450cee287c35a85df005e29cc19f89ff0c4629dc0a3827103da009c2e7812280131dcc0048a74801729b444280f480130004055810f0012291c333400994d600243a28a730156000408786550cee27fc53b801514da287c17a8e6506c627ec19f8de103fa32342298cdd001608ac68484471c4216cc17582ef0de60f8c6fa821d003600440298059198e05bc13286870392005c6c881d70046268c1a086a104ba17ac51e86b3030630442b583150a66091c21e85a718fa208c462832101261454006843d0b4e208c6c88a6d014a0f5c2d78645022a24c409585c70cd900362018dff0eb20274385800d001e14340af40239bea34247328a7714f239dc205828700b600ec19088230b4e304421e401793fe044453b401186c616cc177879e801329d40028a73000202ac0878009148e11ea004c00514e628040558001021e29ac1158a6d06fe087c1868657055e27ac1b682a30ac21af4420883d13561f52002c00114d608ac055836314ea043c0028a770012001453b800114ea29ac14a8a790c7a1a2c0378034801316cc17582ef0de60b0c21a854314f200443cf400794f218f4055830c800b000453a8a6b0156128400287a10102051c448400594d602ac53684a105fe02a2000ca6d000a29d400488c90ee6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808040000a000008010006000000000000000084000000810400080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808040000a000008010006000000000000000084000000810400080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808040000a000008010006000000000000000084000000810400080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 46, 52, 59, 86, 91, 157, 158, 172, 183, 205, 207, 226, 235, 243] 0x808040000a000008010006000000000000000084000000810400080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
