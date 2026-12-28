import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842c821) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13625449883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45582d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c631c61883)) (.fork (leaf 0xea1b434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4748d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d22a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0x1021c437831) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c53867)) (.fork (leaf 0x2022043f879) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1de39c678c7)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf61cc2d853)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x1762bc5588b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbbd702de)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a25449815) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10d1d3)) (.fork (leaf 0x10116f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1322240c809)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d6334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a452825) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac578ab)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xea19422825) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1be27c4d897) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x15e2b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023045c8b1)) (.fork (leaf 0xea1b432863) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61ec39863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x112a23)) (.fork (leaf 0x1101a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xde19c31847) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d639471863)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5702e)) (.fork (leaf 0x1121ab) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xbfd782ee)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d45683d)) (.fork (leaf 0xe619c32863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a626c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635469853)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c45688d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea39462865)) (.fork (leaf 0xf61ac2d83b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19a324628c3)) (.fork (leaf 0xd219422825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14227c4d88f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x20230440841)) (.fork (leaf 0x1622bc568a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19626c45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4d62234)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc558a7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3346284d)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239434865)) (.fork (leaf 0x16e2d459893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678c9)) (.fork (leaf 0x10716d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10914b) (leaf 0x87)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b846))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbdd742e6)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac33863) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba35469895)) (.fork (leaf 0x10a16f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b44682d) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc5b8b3)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8a1)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b454831) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb8d6a236)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19631461883)) (.fork (leaf 0x1ca1d432863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22644a889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722a453889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb0d5a2b2)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62d459893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x73066)) (.fork (leaf 0x17a2b4558a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45288d) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1b434865) (leaf 0x123896))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x132834))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11a804)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3446688d)) (.fork (leaf 0xe21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043e841) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1da3ac668cb)) (leaf 0x1ee2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219c31847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e639c728e3)) (.fork (leaf 0xee19c2b837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbcd722e2)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619431843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235469895)) (.fork (leaf 0x10716f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x19222424809)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc5a8b3)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c457831) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb7d68236)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b432863) (leaf 0x122814))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c678af)) (.fork (leaf 0x1422644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63857)) (.fork (leaf 0xe618c29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee19c1b827)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15229c52889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1101c7)) (.fork (leaf 0xee19c31827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x6d05a)) (.fork (leaf 0x17a2c4568ab) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc0d7a2f2)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x10f1bd)) (.fork (leaf 0xce19431823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e635c69893)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x18620c21803)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622bc568ab)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4b88f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb5d64234)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2023045e8b1)) (.fork (leaf 0x10a163) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda19416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1d239c728e3)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459833) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x4f01e)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d638c658ab)) (.fork (leaf 0x14224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11d88a)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c43786d) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc2f83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da394668c5)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa33462845)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023846c8d1)) (.fork (leaf 0xee1cc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b448831) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21b43282d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb9d6c236)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22844c889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622a452889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15629451883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10218428821) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a625449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a632c61883)) (.fork (leaf 0xda1a432845) (leaf 0x123816))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722c454889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c54869)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb355f2bc)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe61ac31843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043f841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x20238440861)) (.fork (leaf 0x10e1b1) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0xda1942682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126645488))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xbc5712e0)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x10f1d3)) (.fork (leaf 0x10416f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x15222414809)) (.fork (leaf 0x17a2b45282d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021f43d875) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63ac5d8ab)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba15429845) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762b4558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a844))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11b806)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x202304588a1)) (.fork (leaf 0xda19431845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644b889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61ec39853) (leaf 0x131832))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac3184b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1111a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac738e3)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x10d1c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x5a034)) (.fork (leaf 0x1622b4558a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc05792f0)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xce19431843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c698c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x14620c11803)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ca31452865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1be2844f89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5563234)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023045e8b9)) (.fork (leaf 0x103163) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61d439833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21e434865) (leaf 0x129822))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc35867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1de3ac5586b)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11d80a)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd619c31843) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2644b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba35469855)) (.fork (leaf 0x10c16f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21c434867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3a473867)) (.fork (leaf 0x1021fc3783f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ba354668c5)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb215c2a853)) (.fork (leaf 0x1822c456831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b43284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb956b236)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a631461883)) (.fork (leaf 0xca18c22825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722844c889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b232463889)) (.fork (leaf 0xee1bc33827) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2ac5288d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11e88c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c32863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1622b45282d) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d2394628a5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1a432825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4d897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a899)) (.fork (leaf 0xea1cc32855) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22e454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15623c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4561234)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x121812))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c638a7)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1de3ac678cb)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c31827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde1ac33863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344678c9)) (.fork (leaf 0x10216d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x19e27c4780f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xbd5732e4)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619431823) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x10e195) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235469855)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3d86f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3cc5a8b3)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13e26c4781f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c4f85f)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622bc48831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2444788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb8569236)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18e31461883)) (.fork (leaf 0xea19431825) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722644a889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622a453889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc758e3)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2cc51833) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x72064)) (.fork (leaf 0x1622b45582d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224446889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc157b2f4)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac32863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19e3346584b)) (.fork (leaf 0xe21a433865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x102a03) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac568ab)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc39857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c27847)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10ea1b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6565234)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023045e8a1)) (.fork (leaf 0x10c163) (leaf 0xce595242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc31833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x17e2bc5588f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3344684d)) (.fork (leaf 0x1d21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ce33c63847)) (.fork (leaf 0xee1bc33863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e43a839) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5602c)) (.fork (leaf 0x10f1ab) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x16224447889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xbf57723a)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021c437869) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1be35c678c7)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e22c456831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63b47586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xba56d236)) (leaf 0x17e2f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722a452889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb255d2b8)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15629c51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2b45588d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x284249827e87d72bc409784f9033d0fa655587ae87cf0a243ba86870d010f6e353827a879b2bc4352873a87830a2434386d50d010efe1d1839f04fd068e0d18af0877b2bcc46f88e10f261e6c5438a83160a1f541ddc7d307550ee657986870f260ed6402880716090ece46a8ba111b10eae47188dd050105960f1816504710ea644c8a2511a10e9e2e888e3116d0e6e204853c871b0d341a78278871715642ad87b48693037406f827e86730d2c1a48278866b0ce419a827887032bac1ee837f80f602c217ecaf505ae0bf219fcaeb07ba01fc058433d867e0cf413c437d9ef63e2a16dc2db1ba10de616d8dce86cb0b6c6e6436385b6372a1b0c2db1b910a6614c8ce286bf0a64670435d8532337a1adc29919b90d5e14c8cda857f0afc66a4353857e334a1a2c2bf19a10ca615f8cce864f0afc66642c3858632da192c2c319690c8e1618cb286430b0c658431f858632ba168c2d118b50c761688c5886370b4462b431985a23152160c2c118790b1e1638c2c862f0b1c61542c98592307a15ec2c918390abe60782af057a300218ac2af17f90c3e574887086172ba4357430995f22a9c183c86d13590c16576809307f20342180c90915ea0fc41e142fd87a20f1217dcaf10e8a2de43a142f5868a09e2179c6710ce62c1204bc09704f1034e0698aec85d737a44378dea85b737140008dc685a732e434a8cba833f067c57842cb95da034401f80d4858b01ec03a42c399560a2465642bf9992332c098c6ab15e204c43568af8856b32e45978cba8543339467381528533335c1468cd88017317c00582cd05a2324c14c8c4d18b631ac0058c9518e231f214ccc851906310c5938c4480170b4c16d82d118ba0b3462782cb18820b1c61982c505420ad415f82c30532002c7c48f871785002e0058bd085330a645ef42c385862fa215fc2bf17ed0ad615a8c0685430a8460b42c5858a309216dcc5f18dd0b4e6388c80855f0abc5f5828317d90abe1578bee85a331441458c52859b0b041658c3e85830b3416882c1057a0abc6088c1318162ffc6008bfb17de047c5f642d185923082166c2c7185d0b2e16582c9058a308a165c2c718610b2660c800318350b1e613828518510b1615082c118290a8615a82a118090ad615f82b517e90afe16182bf17cd0b0e16182c51f0e3e145e042c580162f3a161c29917b90b0615082bd18050a8615a82a117e50ad615f82b517c90afe15f82c11f0a3e0c5df42c180162f3215fc29917b50af615082af17e10a8615a82a117c50ad615a82bd1f063e045de42bd80162f2a15ac29917b10abe1508be1055e0ad47bf8f7d17710ad60058bc6855f0a645ea42a185420abc7c08f7f17750abe0058bc885432f5c14ccae717a5002e5718bc4801300245b8800a852f00245b7800a852b00245b6800a852300245b5800a851f00245b1800a800f00245a4800a800b001458a8006851b00145898006851700145888006800700145878006800300045868002851300045858002850b0004584800285070004583800285032ba45728b0084ff2b9c5718afe84f72b945748afc84f32b8c5738afa84e3002c570800884df2b5c005426395aa002a127cad30015090e55c800a846f2adc0054235956a002a118ca43001508be520800a845728fc0054227947a002a112c95d0015088e4ac800a84432214003421d9106001a10bc881000d084e43e8006842321e4003420f90ee001a104c8430005081e41f8002840b20f40014203906e000a100c82f001507f6416800a83f720ac00541f98d8e001a0f8c6c5000d07be361800683db1b0400341d78d7e001a0eac6bd000d074e35d8006839f1ae400341cd8d6e001a0e3c6b5000d071633f8002838719f400141bb8cf6000a0d5c63f000d067631e8006832f18ec00341958c6e001a0c9c635000d06463198006831f18c4003418d8c5e001a0c3c62d000d05c6304800282df181c001416d8c06000a0b5c6010005059e2fe800682c717dc003413d8be6001a09dc5f1000d04e62f78006826f172400141358b8e000a099c5c5000504b62e18002824f1704001411f8b7e000a08ec0070b7a001208dc0070b76001208cc0070b720012087c0070b6e0012084c0070b6a0012083c0070b660012082c0030b620002081c0030b5e0002080c0030b5a000207fc0030b56000207ec0030b52000207dc0030b4e000207cc59d001103de290800881eb147400440e7859a0012071c2c9000903861638004818f0b1400240c585820012061c28f000103061468000817f0a2c00040bd85060022053c2810011029613f8008814704f400240a18276001204fc1390009027609a8004813704cc00240998212000204bc1070001021e082800080e70404000407181fe0002037c0a7000901b6052800480d302840024067813e0012032c09d0009018e04d800480c30264002405f812e001202ec0730001016e037800080a701a4002404f80ce0012025c0650009011e031800480870184002404180be001201fc05d000900de02d8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a02143c007050d1ae64c98af68d6f265457b46b5852e2b62357c79315e5199e4c68af681a3034457646638cc62bb2305c2850c1519963338aec8cbb197457646618cca2bb232fc65f15d9167e3308aec864700242cf431b8f7e11a2164c323063632846518c99192e31c457580e51906322463a8c5f05910c6e18d8c7118ea317c16446ad84c20912355caa90efe1622352caf90aca2be409785828d2b34743a68d1e8cff0cac1df83728837106c57b4413882609e206ac0d515d919f6513867b94022e944fc45f18be23032255c4ab1e9d19de2558f4c86370c6c64745d78bae30e22e1c5c3188d195657986130c7918fe39e8af08c7b2bcc3e087968c773cac5148f2c8c7335bc3e28d70838f2bcc3df879b038e1eda31bc75703a20a04002827e8c6b36ac1358da88c6735f46b78b451ae118c671d88e51c7918be04a80910f5d18b61e18af48c5727a453b44fb946e13ec57c45e7825e122202cc0590bce2bb2313ca0f0b5918961d9848916a2121a30fc3ab0b7a0a020d3c1a715e118665438a83160918463088aeb07a602c230bc32b0791185657b8a8f054a1162304c3c916a60f0a303ca2f0afe27e2302c62907d1180e44985cf1165180636a86db04f509ae135882715d917f6125823a8bf707940f182788bf318a432e45f795e21aa42b045f5805e05da2f9c6e90dd609ea242c48515f1160e28185828b970a0c2e543a18dca1b7c13d439d9116283445d42cd95e61e6c5c3879685872bcc545868b0f250b0604c80c304f10afe35087bf0f65034e57680d3164a036215aca0d0b0d0a661d0839d1605002e15a85f305320afc1638cc70586002c62f82c118ce31c463c400b98e20b3463e8c91001632a22f9c2a119e10ad66828d030be60ad467a45f3858e330c1a9835f064b0a8467742c7864a17cc18d8c91058e0b3463f45f3994e0c6c6468c83190a329464c8b2b192d0c6e1638c7b18be0b261578c62858f0abc1608c68855f0c6c2f985f5058e0b242f882ae8beb175c61d45f38b8631222f8c5f115da30242f38c0a8be3302402c8c0a8bdf36dc0038db88bdb37dc0028df88bd738144478e068bd317a45768ebd07f63aea2f4cebb12ae3af22eccf21142e3c8a255c4ab1e9616047a444ab89562bda18ecf6b052e3db2168cf7300123dd2166c2c118da0b442e182cd18990b0618e85d90bae0b022ecc5c31895175e61a8c3700fe2baa175cdeb05d62be415d8de88ba72bcc54586930f25172657884f90b8a0efc2e3c125035a069a2e2caf1036201240d145c39886025462245c19c6a39247258e3b1c7a38bc5ac8e268b7f2a2c3b58a7c8b7b215445d45bb9296252458245b98f821efc1d5429b80020b5414d45b791a2236c2ed85a9050223a458245b591b6235410985db050116a647385a88b672af450989fa8b63288c50589fe85370a6c14945af95e61a4c5798a8b10121e622d6ca01174e27ea2d5c79915e516a647682808b4f283c4ff45a5911628344ff45a395da187432f81970f6916865798a8d0f291676780849b1e05166e57981cf038e1e520b3caf10e7e07340b3828083232bb40c8819d0cbd16662c787d508ad165e3c88af28b272bcc4058798839b2bc42b081cd0e7d163e3eb87db0755163657888210d4615822c5c08b04fd162653a8ba914f90bd61a082f48b0f27ec5c88a028b0b2a9c53a40c7871e031c1ca4583857212022c0ca9715e515fe44a889704f501662f4805915e115f657b840b08b615ee249849504fd15e6212842304f115de26784d7160515d64ab8aec831b2bb4330818d0cb915ce11d8245168e1fe22b8c547081e14f22b7c98f15ed15b678089c11e0515ae2a682a71312116a2b1c1150895158639d8af08abf2bdc24a811508bd156e13281430479154e57c82b1092615462458b33090914ce1468495022a072409f45319ea2159c7a9452f912227ea101c8bf040622da293cb31034914861d588b68a3f11bc53a451d9a4634e228dc61d0f6914665bb866681af035c576451790da28d4219402d805a2baa28ac8210c461e0c23f447b953a11ea289caf103522ccc0d14511935e2e844d9450f84260a02286c6890d01142e79a82911e6d14265a0823a88eb097c23a43a59d120e9474544ff81b22bb2277ca9d154a115a1e3caf5078e2d741e14095812a18ac57644e99cbe39c2273c6cf145e222c4ff44e59d8e0a3c76444dd945e2812263cf55098d134e42d8af689932bd41a183c2894b12947af44c7894a3d72261caa115322c12260c9b115f1079e0f384c115e512ee15384ba89831efc3dc44bd958a2a8440f8adc8977217c57b43c5878a2bd225bc36d16960dba258c2810756222442488b6895f38bc72244ad9e02125c78144ab9e9215347a544a991b62de446c44a791662e8c45844a59eb20a547ad44998d5226b2246c7870f0a09ea23fcaa90d521eba237c90d08dd11f65618adc88f72a9458244798f061e0413d447796be0f1223ac1dd047111ce3678a0488df242c13d41a983522bc2234c7b917321ec2233c19703ae0a02232c73b171a1cf2231c3c315e9115e46f88e1160911464378af8889f0f1c57a444b88ba2d2c22f443391a62e8c468442786560f2a20dc85b1512263a201c48716a21222200c77f15521eba1ffc88b13f90fe614a857087eb0a041d5886311b10fce57b845908c2) (ReplayFast.packedGroup 6 0x2a2c53b484180fe2baa293caf10a4e068a209c54d14ed10462088412907f20d4416807d096d20f60178145005520ee08a817c9073205c3fc4837853a0a4a41ac1ad03620efa419c1290d7920c6210841f04f105d60ba8b3702ed20be0bf882d835a06c413f482b8db228542d648278a8e14f22c0c25f0496050c12245518aa22be22a6c5810a9a2bda412c039036205ea313c6d90c4d208e321860a903b0b8c172827890331dac5794777840e1b123b1c3a51d2d1d2e57580b9164202ca3a4caeb01da1d1603e80b48e873b8c77a43659dae3acc1b247419d1e3a8239fce651cfd1cf67328e788e67390472b472f9c2e38aa2f7ce171c610d6e2f7835a8bd717bc2f5472d9aea3622395cd751b1d1ca62c88d5e8e4f352c6af46b39a9635921abc3571a710a861508d1286c333e468943458542343218cccf91a190bae175874b1d450bae17587491d210bae17587451cf50bae17587431ccd0bae17587411cb10bae175873f1c850bae175873d1c590bae1758319068a0d846ed42eb85d6386218cc6b106321ccc6d046b18d621cbc6c546b18bb21cb46bb45d98b221cac6b045918b221ca46a6459186ae1c9c69d4357864e0d5c692432785420c9c68742c5850a004c19e82c485430c7c1508cfa80eb0a1403d81db00e9142e40382971296287c5498ad887fb2ac4359437d95a21ac213ecacf0ec507ae13e81ea85d30ff417442778b2209da157c2af0eed0c561578c89062a176464f431f855e0c7c1be8c8a8957142c255474d8e9a12aa3aec50b0eb9204e3a6875c90173bfc78848099dfa3c423f8ceff1e1d1fae77e8f0e8fb73b7477747d79dba3bb23e9ceab0b851f3e7438e9c8f973a1474e47c79d0e3a6a3d4ce851d351e9e72f8e728f4b38dc726479f9c7239323cdce371c9d1e6671c8e4e8f2f0d8c711473b8e76388a3cac73b1c490b6e6ca82da8f27365c16d47919ada36023c7cd6b1b011e1e6b68d828f0b35046ab47839a86356218bc3171a611df618b8d2e801734bc0058d188eef322418f42af8eee0abc632477798c231da168cf6305a11da67b082d086bf3d8c7b343539ec23d9a163c2c71a2d0c961638d14862f0b1c0058d1a85930c5c67e42c78ed20c941af835305920b1c6624769862e34023afc31719fd0b467b282d0894b3d5c25244ab9e8e12aa3aecf45095519de7a186768eb73d0433b450b9e3e142a3a6cf1d0a1517c678d85f08bd33c642f845d79e2a175a2e1ceb90b850de675b837889cb3ad427285e91d8113962728ecc8e973a343a4ce770e8b398c3a1ce550e8338fc39fce290e7b0bac70a43639bca0d8a39dcde706c50d766f1835c8c6b37841ae435b9bbe0d6a2f6cddd06b517ae6ec834485d70d842f585ed1bae0bac6f645ed8bda37ea2f5c5eb1c110b6e6d382da8653369419443219b460c822f7cd9f06310d8639983610bde367431a8dac8bdf17bc6dd47339b0e1cbe6b9872d9aba1cae6a487299a6e1c9e69083579a160c9e1508cf6863f327418a42a18bb20a841ab8327197a326c18f42a1854233a22eccc8706fb318463942bd97f60af218ecbf905790b461be82d1063a3dc2168c2d11ef10df61be85d9063a3dba2ecc2d11eed142e2858f330bb23ca2285c50b1e7917c62f88f310bb23c9a2f8c50b1e75175e2eb8f2f0bb23c922ebc50b1e71170e2e185e91d89170e2728ed086f30de42f48ec286f31394767436586ca17a475f436589ca3b2a1b1c36306ca0bac6fa43658bda380a1b1c5eb1c210d761ae836305d637ca1b1c5ed1c010d762f58e0e86b70d6c1ae82eb1be10d762f68dfe86b717ac7064345868a0d6c1758dee86b717b46fe43458bd6382a16dc2db068a18d46da43458bde370a194c379065218d46d943298bde3702190c365064218d46d843218bde36fa18cc363063218d46d743198bde36f218bc31706ba0b246608344862f0a846764315862a0d6c1948321197d0c561508cea857b0c642e185d7062e0af418a85f08d2f1a5c57945bd8d161dd434043fb92ae0fec57645758f7a1f043e187bf050216ec2de43f782a217f21e4c3c907ee15d2085c289081a0444085461595161852286c2890a19158e142809100e911f657b84950ac50a3e147894712c10816142807b066201d2101c20504050026004847c8e4b255c26444bd801212f20f3c1dd03cd09d613582748e472a2c53b46378ea6072464c8c970cde18dc0768aea8e430e545a8839681b32bb4027804101b11c7e034805f07251c76030806d07251c3e1cc8b2507251c2e11d8b3b047d1c26579879b16f61e6209fc28d092a04940d68115027d112e2258af68e0b1cfc578448189022be237dc79715e51be63ca8af28deb001c41a46f38e862bc2368c001108d1b364c88af68d9326d457c4295852a2aea363c005110d1b164d68af88d8726cc57c4595852e165205ac0b515d50f2e1e58af48d830f2457a464185161902185c13106150a4e00082928bff000c2ff46bf851e258222cc45915ed1af6144810a880b0a3c20246bb850a01d2057c0af15d502e605c8aea816302c457540b381662baa05bc0b715d500ae141802a834b069457842cf800a0b3a230c46115ed117622e8af688b7116c57b445f88be2bda241c48315f1122e2458af88913122457c4487890e2be2291c2910a4506860d08af080d7000c03546818512))) (q (ReplayFast.packedGroup 6 0x15bc37c89cf097601fc2a8837506dd218e57986391e7e3514709863115522be42b3899b1cea0a345788d5b1c4e3abc7698d351ca6217449f8553148613e425c8a4115e61efc54e8aa510c61a344ec85ab0b42201c51f897c90c72aa457c8567127e154c1468a37148a2bcc3df8aa915f2159c4cd85e1147a2bcc5548af90ace04c42cd869b0902183c15d8862947b1ee43118971109e181415d88c10e3e1c7451e88b6948b23444f782bb0b2a15442408447030605f2521caf115f2255c2988d991a123c4c4ff8a0d142a3b8467a8167064a0b2418b8d110f0a34b43c78d3f05b6354c3cb8d670f4a35f46c883290c6a387c7198e491cba1e9c51b83b10f521f4c3eb89ab1dd23b6c1bc8ea71d2e3a047378e5b1c8a38bc70d85ed064236346bc8d631a9e34f451c8d269483277c53b4a3f88ae00f44974a3d807a02ea51ccd1d036a347a1d8ce8907623a2a51bc27f105a28c601a8898945b0f4c57a4a2991fe121209ccaf10bee1aa409c4a218ace155c53c4a139a8e353a379caf10d3e1bcc0f787b89417296c4fc4a0795e21a7c3db81ef0de5280652389f907ed27ce017889893e3238c49949ef95522be447f82bb0ace15424f6c3f101ae031c1a446838c021a0a3e8cd6f0fa235c24e9c9d314ed009e57c85050912009c12c88fe8a1b217c286827a92cf1f3c3b187d312cd073e3da81cf0f5d0026515800893cb2be4296855112ee0aec2fd828310c5278e1d584570cd6278630e865e93bb28544fd49db957a29da4eccaf30d1a20142d549d195e21a7c3dc81ef0c7d24fe57b885b141a243a431c27b0c0b213c368421d95562bd448883fb07e20e1c1c28aed0c0a266c31481310f6a2bcc3e0828110c624fc10e826312ca12a457c8481138f141457849678fae3a9c4d589671dd1270e17082dd04f126fe0ec81db04f1185630a8a8d0a9a01c41b489b580b609e24d9c8d5173e235a4d8c5db11a926be1258143047926b647188d50bb62bb42ad428f95e6184c0ca85a1032e07ec2cc8b050b760a3a273ca1509cd26ae57c8ef3095a1fac77c8f0b12a126a66e984bb1ba9269675783e11d6121766e9885d1ba923fe24888fe804f2be451785050902030413c8029004e067a4d1c85b132d268657b8a0d0d1e106a4cec24d04922c0a341c6830d01266e55586290c0a073c3da413982721bca4cac3fb07e20ecc2ed8aec92d71ef44b5497792ee2be24c9c2810c3e21544c8cb731171263e1f8898915da26362dc88bc93130fec1f888d50bca2bb2456c7bf115926160ee8af3051a1efc12587b70b361a842a98980873b216c1ce498395e60a343df868f04961be403f80b50162011c01283bf0bf602fc1b7498180fe25f405a8025008e26024b9ca23145615d2417caf3049602c44be80b300ce1be43498697028620ba0f3c28d03ce1a842cd824b00fe25f405a8973004a011c2a989818bf609fc060871c84c728944248876840308041318b0492ff00d413f497d80fe02c24bdc07f016103b664c8c9701da03cc13f49798d0209ea4b9caf312e525de15b855092eb07b42d5496d92da2bb2291c1bf0a4525ce57b8a0d10b61a3c2b7497184f61a14340496f84f60a0c2fd496d84ca03424b5c7c3160925a67408e9680ef01dc35d41679976045c65c413b821e041c09d816692cf0de476d467182ba08e202ac0551079093e57a83d5078a0b6416a85fa827b238c57685db0cbe235409e86710ce6288c1278b0492cb0eac140886311b5258e1e983c492c31f0437c495f90ae22da4aec60113f5256e51385f692b33be478549579e5614147964951902617a44a3c4a50eb60d4c263876891ff123c581413d95da197c09e88b5141223fa2adc24b0ab5250e471892d15e2092c2ad8aed0bb6197c46a813d0ce619c45118b050b76284445a46f18f820a021fec6ed07fa1bc248ac91515f125061338b0292770b8416e85fa92732bd43608b55078924ce2e88a15125f22d45cd88b6925b177451788d4924f179428b49218f821ed248ec3ab0502215c1ce4915891e13c424449138f8218843da48f990ae23e445b491195ea0f4c360490f8ade07b435b490984722ce411f49038b9a172a47fca1105e523f634f88fb8f7e1eda47bc1f903a61eda479ca0d11e3216c0b1c8b302c622ea477caf7141a21e2476c6e70bf923a612482590479095e1248257047d239e34f81e691a72bb413080d0832b1abc0ca85aa90f32bdc422887483ef0ecc43c41f583ea07dc0cf48cd8ffa220c3fc48c59446281c50141e183c2077c40e48bd8f6e1ed434f861d0755199e34789cf0ccd22c62ab856714e922be55488490b720eac456c6a10f6d22ae0ee858091530254047865c914b0aec49e838e9143288c5048a02913b2bac01a80f30165104e2a38412913305e4596817e912f0a8c1cf83708dc32bc451a85f68dbb1b8436e827a910f0254049865c909b213443086d08a23144457c488591a22354108816691071b5c369827a9103173c2e5487f881a102c13c487d82561af243dc6e3145e27e243ccaf9025e159435288d911aa0aec282848090ef0a041d5886511b521d657b86b70d72215c3478280842f1ae410b856e90e316e41d5886f8d1e1be242fc8510da1212e3fe86d90ff1212630e87c1108f1ee45c587b4837b012c02780b6836f06dc0de83be908b26f44df82809087) (q (ReplayFast.packedGroup 6 0x23e647183ab11be18743da87c10f7e1f0c3de828111f22c124c2c03d0161260e684832515e234ac51c498195e6000c14087c114861be24a1c60d0df11a4657c8863094612841df869090c72be42a8848905620dd4092869184fe01f41b743fd95e62be41b4837110820dd437c85510f82128c1408003077d080657a8a2d0d820f1449c8af7141a07c44bd8af104962aa457c856715ea28b436083f115da24e41fd89af040228bc431420195ea28b41e28af7141a106c34b8af30d26050c18e89af0c721a2c6a2885b0d6e2aa457c8567155639d45528a9d03e21b041f88c8315da3b7c49c8e2707f63abc62f8e9f1ca6361468482010a0a0ff45548af90a0a26bc5798aa5153a283451689390d820fec12786910f4616e44a189728d23050c5548af90ace2bd436083f115da0f1412786910912120425082b70bf6009441743fd9e7e29dc3158f1307fa1e8c2dc813d12e50ff63188d991ab634d451c8cb919ea0b241638d2b1a7e354c6b38d7d1b220ca43be87850f1e0b6c42e86350f2a1e946888d271a7a353c6b18d791b1a0c842f68e211c66392472e87a715f2255c2988ef3057a3b4c70986911c3612242408e2f094612841ba8e4501da3a2472d82af0f5239bc18c87d31d0214743eb8e970e4e3a9c39683790bd63b6c3978ee90e663be473588091cfa25447498f0d1d4a3bdc2728ed91dc90806578814315e62aa457c8567153a2a9457681c314ee079c0be817f05de12e401e89ff125e0eac47088df0b72187432a820108d2198c32f830b02660ff24bdcaa5153a0fc457683fb145e17944c481c3075629dc30e8abd0cbe19ac22b48ef95da230c4f147c9925e1bd61d584570cd61f2437a48638bca066c0cc8a4911a10c7617782f102ed07c657b8a0d145a1b040848119063a07745a08af313422a2c43a88ef14f207e40e981f10ad2092c51e823d15e21b9c17d431d95ee0c745458af2863b2bdc57a8a2d0d820fc45768939078a009c49f8a2f0d3e17944c4898314f229dc5528a9d157a115c3a78a4b0c7d0af618e803d05791a4609881830f7205fc30e803d075624ba0f3caf9035a06c40c181890912120425082bb04fe236c14583aa8387078c0f28a5b103a280a013caf115ea28b436083f115da0f144cd824b130a2aa457c856704960a345788a2d03ce154c4f28aa915f2159c51681c303ce2bd449c8a9d154a1b041f88aed13360fbc1f18e27078a3a7c57885531cea092c1468d5b1da6361457986390f7e009c57987bf142a25ec34689d905e200f452985aa804f26bc0a18a4510c600340078025130222642d081830d22009c2708176948b2bc411e82590aa62be47698d8510c614ac49249e5947e09fc4f28a82930b29e4295852d15e61efc3db859b00fe02c401285fb017e0da44c2893e93cb2bcc4bd87bf0d1a011c37c807f01691d6668e87591a3d259e57c85311cde3a044b349258bf625dc47f84e10b29218e5388e531e7e18ac789892483cf1b045258af083872aa457c856704960a345788a2d078a1b040a181c305de0bc45798a4b12f61efc2a98a3702ee28fc08b8a6e8387218c578824b15ea28b449c8143047a09645548af90ace1b041f88aed133639d414683ef07c6389c1e28ed31d3e394c6c28a510aa6070c5788aa915f2159c2a986c115ea0fc4576899b051a0fbc1f189391c4e0f147698e9f00020b8c05f89771e2623fc52e8f3f14ca28fc2a58a3706d21804420862314da2bca0e1ca45004a0b9452b8a511e262bc45548af90ace154c1258143047a09644cd8e751da6394c6c28af314be1efc4be8f3f0df2079c52e81c30c4623fc4f24a57947e25ec51b4a45953a2a94554824b051a2bc46ad8e531b0a17ec5798f3f0c721efc4fa8f1314ae2912431c24b15ea28b449c8af1028608f45548af90ace1b041fd83c510c60b5c17889ff141a28544538af71132236c0c181891491218e57a8a2d078a1b041f183ef15e2092c5548af90ace24e40a1823d04b2218c57c802505ca27fc5068a1515ee226450b8183031205dc24484470b2a23fa431c3f115da3a7c6c28a8f15522be42b3828d15e21b0457a83f115da0fbc1f183fb12720f1474f82e312ee27fc5068a1515ee154c47f8a17146e165451f852b10c52a3e578824b028608f412c8aa915f2159c14683fb1b0a17ec57987bf10c628f42a98a449507050c51b4a7189c600ec4be8177022e1682537c97d0b4125ee57987bf0d1a25ec37c4a6d8b360c6a532ce7514bf2a745528aa91ab62bcc31c87bf14ad29762958a5b0b2a285c5014a5795e6249450a868d13b216ac37f8a53900e115c497492590ba35141468e130c622bc457c89570a6236646848eaf1a6a33d451b816714720b241d883251a5634444928d3f1a4e3b6c6a98d3d06f2359c6a78ea71afa358c74b8d911af23a041948d8d0c6a0c8470f85ed1c66386c7248e2f1cba391472d8e6e924b3abc318885d1c2636646a28d35064a0c5c3c2878f05b61e5c3d282c91a2234b469f8d531ace35f46c883290c6a387c7198e491cba1e9c3d487d30fb626ac7748ee1141a2bcc42d868f0b4225f401e8925094d27d64fa8a7694a32bc4525c93f15522be42b38af30f7e28f2524c2bb0901291651f827f146e1a3437c8a4380fe290605a8047016128fe03e83a3096d28f6579811902122bdc506868f10ea) (ReplayFast.packedGroup 6 0x139476d8ed90fb63bac3f58ef91e1617a43a684a506a61da426386770bae3c1c77b8ee706ca1d0439e8e75135a08721becaf9095a255c2988ef31d5e3b4c7308a3f074a26a4736830b0f5217b4740851d0fa6386c74b87271c5e3a9c3968e4506f217ac72d8edb0e5e39a43ed87331cfa1fac39e8e930e823a941b284e51db23bac7738ef91dee3c2c783875d0be2251a18acc7106290c2e57c8d1d1a3e060c0c481c10af61222100caa515e61a4c42d897d0402265c1d386f911ba27142ba41e78aa62bcc3498af907e22bb41fd81e7061600f401a831d147e15ec1fe827e86170df4579869312fa0c2c18e437d86fa2bcc349844d0dee1c040ca86f50b69113638089970d5e2144308860086fb169c25c818100e21154229881d00b60da2185c7190ba5009e0138143047909c65798af5145a1b041f88aed07de0f8c09e8939078a26bc0a1802704c62be41388a2b0a0a0c2c57c8505145609640a183fb153a159c226803d004a00d443188ef0f2a262c45b430b94f22a042968abd089a00f4012803513c6228c2fd427195e6098c0a183f115da0fec1388af304c62be40a183f115da0fec55281c3153a25ec2b38a770aa62af4257898b0d2e1a2c315803d116e0eac2dc845705161874335882d08d2197c0be830b0bc213541be89ff0dde1bb2138ca7900122a044c781e303ca14b455e881d13fe09c44c5869711f200f4315427195e612bc13887c30b261edc40681c50ccd228e51f857b12ed218e57c8297157a23fc53b882f92ee17ea3cacaf90a0a0fec477831d116e28fc15386918af6218a226c8990c56060c22684888ccf0df4185462b913205dc0c18189088a1222257c55315f2050c57983fb03ce226401e8035063a28fc2bd8a8307fb154409f83750f8a12dc42086f8863b24bc1d588e1051d079e2a9883f03ce268a013caf5145a1b041f88aed12720fec01388fd145e17940cd81991552234457c82bb0ace120209ec24b027a2bdc51683c50e1608ec57884cb0dce28bc2d242af855e2bb2175ca8b15e50abe30e865f0cde02ca100caf315da25f42d087c10f460a042ed81f18cbe19d4059413d95ea28b457b83c5141a04f45a081d903b620740f8814315e228bc52141f1847a092a09ecaf7027a2a2c579413d83e22bd451686c107e22bb449c83c51d3e394c333824b04022bd451686c1078a24e457b8a0d03e225ec57882af15522be42b38af7141a0fc41fd8af30d26085c35c856f097621441fe852b14ee260434884f90a0a2bcc5528a9d15da27fc300813d05e2228c30889610b6904f65798aed0c4604f414087c112850abe57a8a2d0d820f1449c8af7141a07c44bd8d0915e228e400589af028633d46cc820113520e947308aa915f2255c2b38531155639d47798d5b0c620fc476f8e2707f63abc7698d351d3e394c6c28af31a8a18e43c2878f05b60abc34b8cb9063a0c941648e131a5634443cb8d3f1a4e1e946a98d3d09d2359c6a787a91afa358c3e98d911af21f5c1948d8d0c6a0c8470f85ed1c66386c7248e2f1cba39147368e5b1d0239a474b8e7d1d4e3a4c1bc8ea51db613947748ed91df23b944048ef71e1a12bc7098af70d2e32e45558e7515523bcc57c8d5b0c62320c76f82bd18be36140f181e5103a3c4c2f4874d094a0d4c3b484c70cee175c7838f091e023c0c3a184a309420d940768c7105d512be79f89510eba3c4c252862b09720d4c0be876903ce131c781875b1e0e17c2157cd851b32356c57986391472002c69a8d450f0a1e3c16d8af5135e33d44d483a51cc22aa457c8567155639d47798af7141a24e431886c107e2320c76f8e27078a3abc15e8c5f1da63a7c7298cbb042e1ae42b78325059212ec6958d111a7e349c6a98d3d1ace353c6be8d631b2235e41948d8d0c6a0c843ca85ed0f4a38842748e330f5239243e98e5d0fae39b47408e971d4e0de476d8ee91df220241fe852b105e3c2c7868f011dee128c2508ee501da3b6415784e506323a9428e8e930e4e39f43968e690bd6396c70e84ae905f3cfc57c89570a6220bc3158f1312a120be0a18af912ae159c29883fb0386079c79f89511e2613e425c817902fa00d4038881d00b60dbc1ba83bf024a1202333ca791502078c0f2852b0a5a093c55e8af3103a3c4c4c7826304962bc457983fb00122bdc5068e271b0a261c579800915ee283442d841b13c61adc34b8693007a199c5128849115e16d2333c9af028605fc0c4818315ee216c5798a0d15f2079c244882f15ee16e43db87b5026218742448667075520be51189cb09420e742dd87bd105d261e4f28693135e050c73086311352384c6cc8d5b15e618e46a28d351a122bc451c800b0f0a1e3c16d87970f4a13a467a83a51ea63b7c57b8eaf1da62be4779895713ca1a5c65c8983059234fc6888d531a4e359c69e8d7d1a9e36446b183291af218d46c68e1f064238cc2f68e491c3639747178e6d1c8a1f1c72d87d31cd21f5c7418e971d4e0de476d8ee91df2202451e83a51dbe2bdc75784bb130e0dc4781837b1e1639d42f48e7d0e9a3a4c2528ea506a613943b48ed9098e3b9433b8ef71e0e175a51ec6b711f200f40bf8183031220d4244836d094228f2521c6e713fd098e1f88aed07f6098c4578994947b01f441648f991f222da4f2c2170d7215bc25d83fc931f28bc4c749e3925e)))) (q (q (ReplayFast.packedGroup 6 0x359c6be8d9106521cec3d281e71dc204f4013826315f2255c29883fb078a3abc7698e9f1ca62aac54e8e7504e239841d289a909d21ea431a87d31c3e1f5c7198e491cba39b47408e971d4e0de476d8ee907fa29dc22681e303ca20742d686fc838729e415381e303ca14ac296881d1e260c2c5798271125e1f0c0e1430b9cc228fc1d289a909d218d470f8e331c92397473687c70fa61f5c3f5830b0ba2087473a8e811d2e3a9c1bc8edb1dd23be478585e90e9a12941a98769098e19dc18e85d686172bcc1538af907f622dc25d837106d20dd442085510902066c2bd81310f82000c3d782810962188c10788d90bc20c2a18ecf071dee3b9476c84e51d4a3a4c73e8e691cb639147178e1b0bda0c846c68d791ac6353c69e8d2714710c2e1e0827a851f39a473e8e9284e32bcc13885d1038616e44b94271945624bc1388abd11dd070e01e897d03372bcc37c8b830df505ce5798af5145a1b041f88939004e098c57c8aed07de0f8c09e83fb078a0c74579816715ea28b436081e71272009c1318af9027a0fec5528a9d0ace066c01e8173125e09c41d588e1157a19545c1828e82e7154c57c8a3f006a05cc185419b95ea28b41e281c31e7e24e40a1823d027a1b04579802704c62be42b38553155639d46c28d991ab618e46a28d3502ce0b4c15e83f11906317c18a875f058e0c5c3c2878f05b6079c77089570c62384c5768e2707f63abc7698e9f1ca628e46958d3f1aa6359c6be8d9106521cec3d2897b14ee342455e8d111a4e34f46a78d631af23634190835d1c3e38cc7248e5d0f4e0d6c54e8aa512fa066a1adc37d135217b470d8e2f1c8a396c4b38f13097211f40768c7106890c7653c81e303ca14ac296881d13fe054c47482a711b60aec2a888ff0b2a1382185c47d04fd09c6579892f0a160eac22b88050ca9066e0cd87150e261c1c3e4419b8d5e1c6418e416783ce2bd451686c112722bcc013826315f218e46a286311c26356c1f88c8307de0f8c6cc813d1c4e0f1415e8c5f1a6a3a7c7298d8519ea059c4d7814314720b2418a82590efa0b1c1b087851a56349c3c78d3f1a7a0b6c6a98d4f1ace358c6be8d791b22363419483210e760d743d28e1f1c66392472e87a7033628bc2828d0906321474393872d06b6386c7178e451cb609c47378af90a0a28ac12c81431dc2255c29883fb1d5e3b4c5558a9d0ace39d474087cf0ec61f4c75387d706f23b6c77483fd095e00f4012803510c629dc47787950a5617ec4978117017e28fc2be427194f214ac29684af004a24920cdce5315ea28b449c86311c4e384c6c28d991ab62bcc31c8d451a6a04f40b38a390efa1e143c782db19ea0b241638d2b1a7e354c6b38d7d1b220ca439d87a5057a1b041f88c8318be0c541b08d271a7a353c6b18d791b1a0c841ae8e1f1c66392472e87a7028626bc0f38ee1004e098c57683fb06160af457a86c107e2320c62f8167062a26bc57c89391c4e0fec1e28e9f1556159c73a85530402066c0e18f3e8337050c44c8035007a154c3188e131b0a36646ad8af30c72351469a816714721df43c2878f05b633d416482c71a5634fc6a98d671afa3644194873b0f4a0d846938d3d1a9e358c6bc8d8d06420d7470f8e331c9239743d38af912ae3abc769819b15e618c4709885d125e17b41d585b91c36184c37c8e2f022e39140be8e5b09aa09c20cdca3f06fa2a0c2bd8319024a34240cd8488861729e44c7852d1a12154c18c82010616226401e82a7125d12be57c88990306122447f84e102ee11562238594854f0eac2dc851a84e33c4c4b3420195f2060c0c4882d09020a2c15d83ab11b5079e57a8a2d0d8224e4579802704c62be41f88aed027a09c40f38a2b0a0a0a9c57a8a2d1272079c5158af304e21a4c360802704c60fc409e83fb153a113442d8201007a0c744a584a6854f29e4540852d157a279c22a885b147e2bcc3498af910ae0a9c4c0869088ab1a4c57c88f9132e173c5b4855109120aec098850d0c461eba226caab1cea2be457a89390c62389c7098d851b32356c57986391a8a34d416982bd0d820fc46418c5f062a1d7c16383170f0a1e3c16d8a2f130634fc6a98d671afa3644194873b0f4a342468885311d5e3b4c74f8e531cc20e944d484e90f5218d43e98e1f1c66392472e8e6d1d023a5c75383791db61f6c7578e9f155639d47308e5315ea24e43188e271c26361457986391ab6351469a82d3145e260c69f8d531ace35f46c88329135218d470f8e331c9239747368e811d2e3a9c1bc8edb15f2255c1e28a391a4e34f46a78d631af2363419085ed1c3638bc7228e5b1cd239f47498ea509ca3b6477583fd14ee104c0f181e5103a16b438187010b561abc2dc807f116e0a9c1b443fd93d2296c7898f3f1355079e579827115ea28b43608939004e098c09e83fb078a0ff457a8a2d0d822bcc1388939004e098c57c813d078a2a940e18a9d0ace050c53b823d157a079a1feca7900122a040f181e50a5a2af440e89ff02a608f40a98af30d26079c38087c30b550c2e57a8a2d078a078c0f2881d1e2614b409e8af9095a255c2988ef30c7224e43188e131ab6389c36083fb1d5e3b4c69a8e9f1ca636147308a3f074a26a4736830b0bda1f1c28e8e1b0fa61c9c717872d1c8a17ac72d872f1cd21ccc741873f1d2e3a4c7538ea506f2) (q (ReplayFast.packedGroup 6 0x70627d88d48327156429e4083810601da09ec167027a066a0b9c25f0ce105a60fc87b68017002c125413d831e065c32f402786ee0dd42a8400b95ea28b436083fb001608fc49c813d0e162bc447683c5145e009c1308aed0bca22141f188d511a203e411d814b047e09843858af115da17940b3819111da132c51789ff04561c142b08257142e00a45068a1111be05a4500854d00122bcc30c85990cd607f4320809500ea09e405f8459022e0ef20b4c20102d229e42ae882682d304c42b489a715f20aec51441678326061c32f402795e228bc1fd83f115da179446888850ac217dc14585a3055e04c457c82bb0ace121401a857a801704f457a8a2d12721b041fd83c507e20f8c1f78aed001607745a081d903b608f440e8029137e000405f80c1135e2bc451789890bca1b9c27389ff11c6237447088d1110a158438281cd142e2834013854d08b205a4157402782620a2c53c893d0ad2269c100848515f20c3c2bd88ff10e6072c003827d0ec1002e57a8a2d12721b041f88aed00162bc42f28a2f1312009c09e83fb11c2237c0b38a8d15e5059e51f854d112e059c578828d0d3e073413f863f0dce1b3c3a98a3082cf0eac2d1861d154a197c335861915e5021e31183a08017009c57a8a2d0d820fbc09e83c500160b6416a8af30a9a2a34152830b0c2a0da41b884db00b60a6413c8259010e08f2005c0271ab62bd451686c107e2320c6cc813d1272389c1e28eaf057a317c7698d351ca6384c3188167145e289457c8ef30a62255c2568505063a05cc0058027151a2bca005ce61147e0e944d4854d112e09fc001821d1cea07040054173944a2be4282831d02e62a345794173828628fc2a6817282cf009c57a8a2d0d82366409e83c5028608f412c816715ea28b449c8027028608f412c8f2d0d82366409e83c51d5e0af462f8ed31ca6070c50a81e706b5070e146814303862bca0b3c167142a079c0f78027151a2bca0f7ce61074a26a40f7416795ea24e40a1823d04b21b041e28af302860fc45768a8b0a9a098c0e1816715f2125408a855f113215ac50b803d03ce0df2005cd0900163a7c57a8d8515e63514545863905a61e14770831513061e3c3af8d3f05b634446a987971a4e359c3d28d3d1afa13a46a78d910f52358c19487d31af218d43eb8d8d1c3e1fac1908e330bda392470d8e5d1c5e39b47228e811cb63a5c0f843fd9dee3c1a0e0cd1d0382347a18ecaf9024a125420141ef9ea63cb457a8a2d127218c47098d5b0d820fc46418aed027a389c1fd83c51d5e0af462f8ed31a6a3a7c7298d8515e63514545863904c60b4c153898f1dc22be4779831511aa34244c184ad0ebe176c1928d111a7e087418b87831aa639d43c78d6705b635f43cb8d910f4a0ca427486350f52387c3e98e330fae39243f58e5d1cda3a0474b8ea706f23b6c7748ef91e160c740f7437d854e22da1aecd6f0f9a35c21adcf530eb22bd41f88aed133639d43188e131ab6320c7138d351d3e36145798d45151618e44c78a8d115a0b4c7708d091cc22be477983150efa260c1d289a9095a1d7c3c28d3f1a221e3c6a98d2705b6359c69e87971afa353c3d28d911ac613a41948d790f5218d46c687d31c3e0c843eb8e330bda1fac7248e1b1cba38bc7368e451d02396c3b181f19cd23a9c73e83791d263b6c7528ee909ca3be476c8f0b1dca3bdc78381ef8be212ac25283530ed2131c3ad86771e7e175c0f181e5103a3c4a0f3c3ef07c6291c5548a0315f213e425c82e305ca159c579854d151a165447f81f0838715345468a3f02e7225c51b41678a9a2a3444b883e804f2bd451686c107e22bb409e893907f60f140138af1145e26242f288d115da2bc42f28a2f07f6238446f816715e21a7c0e689d10c7e1b9c36786df0dca188c3a9874f03de09ec44c87b70002009423d85fb13b5059e1d5828b0b461874554865f15f2065c3378567057611a40598131090a15ec01a40bb83122262013c167049e29e45548af90ace2bd451683c515e60b5416c86c107e20fbc1f1813d12720fec17782f1004e05cc1ad8a230a0a02ec54e8aa515e625f40cd87c10f7a1e8c2dd81c305022154494894503ce11ea05dca3f03e215ec10080ba86b705cc0a1823d04b20d6c03f80b086b72bcc0cd85b911b627bc2a585948617137c100427195e61f04309819a817723fc12c80ef047a02ec0ab89b48403152c2ca41f18aa212241ba8073136a12da0f3cabd0a15070e57685db03e105ce5548af90ace26bc0a1825902e61414257416795e62bd40b38a15135e09640a1813d142e28b436083f115da0fbc1f183fb12720f14013826315f2070c4e985050a5614b42578595004a23fc41741c395f209640b98a79054e14ac29688db0b2a0aec47f855082e72be412c81430ace154c100817d022a2a0c14583ab11b60aec4f784550aa1059e57a8a2d127218c47098d5b0d820fc46418aed1b3204f471383fb078a3abc15e8c5f1da634d474f8e531b0a2bcc6a28639004e098c57c8ef30a62255c25681e71dc2059c16983150ebe0b1c18b87850f1e0b6c0b98a2f0a0a34244c18d111a7e354c6b38d7d1b220ca439d87a503862bd451689390c62389c7098d851b32356c57986391a8a34d40b382d3057a1b041f88c8318be0c543af82c7062e1e143c782db02e628bc4c18d3f1aa6) (ReplayFast.packedGroup 6 0x1d163a28aea94f309ac130877c94e30fec3604a6f951a29ea536c77314ed2996149827894bf3a9c1bc4a5d8bca158252bcaf1102a2212529c901151a1dac27d4a518d46292e3458680832707740c949a3951a1dac4d140f195e603c435745978b2e2bda28dc10101fa1d9c28d4a4995da035458d80d68ddf1bbc3eb450d828a1432523c3271242147451c8d0691f73a4c272c8fb1d4a1392522c8170ff11f26010801f01da2baa376caf71dbe3b9477d880b1026129437684c70eb61f242f44a438dc22be251ec8530da11d0671d8b591c790d963a083649463179446a4a2d8dd227e2514c88b142e280a1d4c86d075128060bf8b1902f927f63da8b890f650c1e512830693df052c0a78278816f02dc57549e7874227e22cbc693141e15ba078cb950b2d03ae47f80eb01e215ea4f2cd5b0c72358c6bc448795f213e42438b5113590c7e5758c71063d171e2e38af093c700d40d8818093b72bdc54586b693a72bcc3df819a8c6735fc3198d5b1ac51f46197855d0ae10d761ae87d10501274624f8b028fb335bc3ec8d70939f092c0bc49cd811e1aea175ca8d05d5272e3ee8ee893831ffc50d86b4936b2be427c8480935b2be427c8488935712844e08af8934f0a8c1b5487d82b221f24d2c77f13472aac540499b872a2d341c9436b86e22c841b54993854609fa175c993054a0bac57b499387ba0dc24c8c8170f5d260e4c18af6931f024c1ca407f80fe2baa4c5c66d000609fa4c3c773151a2a024c1c6cd170a1ada4c0c77f15522a024bdc12b090125ce54686ae90d721ac368497195162a024b3caf1034a2c6c0d34963942a2812184ca350611153e57b827b0a9d258613587b6814b029414c46978d2e2bca023c04f008e05ea089caf3022604443578a8b15ed257e08b817a90031ff440081788d2f1dcc2e941218242053435e4117822e1a5c57b495b924601fc1b642cb83a20b2c063827e92af18c472245698ab215a453e495195ea0f4c19d8938928f2aa453a41d195da037404480d480cf02c403380b28393347468f81c903a209fa04fc177013e05e24a2caed0b3e2df4330494382621aa4242493d81ce09fa440c14f02ed0c7e18a831f0aea320a36bcaf5066a142a348c6450dae1784440463b95e228d41e6830b08650d9e1b38b5b06d10d5e5788125035a06921a2c4bb0ec21b4215ec63b1a0e2bac15e8c71068a2bc428e869106ad0b2631d8d0915e233d451c82c91a22349a234c46913551f4e23489508ddf1bbc3e943659daa1bbc1b245d788d2175a272c6ef09c91d7e31d875e8bd726a42f545ed935217b231ac9a90c691e5e4d48796864b18ec19246f58c760b22150c6f50c760a82163c63b058d1ca631d86f50e51176631d86f50bb1249637a863b06891ac631d86f50d61248631d86f506ad0c9e31d86f5064d0c7e31d86f5063d0c5631d86f50629164631d86f50b223592409c469102512ae23484aa8ebb11a43ae45f188d217c22f4c4690bd11f6e76a87da8faf3b543eb43798dde0de22e1c6ef1d5a170a47dced51db11f7676a8eda809705dc025817c8fb31f743ec828091f30fb423148ef95f20a04422886509811146125815102ed0aee15d8450816f02dc58b80b4915f21a430248a3920a241c13d40e181c209fa439c32b077e12da437c5e5146a2342431c2d505b209e242ec77f155629d230bcaf507a6185a420c14b0bf920ee55486a90f6d20be564887a901b0f4c25b46098c122bd2147ce61074a0a3a3e6c8450d71090612f82408f933c2c786856d1de63bda3cacf010cda3c0a3c2caf104be04bc0d3442795ea0f4c2134783894a1d6c26386ec8efb1ec45ca87ae8edb17cc4fc47619112223413d47598eda2bca3a6ca1512b91cee3e0861d0f651c7644589fe8e2b27042518af888ef2bd416b83d5089f11dc227471387da0cac1c74707941a280a37bc7fd15e50c5e31d877d062e341c51c4317864a0c5a31dccb90c7632e465d81168c772bdc34b8cba88d318ec57c8f2d12ae11a237ac2bd15d51bbe4d28aea8ddb3da416846e584ca26ba34cc15109ee1332348c69519e919c60a7850c82df05c40b7865c8b07160c57c466d939e2734140418795e61f040c3819a8a0b141427c89fc8c7b2bcc3e0863d030f061c3da466b835a20ea1edcaed0c3a168c3d785e107b5199e51f889704fd18ae46b81cd0755185638f871d0171184604a86290725166e5548a808b27141427c8a028afb0ac41cf870e8aeb32640728c9685a70b4c361456b95ee1a3c2a7c8510add14c64ad8af08a3709ec35383c08a1b00bc015450b92c62bd208fc127023e197227dcaab14f1137e30e892089b72bc451785e507422212016c02d008a00aa258c3ed07f60eac4ca8876895f13e4266416995f22aa451286a102d21b0a0f3caf7127e283447981e680132a94004447387da28bc4c44469945e2bc2232caf30f7e21ba22acaf30f7e1a3c2d5444d942a11ca1deca2f0bca23421bec27b07421a644b84033806600aa1adcaf30b3623ea187c46515e10c2e434827a810b021403b42d384261b12157c54f0a7e14f213ec66d0cd62c12131c24b02a208f212bcaf505be08fe1f6862c845717742ed8af104ca2bb210ec3ab12be0a020fec48109120ac4051827e83e30eac4c941ef89aa2bda0f3c3ab0502215c45d41cb955222b20e1c9911175))) (q (q (ReplayFast.packedGroup 6 0x2dee6b787c51ae1258e445896296e71a8c340492d97162dca09dcaf1027624b2175c2eb15f11b7e36f86a3149506fe3f589cb037d2de62f88782875b0ec413f8e89075a3a2a5baca0d111628125b9c10f023614420dfcef91dca3c2c77b81bf0f051f3657b810902321a3c3e64b7184262daa3a9c7530eae0a02288caf9108a1b2428888650d420a02175caad05d52dbe19582fc8cc7198c1404b6d822e05f253fca7f15f12b8e1d58ae296d7235c5bb88da848f091c5abc259047915b657c8ef11dee15b23adc75b098d2cbe29f854316052ca65ab8af4958b0d0c12b4a479652317c52346ed965e1bb2234cb2f08d10af662f8b2905791f4e59787d28e672b1439947a7958a1e9a274cac509d10a8662f82a08e53317c59487288bb3317c59485d88d63317c59486b09243317c5948920864f317c193431598be0c5228ecb290a3916465948c5f0b210c5e59483171a823562252cb2f0949131e59784c696d32b1472d4b67965234fa5b1cb291a792d865628e5c89bb1b8c5068ac9111613725afc5f31409198e432887716ee235a28cc5190cc52d761d589b296b7254c2f088d08b332be4556886d0d910eee2cc83bb08ad1bc63df86f08d7b044435e4a7f955a29fa5acc95307792d5e1f884c88f072cbc3ae878296ab26fc2c04b5193560a2c33646cd822e1b325a7ca0f0db227ea5a6ca1702f12d265458af2968f1a2c47c49258bca063444249039652317c492851d14711c1657885e5145e1c122eac5d512052d16393872b8e560c8259dc03b16752d0e50b89fa96832a2c5364b3f80b2067a59dc1111673138c0bb4b35941a27ea599c76510952cc601f804f0a25028e05180a102fd1d063a08e26965f2cbc57c8f51155e3d4a597cf510ace3d4a319cd690c6506e65648a7c836f06dc0dc829896571b7440d87f892eb07e44ba46af8dce052457844678d5e119c37d4833822220ca594cd330eb234d2593caf507aa0f12592c04f04fd1cb64e58ef88cfb1b8c33e43318e5a17aa03ac091066201d21cbc39716520e62591c26102a2092c1224b2198be2bb46428575064d0c7e62f831e95b735446b18ada963b271c719489395ea0f4c36048919122224c13d4b1b84f202441c74b1995ee283435b4b15944e27fa4bdcaf910620ae44bd4b138dd21a020aac155029a0e32440c02f11012c46546876b1441035e02c80d6961f00f401d88b887e72bdc13f82a307e5264e57580df15d10b3e4c983bf059e09fa586c3a301121c82167c57b059d2c2e1fd88d48fb339242e08e3b1c7a23d470d88eb0fb20c846bc8d8c9613019457f4b078a7608ea1c8c391071d2c0623e87dc87232d6c1c84aff8af6250a3eec3bf0afa0e54044827e8f270da4034837086431f7419045eb8fba17aa194c7dd06511de63ee879285b71f7416d429f84fe0efc14f836e89ef2bdc13c811109ed182e2b2808b072513de57b887f0af6112a154c07f0c161de457941c189ee0702149c2a905252bf651783a114092bee5128a02813b0e541c983fb0576236a04dc09d013605f2028c25f047100ae028802a95df15042a28aa295d32bac01a874a93cf28bc4f34ae79566085c0fc828080cb0e64032838e95cb155c2b38a7c95c70ecc115887695c304140808af10bca2a4a509cd7d0c6618e45094961847a14244b04adf8756187c2e8892e935726ac38a827e940f1bcc5bf8a0695bb2bc42f2881b039923d671d88f51c792b6e6bd8d450e4d262e38a898a8adb3c1c784856d1dc21d0a4c5c9ab13152b6612a86ae8d9703f408086cb0d121a8c4bc4ad782620f023bac7750ef209ea56ac6a70d01166e3b5859a95a704c435186a715e22be4281848095a328ec53a4acf8a9a151c53e43eb95e2097c0ae83ea959b024c1f8838e8fbb366c12a8d98858f1f741638acb1a210b1e1638d2a9597347468f8d09167e341a562ce53147639424d1c9a31577289457c4ab995e62a2c3574ab7866e142a55ac66f0cea0a02292c54d0a4a29f21bfcaeb06fe09e2155c2ab052502be03e80af00da0dba559caf70d9a2e7435c4ab18c86191413d4aa3836606bc5814aa194062e3c4fc471b82ba09122c1caf90b06140c15c8b6509051c5e38b871b0d5d2a6e67a83611a4e34a451c8d0706312a6612585098a1208f254bcaa90ed622b437887b695272bc41d0856093532bc42f289a895231f043df84b0951f09ac12f87b494ff2be43548a270d8928ee1a38af493532bc441085f6837f3c1c2f841b9837206fc1df495d95121f6a3c8ca0f12b90a5654882948f0f1e443c38d6f1ae2359c5a28d5a91f32bdc545856e90e32bcc54581948fb729dc5cc8a7e86832bd41a088f88faf21c457945c38b861f6a2f6c5c30fad0c8619085ec864b0c9469547dd858e34b23edc7dd0fb518d63ee8eea86c718d44d483631c49274631a8e20938f18d470f43799d520de24d1ca3b138d095612a8aea83fb07f457c4995820a0d123e6c7cd15ed0c1e48089a285d70c1c57c41218a9a0baa086c10d024122be44488ae9313224430248ed87da2622452c3ed1329208e37188ec8ee3159c452460f8ee2183c411483788160adc41b45e795f215642f342c5801a0b1228dc1050a351436028850c8b3b3c04781859d13a121f620e887c8537102c1a082b705351b4e3b786870da61a021b0c75f06c129ee13588170479) (ReplayFast.packedGroup 6 0x2b623bbc85b1165021e4108af90d521ddc043483b849e17f2043c0870f5d1cbe0f2890888ff389c318872e85a7222c60c413995f22aa457886a908fe20ec09c818f05a52a5e57886a902722a5a1f2caf5079e0f943604c3f9262306261ec3cf11fd30ee1d588ec98730c8461bcd4f13c930d65918278939b0bd44e646c387e21b02169c6c305a623dc14040f79ab603da619c08f0e4130c633786408c6f18743dc435f95da320c31b42d186be0b42617c5fb17d530760e58c1c985b0b8c6144c2b8bf61c6a2eec3ab0bb91a7e40a87650d3d263e1a1898e985317ec2fe4c278c461972493c953124d309631c872a98470eac331498f87e2263a610c1e503c6207260fc9cd103930764248877875621dc2ed83b2943328644dc86b68ac32bc440d85609837054454c4b7f93a238ca2eec5dd11ad1a7e34f87bf16fd17de2fb8af098330eac4b285dd1365305e36e8978931f15744c74c158bf6092c122492d8eca1bc438446b38d662fca2fbc6dd04f6178c40a85f68ed31d94378879c86a70d4c3b4410f95f224b40874b7f8f722dfc47e4c1193ca0c823a8cc99156a325a3a7c74f0ea22c1208fcaed0c52254c08f85ca97d7092c0a18bea981f0c5418c4bf59c660d3e7248b6284770d341a7823a8483050c1204ba58bf609123a1caed156a1bc42ed865e8baf1bc437c40f795e6351431c80f689573b9c77b8f0d0bd212ac1af82d1174a175c7838f09095a3b7c3a14bed9c261e025b0ce831d2d25ee024857a92770aec2a847818bde18c45de44c79e0e131a376cf0113163c0a358c6350dda3be42568f0b10161ac2264caf507da13223bcc013001e25ea057c0af15d51dbe57a893a8b1f1dbc2c746cb820a1e0436543638ef20d8a16dc2db06c51e5e3bc8796894b0b6c3cb435f894a0d7a1a9c4a506a51e9e5b087a696cf2d847374b6396c239b2192c32516cd0b1e1638b668653364c1944aaf9a522d8a2b3c567155e2be25c6cbed15e9266e0cd8b8c813b266c04e437d8eea0df241cc75910712f666088af4973b303c57a4ab7956e2bd25b7cbd915e92c8e5ce8aec932b2dbc57a4733944a1cca4c4c1dd16451d9e55b8af489a7136450b84d509a6129a081c10313290d16081810506891b7e203814709aa12ba173c88f05cd07a63ac81e8882f2fd457a41df882e077a348c7670dbd100e2018af8883b2234348410d883a043241bc90513110cb61968836982706341d54c11866e224a4c8c6a713212f7e64c8c9717be03b2607c33707a624e24c8c6291321303657c86a705d5302e0a2814104f12fee556881517f530263b287f8980f2bd41a18bd8980b35e439547d58faa0a025c1caf7141a216c2b7486d90da2e0a4acc7eb12b1300e28e86b28bbf09840ee89088ac3177c2b04c0193963b9477c8ef71e163c1c5ffc5e9098d2ff637887b297f71aa43be4bf997f227e2220c441088e05ee0be8b1702f50b261648b6295372a6c5b14bf9941a1ba44488a0297ef2bac01d824b01652fd61a18ba6967710245f2414b8496052c59d4bf38c7235e20d5c1ab12510f4657a832b07a20f2a5f8c24b02862fbe2a98a36979709e4019c86300652f163d48e8117892ee657888211795032e1f880cb071d18de28e86371a3d19de64c8c97177203b2263c4ab0bae129433b835f098e0b425eac3e31605116e22d8af6965b05e44af8bd488b71184596845a97db270c5da4be989c2150c5f44beb84ca09125f4c3d704a61652419c141106522e6311860e90ab215446e88b897cf1ba42f988910c092f965648a6c97c72124456828092770fb449d84c884332df415f40bb8286086405d4be18de21eda182c30515d918de67a8636962b283458a4bdf800a2ad25eec89902fe045c2b7423b93de08ea0efc14103bd25b6049826d01a123be1fd896c821f0474087811b11dd2f6e02d80b097b30fc43604b97835e2e5a5ebc6351df12e9e5d38af497ab09540784b958ece2e525e9c86910dd2ede67a8af11a1228e45db4b6984962ce24abc95716d12f467178bbc979f2b244d1888b0e0d2f36017827897971a8c5704b3980762ce231fc69f0c7d2f26195829907312dc61108b70978f03bc07546378a3a291c31b8d1c978b3a5c3778a5f139611a25e1c4090e0e2bda13bcd91065109d613b827497833c044d58f02977f349c5b14b1b85ea2c6a5dece4516d12eee01d89ce860b09b41824bb9851a2ad206bc09501ad2ede18c851c976b2bd41a1823f847e2bd25d9c03d007622ca501c9ff1726280a5cdc88b17352ec62e58aec975f14746a84bad8a3a1c9a2c5c32b077e162a5d3c3f10c112e9633b84c681ef1c9c19840f581ea03dc0be4ba390b62c623a9cd1d1a3e0724145875297433bdc7348ee51cfa23ea2c5c399072a0ab42c543219b1a0c825cfc39900ca24f2159c2b3071d1ac62f487828bd71ac42f54b9d811e03424acc9590fa52e6e5cd8a2517261c1a5cdca250b49113e2278af496a33c045a88f02973339ac73e83a51d250a4e1498278972f09440bc4b958d4e292a5c7c0891491172e558827b0bc2172a399cac90e652e3637d86f904aa2db2399c6d912c51a7642d8a0d0e65163e342869d1625077e0ef88328777163c1dd459b951a166a5c4caf7170f216c5068a950add2e165648aa7130d1cce34789968e5f1cbc3994a6d951a29b25c1c57f16b5)) (q (ReplayFast.packedGroup 6 0x243451d8aeb1222142c4a883fb111e00dc1458a2f18320df4579405d880e0b7c34c4047945e2d7201bc07915e203f4237890d121611e41d08b73022e1a8c1448af51e260bac44782df099612e4262881d16b22bb45178af30d220df41e08af708961b242bd8047006e01740468c93047100de27f80d9006e257a03ccaf304162bd4789861905be03f4237888f02ba0bac27c890b08f22eac51d807902621a6c04085690b720eac547828b033e010402c8aeb07a629c44688f1305ca0b8c0ae84f90b8e092c615811e8ad32bd4789861905be223c51d85691e260bac27c815d0c32223c57a82df041601e409880fd08de1a6c04081bb0d4e0a2440e84c5121611e44808bab147601640cf8265151e08ac57686f116d627a44eb84871256188425d885715ee2b3c1d48aea8c4323e424b86c68ad323641fd891115d50ea61e9807b06d10206314862112622bb41d58265167e236203cc20b15ea3c4c30c82d705be03f42378289103a131425c82e505c6223c485847905d62eac51d8937197e1cdc3dd8f1302ba13e41e085c7022e1a143458af70896124c1d489e913ae2b3c22c84bb0ad2205c57685c504fe0a2c040807907561aec45d821f07b2326c0be45698472318c0f286830f650ea62b4881715da171413f828b01020eac1d489b28f770fa45aa8aea8e6f3c4c0ae8b130d0227ac2b4c23918c601743d985b913662dac1d4c8db00b223ba105caf51e26186416f80fd08de0a2440e82e505c6223c0ae890d121611e41758bab07421a8c5ac8a2f16e62bb457986850d92082c40a8737075226cc2dc89fc841709941f487bb025e2e944df808d0f8a1e34564856904151b263108c3e8d071e3453e46199476142c57543f38d361a0a07ec0fd15d50ea613089bf047103f651d8af507a62dbc07e411f9e26131425c89e914fa16fc2a683f281fb0a0c07e8af51e2624345d5890b15da18a41d4888f05be0b8c2658b5b16b217844a98a23145627ac4f48af111b2047c46e88df11c62064364823915e617ec4df86f114fa1ed44088618875328ec1d446c995da254c135825f0b46073c1fa43a98a162baa175c2eb14762eac4868c0d0d922bd47898af914fe2bc40ae80fd0262266457583d31222142c1fd8939097e0ea44368c72997f09ac12f83e88d932be451286c8981b30342374cbd8576120a65dc4bb06dd01060d38041033d2cde59b81a09973103c2048abb0e3932de1d1836c81cb197407286688d2f01fc34b4cb58d262a2c35c4cb392d61d9442349dd8db22772658c3f115e932be5068586995b2efc34a8a9a995714e42fe4ca98ed62bca653c76314be3bcc57c8ee113963be457b880b095a23aa5f9cbf315e523d657c827f0af623d2652ce9509c925c63b9897092e725cc5794ca394820efa647cc8f15e5259e578882d04fe04944b34ca180fa0db264fc82d034d327634988f899372bac0d6882d0692325603e80b6992720541f4466b828e19aa648ca8b1501323e3b987fd0ba5323603d80b698f72be40d681b1105a0ac463d4c8b811e0b122e4c26b102e17245764c89822e1a4c0be4c178ee609ec3458c1697ff069409885270efb205c3be456d9de23b9c77b856d1e1a2ffa0cac19512ea0a0262fc3df18bd01a657583dd00cd017e034805f0729018603680610729200e57881431005321e3af8af11a1234444d64c819a9e35a4509466b89aa19aa63fca17142a05f22e5c57f0b9531f61f682b900c92e8e5d18af68e23223c59a4177822e095401e871102ed31ee5cf855098f30c7c3af8d11177e35442c88bf315e5106e50b841a8f073c2c2f4878298ef283c4fd461f836200d45ee41ed8ade1adc0f6861e98eb2bb41f8881d011e2922639caed00b209940cf4c2586562dba2ecc5d918492e3e57680dd171d31be709847e8f072b243c14bc388322f0a1ecc3d915d531b6434885e98d710644da49478efe251a592c899013e2c92634c4c515ea0f4c19583c498cf0efc1b54c65836201342934c63937e0142630caf910fe154262fc4e10401317619b8ad09813222c50b84d515f530065798a8b0df12e9613089bf12112d7e57a83f10d811ac677986b115f11a6626a8698947b224451e827a957f09945d24941902e3022401caa3034d0ff640183fc925b09644a0468d933a0912330c68d1259197e3308b810cbd1a2657b8a1d0d12106a542c15d0999031607180c494df2bdc24fca0f0add0ff64a583fc8937127c24d8b02818b031424146b58ee629ba1fecabf150a1ad20b0caf91de612b41fe415982c205624d6ca39177d23d609289ac8bf3205c2fc477995f2155c3bc48eb9cea2e643b184e506f230020acc15904f1229647188a48f37222c5068b5e8d6735146a786b315e50d7671387a50f3638ec71e88f51c6623ac4e3835d18b735e41944b8b87c623fa260c6c9171613024c8caad13210bde17782f707892fd64e38bf48fd31fa43f289f88ed30424347876896472bb41328b2298b31fd43fb89f8823f2bb440b811e97fb02545fe4c5780760f540594c55920e24142f98c4a98a7241c48285f31891314631487b4879f0f3c1f186c0989f1dfc55481b8989b2bac6388b2092c3092c2fe875912c1312e53489f8989329a433d4c478036311a616c2e51859311e00c801d146d311672487a6988729a43834c4191161c1a459c89912be) (ReplayFast.packedGroup 6 0x12223d9c18303f91bee50e8516812f2bdc37b878d15da2bac57a860507a6092c447899505ca0b8c64183150c8a0ccc0ed84010fe61f9c3fa87f702a2091457985fb1e7e2a2c2df86c71cea1db455888a310a2081c73080970746023403340979d3e3b7c1d2899515ea0b7c3188e271ab61d7c163831715e618e43c78e131a8a354c6b38d7d0f2e1e9427487a90dde2bdc22a8aeb0c2e0fec1e9888f15f213e477987b30b561bec349807f153629046a78bc113ca1fac19489c71c6639245b18e811d2e297c4e58ef91e161f4c04084c5163232244d5809710591ece3e085b911b212a402c85db0a260a04002882c8edb2bcc545868b0eda16f23c6caf506660fc44498aea8def1bdc57a83370f1a1ecc57586f715ea0cdc2008af90fe61f9c3fa87f702a2092c28582e305ca17ec122825904ce2bdc57a833708322bcc5458c910ace14f41e78aef0a8215dc6448a0d0b56153c3d08a4a8f670a0c3228aed15d6142c1718c2e8f1b0a143218aed15d62fac0f182a28edb1e842d546f795ee1fdc5a08af28c0b2bd422783d315d5076e2008af90fee18140ee81d903b62bcc57a881d0dbe2bdc5a081db03b22bd440e8a3b0a162baa302c58115d51006302840103ba1604575468f91c60eca328caf505be1322200caeb0802181457a832f0fe61fb40a88257079e1a3c30b8ab707a62bb41fd83ef111e2294579832f1552072c26f8be3054e21dc0028865076612a44d180590c9e2ffc41a882d15de32821b6cca306d91006575860515ea0d0c55487f30fda1fd412b86990d1e2bb455886a715aa10043db864f0ca218740eb83ab11160eca347caf5165230845f5460595ea1814575858103b2076c40e83d3089d18163f987f7128e2aa456886050d1e2bb2208c27908221af2350c6a715aa1e343db468f95ea2bac1e98b6e8c0b2aa43f987ed15d625442858911111e0fec57984df0396289443b45e3835a04540c045d98d020f9c5b640d991c626c2046ca0d007a0a2c03e808d06de1a3c06c42a385462bd22bccaf70d26283c10b456d95d602d412545498ec2181229bca2513f103ee07f80fb0a4728943b64517993a2bda276c3ab108a1a844db44bd8bc6145a257caf70812084e57b827f0af6084a246c131025e1eba220cac913b90f3657885e5146a0f321acca3306b110961e78aea87ef01642f2835686eb2bac1a48c9504fd0d664aa84bc85270fbc191405380a60cac57a405380a61b643718af10d5e135405b8af502da2bd419583d3147e014c36c84d50d5e1b8c578854d0a922d2c2a58af30ee60a4c57a83ef0d810a4e1e78aa302f6045c08a887304fe01fc03d8ad9052505b61e98666816f04540d6817a80a72bd41e9832b0db2135435786e315e206c4623817b18d2044402986d90d5e13543718af103622bd419583d315e6311c1288253006a27ac4fb8b930a9a11043b98413116601fc0b684b70be6081c30b83fb07da0fbc46d829911ca13b42914053816e014c1f786c080a70444128825315ea0cac26a829909da014c03d8359103a185c016837514c902de1e9880d06e201ec14e881d005a09e2029c3d306ce11242918053016d0a4e26a817d02f210dc088802f103a0a4a1f4c8a314d90c960a384ae8233046c08c85750ea22bb2111caf5081e2bdc20c8af9084a14e429b83e9044615b45768325111e20741428c6d04f60fdc24685d914b601ec3d9456d9652109440e85391915088e2b682830af2109420c8af90a7214dc207832505ae2aa465482228adb0a0c03d857887d324144838a69081e2bdc20c8af90a720fa41fb422395ee216c544856d0dee2bb42f085630d7602544468af710b60fdc40b86450f6a22a433283c912aa088c0cb8163143625ac57947b38d761a9c40b862e864b14dc19245d995122602192c3d307890c4e1fd8313086507b61928d1d058e1bd467a8b3d1a3d058e0b181ec80db01b457545c9902a17222e5c5d915e5021e5c8808687e717cc2e5410182020fca3cdc92118f1177608485dc8ed304743b446f7801a273234eca950d391a5e37b86968f0b32d457b441b89aa106a3bacc6515e11d166358af88e230b7c388474394762d7a39bcc5715d517e62fc8aec879f0f3c57a456d94322bda255c4ab0ad91b264808b848d8f29f45d58a7686970d2c0f280848d37094c62f43fd943e0ff232fc65f15d9015617080548d33241445743c987b20f22348ccad190d1a0e5ea8bc88a3f03fc0828aa70a3d188600e801903911866011801f039115be4538e128ad32bc40a187848a4326fc0b944ff944a2dd223ccaf90aca154a1f4ca250f350f1e1df839687832bcc57b868f0eea25d4559436b95d6044408a897f06fd025e158848a8053030c014809685f72bdc545887885d728bc4b142a3903a1d9a109c2a308b5082e3b98a8b14f907561098b18823f26fc35640fd95e209942e240f988920454223836b0f2624f2075c7bf0e8503a60758bc701d215ea070c0f9017a03aa01bc935006d037625d88b681b312ec290408d86da12dc1b7854d15ee12ec506856e80db0f4c03d83a9016e0db403680e081033c4c25c850a80f303743a24037806e01e457880fd08de2434485847907422dcc57a8f1301020b7c1f683c6810309ac57886a3121624341d0888b145e2b8417d8aed03aa098436483e8806f01e457880fd1216))))) (q (q (q (ReplayFast.packedGroup 6 0x9345458270849b1b2c13d87610b9e1ddc49789190fad081657882050b9e2234253892f123216e4600420595f2216c50e86931516228c3448997080e125c0ffcad7090d07be42488ad054e198a0d4caf1034e2c7c0d441c795ea0d0c12741c18efe29120c9c5fb0a79014636c86cf02a60144578417f944a27fa0b5c4c115f1053e0ee813795e6351461b4133849a165208fc14f1531025e57b8111081a1172041c1431775017657a83f107a1013e158839f0725011e1e98872807f011c04b8af9009e1fcc3fb8af304262bdc26a840715ea2bac1e9805d008e025c57c804f007e021457887f30fea1fdc363854d1516157c0b08021051628bc1ba8aed12a62b74169405d808e025c57c87f715d62bd402e895115ee2d045794047808e020c3228aed13122baa041c205012e2be420c804703ba1564027803f010a2bc43f987e70fea2bac4c48aed0c8617944a98af5156e0cdc44781930ae2153457b811f15ee2bcc57a833715d61064485846f0782305c144868b0105047e08f8af715e62bd419b8aeb08320414144868b0b7a0f04041411f84f6219c42f408382620a8c4388ab301060eac4d581c10c49011e027808515e21fcc3f387ed023e013c0428af10fe61fb409b8133040a2bcc555869f1226011a08fc17f02d608145758ab71556071c517811e82ff05fc027808515e21fcc3f687f515d607bc0ff8b9d15d507fe13d886710a21d843688af506a20f4c5798a710d3e12a45558913075507be5288af282ff2bac5ce809715f2106457b8547007e13540b0828b009e021457887f30fda1fd4517888b140e30641fd8bd882e32bcc6a28112823f223c5ec83fb18322aac4898af2812f2bac04b83d315e9025e027809715ee047c20784d5010a2bc40a8817103c61af40888131089611b4184417195d6092c08f8097009e2bdc01f808515e21fcc3f387f702a205c414e8af302fe0034151417f867a09e42fd82c5048a15c404a81ff17f505c657b840f0a8e1354553845908b62bcc08b8171005e0cf407c8987124625ca0b8c0b100f60a8a04bc11f15d6013c04287f30fce1fb43fa87f7154e092c578815115ea2e7455b83d318ba0b8c1728927111e29c404b85fb146a2bb43568245140e18f4571411f809e2a9c575824b009e021457887f30fda1fd43fb815115a2147c3638a7515ea142c488817112a20b8c17283fb124e2bcc25e8aed04f6047c350404f810a1fb43fa804f15f22bd430282df02fe185c575417f95e20fec1f88aed0c8a190c2f2863a809f18140278af48227356c31c8b44809f0214578804f09ba2bda027c04f15da0fc419582e505c600fc0428af109aa101c26e8b0d08fa13dc1df8c32809f223c0428af10fda1fd457a8aeb07a60cac16f82e305ca092c30b8b6f07f6013c40e807b016a28bc57885e515ba28c446e83ab156a2782027c7ed0fea021457885e515d6185c1fd803f002613745788af709aa28bc27b828b110900fe3f987e702a22bac125803515d2013c57a83d3148201fc03d803f103a044c0bf8181191e07ba01fcaeb006a092c5748af507a62bcc520807f009e00fc3f987e70fee05442858ab70ce20cec19a811303021c8c0f7421395161b1a0edc91312c9058623e8212810b2bac3fb808508022be436f8161080e13e418e8347049613540a887f315ea0b8c172832b07a60a4c2b3855303b50d1e03e83a315ea0cac406429389aa2bd417182e507a628fc56788970cce0dac4f141db86d6278c47a4161810a100457c86df111e054420381db09f21fcc3f387ed0fee12cc0b88af505ae0b7c17182e51c26133c3228aeb18e2092c1a3831d084a24045d48905114639d45728289103a2bcc32a81610bf60d2c122853d17e2096413386d309ae2cba0b0cf3f0b1205842a08c8317e2099432986570cb20fc45b7808f05261dc41ca83d7077a23641d78803075604c418d41618c7218c4713831f0ebe0b1c18b87f315f21fdc572855301da0a843488d550f0e356c6b38a130f2e1e9474f8af5095a3bcc51c87e70fea351432a8d4f13ca0ca44e38e331c921e9c3b68ee10a8233d45f88a4707621c9c3d4872b0dde386c3f58e2f177a2d9c7408e9714be272c77c8f0b16f2058477284e5173211fc2f58d09122228bc1be8c3a8a831b4c34387a10e11135e0988914899f021420084b30fe61fdc5d48aeb15da2bd41f8826515f22e3c572833395f2101c27c831d06662bb2259caf5010a13540a8840115f21b7c20384f90fe61fd43fb82e305ca12cc3218aeb1162092c5798be5068617ec5f482af0a7a0f3c122825904ce2cbc47f8aa3122a122c09882bb0bb2152455844b3810a10045758aed07e2099457c840709f20c745c78af316220cce2a988f506920b0e02480d2840b2e74575409795162bca042caf708022be43f987f7010a2d245724085812e0964114840115ee1bdc3c68aed15ea1814575824b132a19143f987e70fea1fdc0a88af3040a2bac1e9824b111e0ccc04283a300ce207414488a3011908165458af315ea2bac30b83ef07a6181419984250c8a05c457b8af909f21ecc26784d7142e12cc2bb8299040a0b0c3b6895b0a8229f2102cab10a9e214408b89db10fa126c40e848b070608123d9caf70c8a05c4579860515d62be427c84c5141a1eec08b8c8913c61eca3ddc54f0d022acc43881311316) (q (ReplayFast.packedGroup 6 0x320c18a8a9b029e07744458113176e28bc5768cf515d631c4523881b0eb22bd42f28119192e185c1fd88ed01ca10cc46e83ab057619dc47e8567065e0e7c30840118022321418a8a9b023633d40088c85062a2a6c0898a39189a147208dcaeb190a044c2ba82bc80231dbc18f8a9b029e044c5db811b0dc617940088af9146a2bcc40d8aeb0eb22bd40ee88490d5214c43a381b50466087c0e38c0711160f6458a8af7113200f4017819d0bf6239c2c780010c460fca08dc1e5001e046a0ceca250756112c45a865b129e25545048a111965046e57a881d1651039e13c83390565030651a89a8802f0c7c18c4011863e2a6c089834d0022321457585750579004654d814f02262edc67a834d1a0e0c6428e862115e6205430c800f083e00443ac8af5002e1b8c594888f0182223c371875905c2046c57b85a4818317ec1c6800101820b745dc837d02362ac457b89f915822b1c22185e5102a347468f87551462295c46e85b908ae18743a9838b0cd2250c0ce80e709421c3c54f829488870fec4a9855706861f7208dc8150dc60df42f2862108860fec4a9855706862c2415d82b1023618aa221c8150dc60df42f28a31077a295c2dc82bb051618741c58afe8237046c3a9401795ea110c594400f801e005c2fd434d95ea2a6c0a78ac91536044c5db814f069a223c0f181e5103a21ea1a6caeb0a1a17ec57a834d07e218b2221c2e305ca17ea211c443089205ea20fca2f0592044c18f8bb681b7022406d401180220b24089831f176d0046008814f063e2a6a008c01115f210642048af7111615da20ac023003a319a008c4231116004420a800d15ea026440e85350a162baa008c6e3083e206c5138415002200344ff8a1713de087c35485e506fa1d1c0da8179005e2baa211c14f063e2a6a20fcc85062a2a6c089841f15da321451c8aeb0aea0af220fc51d15d633d46388b20882b222c18f8a9b022617ec0a78bb70846107c20a8af915ee1b8c58a414f9b0a053c190459595ea2074316458b9a222efa2bccaed1562309c13d4577941a28bc501455f95ea218c1ea83c48abb053c194455987760b32089caf31a8a1acc0ee81128a9f14e479f452580f61aea071caf904fe0efc158837101c61542290c2b11575135e0108023003a2bdc2a384ae8483077412044cf85be2b2433e44c38d862bd21ebc3d71879130612880ef15d112f60598067164912d657c85030ef10e566b38d7c80df389c3188bd080c7018c037839481fb03f44b3437d945e0df2259c80f0ff111f6564847c878f0cac1e344a98976243a23ec5f3075d11b6422816a88bb2bdc5448ba288b31dfc57241a98ace157453e4123824606b40d4444b911621da202c3e3080910962ed868e807300e40d88178881f1b344c186b7142e05d2200cac91349073e40b8629039d0f6e5648b3487a32bcc3b985aa8783215c14043b9896a2d0a1dac05913461ce40cf43b38dd22e521d7c57f0a6d0e9e1f6858a8737159c292439384f621a4368889f16d50df652e8af0868b21a41a2436b8a8e08121a8c54d0a8e1b1a1a3cee113950cf62a3832f0aba14f219dc32b112d0c3e52f84e50b861ac2184c26b102e26ba178c5470ccd0b4e03e8cb6849b09fc4168035139d090e46c83b3127508de77c87f10f0508be2bd89ab1631089e33786750439089657c827f0aa60ac457b848b151226ac5d1422195da254c2fc42058aae0e6a0c7c7b7031e1eba0fdcaed0bca06420f8c7b914c61ec20e1cc2515e906ae3b5888b15162bac0d5894d129625240f881ab151605fc102885b074e216c3498997045e08840e181fb0d26184c37c41fb850227244ec85ba83e324bc49981f1151605fc575820510b61a4c4cb8243044a00f434981fb049625f455c4225960a271437841f1807a1a4c125897d0df1070e1178221048607e43ea85ba83572a2c0bf820510b61a4c4cb88f30eee070c11081f103f20a0430981aa83e3216c5458693132e05fc0f8807f15d608941e98af4844b092c4c2420595862a9454041f1845e24a43ce8237044a0ed20bfc205120a241c3008a0f111627fc545869302fe216c4cb82270f222b0c53385b303e2090c1dd892f0386173c4a489190772228a0f8c205120a241c4458a8b0d261e4453381f10c261be20f8c905040a241c44587910c02283c5338a8b02fe216c1d38693132e07c434989190df107c60f8860303a625e20bfca3b040a09344458905120e180450789ff0f22299c57a8aeb13462b0c2d9869315162c9c5d383d505a6241c51d89050c022c9c447817e85a7182457683fb0b6228bc57882d304e20bc416c8af9141e1a4c3df896b0b520c2433986790de215b442c857900b6265c431887f092e0a4a184c949122e1afa178cc010b5e0bc44be42d38e16092a149c12b080509361028ac90c4d08165758af507a6081457a8a3b0d262a2c1268a1d10b6265c4dc89bb052609543fe8807100a2dbc22786c1111e0b9417183fb074e21141698aed1476095c4828907129216ec261830902ba148440c823d04d60f6a169c4a70b9e1bfc5ca88a2852708141268a1d15161a4c42d899705a60a4a184ca3315e217944378829133e0c3a169c85b143a184c48c88450ba2129a149c69310322ae2126ca3b15ea0b5c1e24205840a11dc57542058ed6216c50e8693040a287448289071516) (ReplayFast.packedGroup 6 0x21c4518af30dd60ebc512857f0646205c27a865115d622ac2ea81ee810f2bcc575890714d229cc5308025120a0c8c2f98087115602d205fc1310bb102d6578881b0799021e40b81c10d4e14d456a4025804a132407b8af3004a02d405f8143010e29845398a3b144a31240e28a2515ea11d4231873b027103de6c2822319ea1bd4163831715ea02fc18f8a9b1aaa1e1c0b48e13094a2bcc01280b51e26050c0438a6114d23a7c4808e75120e241423a84c9089e222c09b8e271a8a0f644f383210c6232045db8e1b0f4a09dc07b89c718de1e042e08e6b16ce1e9c73e8e811d321f3c52f85c3194e2cd41ce81c50b7225845754169804a28ec5938aea804b2bcc11180bf111e02d40a18087175208fc34581690a5a14e4621885b141a2e0c4d18a25132e2be424b8977091217ec0128aeb049608644d7423f844633d437a82c715ea02fc18f8a9b1aaa351464083170f0e361413b8363028611d409b832113a200446a78d5b1ac6223c05a8f13010e0a245308a7314d23a7c4808e75120e241451d8ee102d207943b788631c4e384c4f386311c66386c3ec8bb71c5e1e9c07b8bbd18de2d9c74087cf0dde329c3538a250e7604e44888aea8433060c44c41698bfa2baa05ac0bf02862bd405a8c2d15d502d605f808714c229cc51d8af302d22bd40a1847515e6118c32880b5064a133457c89a30d4e1cec09c4169883613541e54139911612c4452812d843207ba05fc087120e241457885e5074228bc2c640b582a232ac575408794c229cc1af80b515f2021c1af8223147624044838a6914e629844518169016a02fa043caf1010e20845138138817f2be44488aeb02860a0c57a85fd18520c2429685390a561dbc57984df115a178451283ab145212c462081ef11ae18b457b8003057602fc05b8b9f078902d60b4835f11460a0c57a822314c229cc53489011752241c4828a3b0aae15fc4f38af10286113457585fd1076092c614823f0c5a26bc47483090e4a14e457982b707de137c096845b0aae2fa462380e90af60f5c38f80b488b725dc51288ad15c5113657581430aae0a0c57a85fd1076092c61489af11d20c2429c852b15e60adc05f826709be0f140968be9188e125447f83e3173d04b657b893f10b6283459a83ab025a22da1e2c97708b62894383410b8256042a0b4c35f114629845398ba9120e241451d816915ea0f14135826315d50f1622683c507da118a1e2c5e102a22bd42268b2915d620ec1e2872507b2168c3b081e70dbe136a0b4c35f1146298453989070ca205a4135826315d505a60a88af502d230b4575416995f228942f08b290afe05a457582630e4a168c571444d82a230b4575435f86be306c575435f94d2241c482857f13ce2bc40a1847484472bac2268a7314d2241c482847d0d12054411184d5099e054457a824b0512207461681e5048a220c1358af306be23340428af0899f133430084ce88fb222c3a6444d94d22bd4483890511460a0c269888f15d6092c2e7874d02a20b8c616888308fa113457844d391461b6c57a88a314d2241c4828a3b15d60f141ec87610b9e1d340a8822309a61334267c9a312c511362bf8a2f089911f62fd8abf17621c2a1e1ce271c5e255a1ddcc990cf2325a16ac3d305aa0e4e01d837e82ab268c25f89fe829b2bd40a681550b290d6657b8a0d11f10c8e5758b9d07862b245128323111628b2191c3c31592148457683230c8619141d787e315ea2bac56483af0db21abc2bf8afb142e289423e886916d60d641a18b9b0d3228441c98af714aa151c05b83d315e60b4c1cf827f107e0eec01a895f07a10e6657a83430ece07841cc43c3810a0c8e2908aed15d62bc419183c311122f4c1fd861687872bc45c0864315621b741e6432395ea0d0c1f684cf078509ce1398555064514d63c487b68a6302dc1a445218a3a2baa230caf7144a11821cfc39f134d147657a83f10c2d11864db86c5092e1182286c94d180d13d65788a350bed0c161e981c280af2bb402b830483f315c457b40c181822bc20e9c1d303f21ee2275caf507da185a259c10508de21aa253ce75051d08161a1820488db323457544578eca1fec25944498eca205c42444439a3a347c3108b510eae28e4578443382f62baa044caed01120184524441f883214f21f3caf9144e04e21e5c68b15ed0f062f2862d16521c94476818d07550e6640e807b0ac50e2e16b84cc8037051c011801f003613e44b3432d85c60cb21afc6a307cd0d361df827f0a420e621a0c88f07950ce64d184f913f10c6648086b485bb2cdc0cf42bd911e32ba11bc9cb046d0ace5558c50852b0544284416395e2341c34a858a824f223457685e115ee216c1258151094e058c45d8127031a09ac122826315e61d643f787e1103e2704309855883a311b457c40d395da124c24a834907e2034c0e8897a846713ac27a8b0283af2bdc57381d707821ada091c12315e106d64638afa833b223c50b84b90b0d053e5cf848a82372bd416e834082272d1c57b40e5958a2bd2008c7990f3e1d04719400f95e6004464183151536044c5db8aeb19ea31c41af83191a0e0394007805515e9003e072800f0bf6005408d89c315e9046e5da80e59116004464183151536044c5db8a2f15d633d40a78c71148e046464c8aed10360394323864b11ce0eac51840e58022))) (q (q (ReplayFast.packedGroup 6 0x222c417408f811e320c18a875f058e2a6c6aa80611b0a0b6c13b8d451901028e1258294813709dc16d408f95ea0c12018c37d15e100ae018815b05b200aa044c3150ebd021e6aa8d510c6501de564862680cb04bc2c140639ab618e41ca4061862e35543c3405f89c6178a025caed190a15d41504025804a2bb41808aeb120e0184578890515ea0094576804b00be018c36e806512020fc45308a7314d22ea451d84c3102a01dc57a805f05ca0b8c2fd4077810e01dc57a82e505c60fc404a808f0f5e0534098841080cb019457b407781a201dc02c8459148501de57683f101a20354165805901561b8403b408793122bb203bcaf9021a307a032c06115e229a44838905145e0e845ba40638e5e059440e4061804a2bb402f8af506020b8c1728c2f15d5017e025802515da29a4483890500c629a4483890500ca24144838ba914d2018402f888b13cd017e5348905120e017c445852280bf29a448289070be616b4506805e80cb2bc444589e680c72ca444789e715e226bc575406188b22be4445852280bf2be457b8409004a012c4808af515da0fc451d8c5313460c7403082b700be0224112406195f22bdc204831d15da0fc403282250286171202fcaed07e217140248141028a30d2025c02515da29a457a8907120a2ca4132888f15e2012c4f3815105c60b946148aea8097241c0128aed120a2bd451d83f10d82105c594822314c229cc5348aed04ca2bc444789e70dba09841358a2f033a0f9c26e84c5097e155c57b8af300be2bb41328af109ba2bdc13586dd04c20f9c517822d07b209a412d83f115d60f5c02584f5152e2b540bb885480bf1fe41918aeb15da09a412d83f107ae012e10d822d15da0994135848b08060ac4098809b14f22a4c1a480d6804b088c5398a6915ea2ea448389051476009404385f30096228c558857f07e6017c13587f9045208b4030822d04520fcc2bf85f315f2155c517860715fa107c50b8aeb00c604c40cc856080c32bc40308265045a08a457c855715ea107c575847700ee285c26a84b90e4a113c1ec812680ef00f412a8063030605e2030c5ad18aa268c50b825515f22bac01e817702ea05e40c180610a52100c506844715ed01861028b8280bf012c45185e1004a241448383f30afe2ac42f98901010e088c5308a7314d22bd451d806110362cac517860702a2095403b8af908320544141805f0e3501de0e6824503c6079440e83c080c3012c0128905120e2ac42f98a6915e201dc29c806080ef2bc40a1804b11460a0c0128905120e0fcc55885f3010e088c5308a7314d2240451d805f00c1018e57c841904aa2bd401e83cf02ee11440bc8b83014e111c5f4853f0466100a030c14303820954122405f95f2155c41c821f03ba17ec3f08af312ee0adc26f8aeb007a028c30a8bf115ee262c22e404b8096021c57c840915ee009448289070be629a420c8a0d0b59012e0128905120e17cc5398a690096285c2d6841b09aa06ec57b8a4b15e5012e0258af1145e2ee2025caf500be0fc464183ef07c6018c1448025120a241c2f9808715f2155c1118a6114e629a45d48a3b009624144838a69004a018c2f98a73102e0182025c8170382050c12a80b509f20c9417182e5103a064c2fd824504b2012c29f8543165e2bcc55180bf1229012e5c18117037610cc025862f15d606b403b8224816b088c18a8a9b19ea1bd41638d551ab6359c5098025120a241c2f98a690c62222c18b8787147228ec4808a61010e02d4713828915f2155c74f8e751e26314c59a882f13462bdc7708d09176e154c18e8adb15e635140b883290c7227441b18aeb18e20e940088e3317e203b4724834b0bd61e9c70e87a91c5e1bbc5de8b671d02329c2af8c6e80c3097c3fc814304aa0774122405f80c6009448289070be6021c57c822314c229cc5348af5175228ec304805f064a01840f0825f0382095438d406195ea0a2440e81c104aa1b041ec8af3102e222c57c855709be079c575866b0235017e4458a3b120224144838a69044600940438063051217cc57c855718a62cd44d18af7063a070412a8aeb17e20d2c02f806500c202e415b8bcc82370d2c5f8406394d2009448289070be6222c08d8af1010a08fc51d890114d200940438905120e17cc5758a7302362bc453080850b5a222c62a89a30c0a2e0457c855715ea10245f480b500c62bac5c08af915ea384c2b78b530c120fec1f78bf701d2100c0e2824280c704dc57c840915e20c742ab855315ea2fa41f88b6f07ca09cc1a48653091a100c24883d71546094412e82870342018c4bd413799062cd41118cf50dea0b1c0128c71063e2a6c6aa8a3b120224144838a69010e046c5db8d510c660c5c3c38af90aae2bc4204855315d6222c5308d09010a31544d1831d01da28e42c88bf306520d8c09b89d1002202d470d85c10f4e29a43188ee11202021c57c85570812154c18e8f1304463a7c73a8e271c5e2ef45b38e810f9e1bbc653847f15d603b451c8c7119ea22ac6ad8af31a8a04e211fcb3515ed0716327848c816b17cc05a8af282d30b6416a413996f617aa09bccf51a8a172a08dc88b10f602145178bb881ef060c20140b595f2155c57a83ed05720e3c04a828915f20ae457a83ed0aae046c264871105c22bdc58d840915a61df2043c02514c229cc5348907120a) (ReplayFast.packedGroup 6 0x2bac05e8aed024e00ec2ed81d7166a2d3c0a4860905ee0f8c1f78aef12be20040ca41279c2631c40a281711a8a05e43c38545147218e41d28e611116283456485931dbe39d4575805915da320c40b8e9f173a185c71383e307de18c42f285db06162bbc6848d11177e32046a787970f4a13a43d486ef00e63c4c59a8a03169e2e6c0a48cf51de60fdc293816b002e1fac6ad8c03175a316c60282a11c363a0416a88eb18de17ac64c8bdf0c9a0c6a019c53d083e2f0c15a8f13166a2d3c05e8d09029233d41648aed19060d5c00b8177175e1e1c3198e9f173a2e6c7798e2715d60d0c1e9863118e2342400b8a390c720e9473080590066092c709836d0f2e01fc3d284651a8a13a45ef8c030f52049c62d86ef1c36086c16a8e81051e1d8c1bc84e513963be440584ab06ca1cf463785eb1156356a0cacab3042e06520ebc147050502f628e8aea80e72bac30b83e307de2bbc5ce85450a520f4c4458a0d1592164c2ab8343151601640a385270a2606940b5812b05460a14292846d00e602541c180bd03e2122c24d87c103ad0c4e172883c80672bac01d84210286092c1c0803286172bac5a884c10b3900ce019883084b701644d1873904b502ae0558aec85572b2415580fb07d10c26564884a860b2aa40f7416b80b204c439a81a4821f1d9457c8a25076616640b5810f06150b86688824280e72e6c17080730be507465648212821f2be408786f1108e025430d862303a2144457682bb0ace0fc41c842d59186233c16a43018c72316a10ac21507f10be62fd857285c32b2427f42df91160f6a0b0c79302c10a8646188cf05410b5671e82d485bb1ca4602421b9c36086a032caf90aca019216dc2c30d550b567138bd085972bb41f8809311a50ab61568c04858f05240a3853685872b24012859a843706ec10d42bd95ea0cac285858100ea076440e42b7868e3be2156cd4517590aae5128a2c854338f47138bf484bb2e5c1298298846f285c1ff42098b12009454042059de6071474083a50f8e3a5c3778a5f046d065e15282f8831f135405b416595f210242a941598dd227ea079c0f315d501ae0d8804d00d504a626a80b705e100b63ff87fb09dd00060398af90dbe0b9420c8557068600042a381928027151c0398af915e2081400981e50251004e0398aeb15f2106457884f9063a0d0c1e9866715f22bc4000801315f2081400082e50bf5004e016800d00261b5a094caf90832155c41b82bb136a04ac40e86de805b05642ab8343083200b40c940bf947e092c51b408782562072039c08710d222240398a2516d501ce043807315ee02fc579815d04ba23744718aa90ed62f8c135881715d608e40b281e50545021e576851d15d501ce512808714d22dd40a9820915522bd443482a10252236c276818f017e28940438a6916ea21a4104812911a21cc402c8aa915ea0a8446d84ed02a629cc03983f117b22baa039caed15d602fc55480730c3a1d9c25f8af3033e1f04547418f831e065c57680ff03ca0a8c57542a1914a185c5754197810e08240c78aed14e602fc0ae819708ea289455481ef15e5065e576861d15520c8c40b80d115d6065c1cc87b483f301ec40e418f95ea0fc45ec8aea8253021c51d8aeb07f62442039c131025201cc0c780ff84d6205c11c40bf95e202fc5768af5054207e40f181e5103a1c9407f41f995e202fc576886903f2082451d886f07f6244457541f995ea0d0c04381f88543155c15040ff912a2f4a05fc0ff017e0a84428810b15ed03fe05f8af10d5221a455484bb05421064295885115ee118426a40bf81fe02fc4478b2881ff2bc415086a9146a21a455489b715ea10640008b2907e20d0c2ab888f05ca1b0407f86d10bf6064c539857106aa2bdc5798721131e26f45fe42a195e228d4434829595521262143c279066a0aaa141c4d9071509ce485885c83c3311413481e082c7341c0b1421b869e086c134c7411c5d098616f84fd150909760ee87d081bf2bb406f82c2829b05345df8aaf1596005a12dc2dd15e1096608b82ef02e9093602885a683930cc40e48bac84872efc51c423f87da007415683c6836f06dc1b84233975a28e2116c1b1035a0e9a111c32b0ccd087e1f88af480cb019457c414182822efc5578acb181d058e0448d11155e058c67a8c0e813705c40bb878700c6026a10dce4b16c507b67258b6683c3392c3d341c59c922d9a008c9d1002106ee4e88e348343271c008419983da35520bcc2c71aa505de1638d5482e30b1c18b415b948e1c9a0aaca471aa1053618f8360828b0c7c3af4141862a0d8209cc77b0a8104de0a1824c820b04142a441278f36172a086c2df0579042e197836a80f301e457541078df62bda080c105020103fe08385dc81af050408540d5911e0552068c51915d902fe07f84b28037006c578408f93460c4a043c88918d901863498b8680bb11dc0478d0903da0c7c643806101a2023c68481ed063e321c0308087017e035456489dd111e017206ac0bf1592285436c852f0ffa1dcc638808f1a122bc45768c83120600ec125814303822ac4220810111362f7c02f8516810f021c1b186b3065103465db808706c61acc19440bf811e34240f6831f190e35540308d8505b609dc6a28c8081732b245a040b5875209e2055c3f112d9023e047847709cd023e0478477014f)) (q (ReplayFast.packedGroup 6 0x342418087290342301470d81bb03c21ea437784691396297c74b8e8101c635142f540ed83a22b2407289410ffe115c57c8af50ee62a34575824b017a28ec06d888b166a3b840878c71028a05c467a814d02ee1e1c0318e130f2e311c0128f3f0c72356c74f8a3904122b942d687e914121ce423d8d090776005c5d78d6306020684467814d002e2ebc6b18af9095a3c4c73a8e270c622c74622820505aa386c6028729190632c43ee40db95d60f5401d81cb167225f400281170bb6175a05ec14301ca2bd457c8b3b0ee62a3451081db0aa607445648aeb0c7231c40a28cf5029a05dc0318d5b04963a7c0b8878714723c4c73a80bd188e072c0768a37075a384c4458b350f2e3b8463e8e270bca18c468487a5002e16b433d8baf142e358c1808b1d188a1ea43778cf5029a28e400b8baf1ac6389c70980591cea35145d68c051c3638bc16a81ed1d02329c63785eb1906099410f853101b5076e1a18be483af0fdc0d6811503a731fc2c941d195f21dcc54686eb0dd2228c5108b3b02922bd457580e5159222e412585f317ca311c4c3834317d22a74552888b106e213c15d8551092a12442478b9f07de0f8c5518b031142230444c80070b762c3a0e5caeb07aa00ec27184bc81f32bac62380b7077e2be401d83dd1672048425e866701f22b9415884370aa1070e4d18a28832b264c5e78966823335142f5410f95f202dc50b83b90a0a0c72072caeb0a3a2bb205ec0b7063a268c11b40ab87a61a5c40680aa8027004c0a14077887a10e41d4401380262bac15e807717362be2055c6971976041a03bc01300b22bd405585e507d62b24009812f1882097c1da40338c620d3a009c01315ea00cc19582568067232456488cf0e0d004e03b8e9f032a179468485db1c4e2bd440b801315161dcc79f8aeb00b202e46278ac90b7e046451d8af90ace13e41ab80e5017a2be456485e115161dcc42d8905120e228c2f9868b149604c4506835916ea265c2038032817b0f4c5b78c8308ee384c3188a0d017a021459940bd9cea0e94730814502e2356c31c878f1a2226b40bb80630f2e1e9427487a91de628e440b8aeb19ea005c5d78d6318b62c741a78e811d2e297c2e187eb017a092c0d240bd8c72356c6388aeb1dbe272c77c8f0b16f23c1c77b8ee509ca129c5de8e2f1c363014087872880ef3a7c0a281950bca342468889ad02ee018c2ed8e2714722bd440b81711ab618e43c7801315161dcc79f8aeb00b23c4c03b80b9189e2b242df811919ea28ec57c8ef30ace39d400b8baf1ac6316c1b181c31cc20f4c1d28631179e31043d2835701ca13a43d481d31cea0e9473081450bca342468889ad02ee018c0b88d5b0c721e3c51c8cf5002e2ebc6b18c5b06c61e9427487a90bb6039457583d31de62be40e88b7f069e3a0474b8a5f0b8625644e58edf147e092c1d283d31cc201641ab80e50c620d3c7408e9714be170c4ac89cb1dbe02f40e541d39c260a847408e9714be170c4ac89cb1dbe28fc1258bf1150610e419d41d19ab6358c31c8c051a8a2eb20e5c33b146d070e48289070be60b7a0d2caf9080e28fc5f7419595d6147457641198ee60742089caa90415038e7098bed0bde07b2019c49701c5004e009876f0065004e01981dd00262894019875915d6222c0898aed16ee205c22481cb10ed044e57a83d3180d03965a88795036205ac09340e39346100a009caeb15ea03941e9888b01c60d0c57c8557002600cc29c8a8b0a562b2416f824b0672051c55b83f7097204641b681b1006a01fc34b8b2c81cb00cc00980e301ca216c54a888b141a178457c855715d614e401281ab15920b7c45c824b06722dd40a383f71196230c30f8225147a0e7445b80210d16044c1f0803d083612f209ac03d00cd039657a83430066093c57540e395d614745764013802604d437481c280a7073c0ed40139cea06542ed80330db2003c0a28731059205dc51c8cf51a12005c5d7863302e21e1c2ae8363002205245c98af515f22bac02c881700a6065401981491116283454a881715f2155c2ed8b930dd21cc409a8af50eb2016401281d31172164c0728a3d0be607d415d8861002615ac3a282810262049a029ce61074a13a43d48a0d1116014c0198aeb15ea0d0c12740539c26386c10d8e811d2e038c072841909f227ac029831307ee01640fa8aeb07a60d0c57c85570eb22a2c2958119036200d40b581a5024e04ac039887512ee2dc41bf81f10501038e74f888b15d62bd41e9834315f2155c02c8f1303ae129c187854f0a562f3c16983f701c606c4114851283e3095422a41d78c622ef416a8e2f17f2389c14284b51719074e0128c411172232c51e41c3951611bc200419595d6147457641278f8218da08cc2d301c5043e64c811917be19340e98874817b114c59c408784be096c4fc403395ea00cc4558aea80672bac1e9803315f2070c57685e10bb6112440b8845021d00ce0198af480e719b443a403395d600cc5648aab12e228ec486890b07a617cc55b86c109fe0b7c2ab8389070a0b1404387448067042c019885b1592283408980251116049c26e85570686107c05e8aed102e176c0394127966a280c09a88cb147a22e405e8aec80672bac4458a0d1592164c3b98edf0aae0d0c5458e75028a05c402c8a39006614a44458a0d1592164c3b983431516) (ReplayFast.packedGroup 6 0x13a43d48f131d3e0c3c1478bbd1c5e386c6028d45175901e657b8a8b179e0b7c57286eb15ea1fd43f2832b07a601e46418edf0bda3a7c52f89cb1de63be4405832b11162bdc5068159029a005c5d78d630c62384c1d28e61102e389c7898e751a8a11545d68c051c3638bc5de828f09ca12ac1b286c10e7a0fec637818d0af217ac1d588510ea2075446c408d8746023203ccaeb049601e42be80fc80d32bac1258af90ee62b241ee803b067e01a405980c715ee2a2c2328ae515ea0cac0ca82df0286205c3fa87e51572045c500882d106a00141588ab50c220342063c7731592031c57a40cb988e0f4c1958af905e2102405b81c30639031e57c84e30656074c07c404b959220ac0158af50c72356c638814502e21e3c5758e2715923c4c73a8cf5147205340bb80630286092c0638af71dc2222c3188e9f0096320c065802107621f240e581551c26358c3cb835d18b62c7462287a90dde0464684887a81972bac0a1824b0056031c57b8c4715f215ec0258c8315ea3a7c318888b095a3b84638814519ea05340bb80631472038c54686391ab605c43c78e270ee62b247898e7515ca082443d8d09002e2ebc6b18c5b06c61e940828aeb0496050c40b877307aa00ec39b81cb167225f4002811712e616843f387bf0f46032a082ce13163a31140ad803d020a19ec08789a315062fc406d8165167604c479f8905040a0fcc5de86811c5e1a1470d8bdf05b9056e57c84ad0496050c51c8e270c72356c7898e75113220b40b28f3f040a2ef471782ad1c3504660a681551ac6384c7138e750e52301470d8e2f177a07b47408ca7023231ba082caf915921ba437585f307d2228c08284091275012e0158af5018e2be4575814304962bdc6238a8d0ee62b24572804b003e0392025c88b15922a343b98af915ca2bd40a1824b15ee311c025810f01c9038e48388b8818f2bac1258af915ea2a34043877315920cac57280e315921dcc5468af915ca2bac1258af5010e0f5401d873700ce25f40ca80c7141a16b2071c2df1882283437486eb11460fa445c8be70be60aec45f8203073a00f41f0850d0e9618544be80c681972ad406840c795ea0cac1258143151a205c37486eb0fea1f944518769111622e42f9884d10a62ad406486650b3e20b404a83fb018d03265a68bdc80972bd41f88a8d15f21dcc56486e90dc61bac45188b916762f9451085f3068631ec082820905761dc406580c90a2500ae0158ac9105500ae0a180e3074a39d471386391ab631c40a281710f1e2bac0258c85048605dc031802b1c261e5c31887a51cc213a43d48aed0aea2be467a81551ac6316c58e834f1d023a5c57a83f106562e3c13280df03763b842f68af715da099457583f1171e32142ba8c71028a012c1218cf502aa358c57c8f131cea034c0d08f3f08d2272c1bc828f177a38bc70d8c051a8a056a0ddc88b0ee62b245458caf179e310457285c70699038e0a18ac910562bac5768af501c62bdc57c826501a612b477083f1171e389c31c8d5b18e205140b8878f00963214121817700c600ac70987970c621e942ba8f131cea33d40aa8d6318b62c746228e9f03423cfc1028bbd1c5e386c6028d4502b5068612583f115f20d0c2ab840918f625dc4f98c2e81c72bac5768af515920b7c37486eb07d20f4c603402b95d62bb457a826515f20fc45c7819515ee034c0158af7054a2bac12584e3012e038a0cacaeb07aa0fc457c877315922a2c1958ae50286092c1a0857d10f6065202fc24b0076017a072c32b07e21f72043c0870e660392054cb1704a609441f6832b0eea141c2798299101a0e5c05482ff00d503d611f827e81cb2bac57a8087159203945128a2917362bdc44582c7016e0cac1e98a3f01da007409b40ed87a60cac17886670a9a313a073c09501cd03960438ac905b5021e56480870db2285444589fa817b228c3074087810e2bdc009408795ea2bac3b98ac9010e03d40a480e5017a021c57a8aeb1592092c2f28af90aca2bac1e9832b147e016462380a50af601ec44580ed03ae28dc158847918c210dc21885f481eb092c0a180f481c72bac1e9829b072502f657a80870ee62b240ed8639028a33d40a6817700c6356c5758af5010e0f4c19583a51cc205c43c38a3900b21dcc73a81490dc6342400b8baf1ac60c041b1888b034205240438af915ea2bac02c80bd01c5068670981a109d21ea40dd81d083b7050c575824b01e9074e575829b00760e0460540f587a60cac51f8af9188e15ec2d68a17016e28dc333804705620e6c03d8c610aa200bc21b8174814b311c1e9832b10e612dc0d68115016e0d5c09f851301ea138428080a483a328fc57c8ac901da384c1d28e6115f228e45648f131cea151c1cd8f3f1a8a3a7c5d68c0504363a0474b8a5f0b8611a44e58ee1179e10e41ab8bf08377092c57540ed988e28fc1cf8667105a04540e9835681c70f4c1958a3f0ee62b241cd824b09c602dc51b8b39086e154a05ecaeb09c602dc152829b07a60cac33383a9104a04445e5408783a202f45648af9025e222c04340db95f20ac42498482817b050c05e80251e7e07443b98af515922bac31c8c71028a33d40a6817700c6356c072824b1d3e2a340b8878714723c4c73a8c4701b6384c4458b350f2e043c77083ad01da192432b8c99190619ec0aa87391ac6)))) (q (q (ReplayFast.packedGroup 6 0x645758049004210743fe877315922f9445181390b11008657b8aed04ca0fc45c783330ace2b24104401980023cfc0028af51d3e2a3431c8d5b0ee62bdc770815d1cea33d451c84d5010a1bd413081711c4e1e3c5758477031e092c7098c470c62222c1d6804915f23bcc27c84ad1592006407188171a8a05e403187970f4a008428e8aea8043320c0a08d4f1ac6316c58e8c450f521bbc0358a3b120a17cc63881c1005600846028e1b00de00cc52f81bf09ca2e6463785eb1a12244451788ed005a2632035c001159229b2015cc99192e1f24015401995f21b7c27c84d502ba2bb413283f101a601a42438a77103a1d0c5918c75030a02b44e74001800a2bd4546877315ee05743288343000201e43fe8aeb08ee0f3c1fe82c315f2155c4458a15003209c456f83ab07b214341e48949125e113c3608aed0b9e0b8c17283ef01c6205c2fd819304f60abc2a1868700d60f44148800912d501e657a8343000a2bdc0ae84d500f20b8c17285fb055e2bac1e7818f17d2305449681b302f60b0c0888af9103a155c08d408791fe01a203cc00515ee1b7c1618af880d724b43464065828e063c1e9832b017d015e7098e270c622fd202ac27f0562053a026c24b188d012656482da80830f4c0208222808b386c0374043828e311c09440418a9a313a019ce750ec6007c74040239cea0e943d44021864e08ca00fc1c504d207b200ec3f10d8100663fe8109023a198200bce2716fe00ca002cac910562b2400c8a250cf62b243b98017000a006457a8aeb003a00841e9832b010e1b8c0a4801f04be005a00fc123003e06a41cd8a8b05a62bdc07a80a9188d007e0918af506560fb456483a7009a1dd401a801f0a0e13cc1818311012a024c035839701e603bc14c865f04a62d340da402187a60cac11681b1035a0e6c16980f4803f1c4c11683110345007600b80050032015c57a8aeb00aa2b241f68773151a06a4512801d1736006200ecaf7111619ec34c8a2d01f60aac2f981df050a039c05e401995d62be4002801700ca2bdc2b282b90a061a945648af507da08b43898091084e0c3408680290a4d0016564882b000a00645cd8af680330014564888b058e00145648aeb00322bd419583d3147e302405b80ed003a04da00ccaeb1116001400b88ab05550016564882b1116012400b8af90aca2b245758af506560f4c0028b3515ee008400c801f01160e8c51f80e500f21c82010cac9002e00144458b3515ee0084575824b028603e2010caf90aca04bc06d89a30cf500165758af507a60cac4458af9002e021c37486eb02920014145808b0746182c03e872105760fec1f783e3011e236446883ab13aa008c03e83a30042007c00c83d306562be42b2812f0ee62b2451f88a307d2104c59d8be90bce19fc48a80a70845008e57b89a1151612a41b7400582921bac37186e915d62bd41e9832b1116012400b8af90aca04bc04387731592010c57b8a8b179e31044628a2b000a097c00b4005834e01040cf85c7105a20d40d981bb01660014158804f018a008c06383fb07de0f8c24180950fbe0a5c06884a10cbe01fc22e82cd08ce10541798aef046a082a011caf90aca007401182b1009e0d3424183fb045e221c4288ab0808705243718af51116005c57c8565025e021c564825f019a010c4d18a2880872be40978565019a13c428089a315d602dc021801d05620414167404395d602dc1e98af9105a09fc51b851302f600d4598804504a6094412e811108da010c07e8278820b0f1c4728b0a81fb21fc4bb40438af603a447f8043080903e60878a3681a30dcc1b78aef07d1031e57c8565025e069c02085c7035e20b41588483018e0f1a066c0db193d031e24e83ef0d0502ce06687dc8093005c576809304da2be40978ac915ea0cac1f88721106a012457b888b166a2f3c26e8149034d012657a832b15f2005c576809307e21c8441a8565159a2b2405982cb009203444458b35018e15a2068c88b10f5031e4d18471046e2c02059c32b01260fc439088350aca2b34136812f0dc6052428981a700921404278847108d6039408a813f041a0a642a584e1179e117a053c82d035e2a8c47f8b2f042901e603c8905002e021c1fd881700121dcc56480e30be62a3457c8565025e08242d68a9d0f5a1eac32e865f15621a04342888b114219ec50889a304fa0eac0fb88d916ca32f203cc017159229b44558aea80d32be42068292805719d45f885670055012e567824b0286311c2578a8315a20e7a00bcaf515d6005c19583ed122100ae18e824b0286311c57c857b1506100c002813117c1005e5648017144a00ac4458aa080572b2400b82db15521dcc57581430496012c575824b02862b2416d8aa90ee600ac5cd8af68097044c6278ad115ee153460480b7188e05b457a402b865e2b246048acf016e311c33383d315e9004657b8ee11c4e3c4c0088b7f006613a45e24017959220ac575814315f231c40a28cf5029a05dc0318a3900960e94730802b0c72356c0b8878f1c4e021c3b98ac91cea01a47098631014e1e5c3d28d0909d2005c3d48baf1ac6316c58e834f1d023a5c03c8ac915d6012c01580690286092c57a80cb1e7e0e9473a86311cc2389c709814519ea05340bb80630c72356c51c80a71a12005c5d78d6318b62c741a78e811d2e05c43c787970f4a) (q (ReplayFast.packedGroup 6 0x2844458085173a28940968c22812700041978093014e01d4285802908e9029e5ce8093111628540308085144a029c3b585391972054c57a861701fe02b2053caf7020e12ec05340ad914a0c12049c32f00c2000404981dd02e602b457b81dd144a142c447824c815b024c0ee833c812702b45ce8092815b2bdc3498a8b14de12ec053c061144a222c545876b065e01840008af507a62444548824b03361c2c03f852b06cd024e4458a1500c228943b58aa90a360cbc042800115ea0f4c48883fb15222294182826b16fa024c15f844b015a2bec05382a303ca08e2056c5470ed60cbc5278a69015a066c03f84b706ce0ddc1a2829d12de209a056c7c10c1a066a055c28b0f8204f4093819b02d604c403f81bd03f902a6044855b1905018603080010e16092a030c88b142a02a40128af915ea0d0c000888b142a02a40308759001609ac4d740a995ea0d0c000824f03ca078c3ac808507a60a8c29c852b0286092c53d800b14aa29a42d687030e021bf407885ab00fe16e406e836880c310240308af6814f05740af89fa814b159c24040a1911627c2049c15703c608e2048cc6f0e7d023e31881c4811718c4622408595da2bd419b83d316dd01e673088fb194a3a2474583b10e7a0edc0e48c6e80cb17b4032406b901201aa039ce270c621e92032c7eb14be013439682d11e160192037c6ef14be01b63f5872d00d70134785835300cb17a4023405f8c6a1fc202ace831d31014e74087ca809f05c43c7404d9e7e204a025cf3f0eb9011e79f875a8057011c575401d80e62bda00dc16915d500660a1805e802b007457a40138d9e0baa002c29515f1000e50781aa8003004c57b800500022b24399888b058e0132000c00100062b243b980050b0a243428f86c900262bdc1a880151116148c163818f009500563998005800a000c0008ac90035001600a801315ee2be40028ac915ea050c125802b188d00560098af715ea000457c80050ee6005457b8af515922be401583510286097c445882f009602dc0e185c6802b0064203801480972bd41e9822315ed00ae00c804b1056005601580150081012e203882a8087218c143400580062b243b980011556013c40b86290f6a00140dc85850a3e26443c5890d0be6010a002c00115ea00145558ac90ee63172002c3d312720004001804f12a62aac3b98629102e1ed457a8a5307a62b240098af71116001402589eb0d8e2b44139850b0d821e2c0218289103a01ec1bd880c80970004001804f15561dcc40b8af90c521ed43e28af514a60f4c564801315ee014c09f832b147e012a029cac91055013e57a8aed07a60cac5b740119e7e00446088d451a9d0126512871c808f03a402388fe80072b240008003060d010626a881d0649000e5ce80011116000c5128049008222aa024caf515da0f4c603404192a610943b28aad0081001606c80528007004c57b8af915ea135c0248065115601240098af715f2151c0008af5066e2aac3b984d711160f4c00286e90dd611bc027881712a618a424687b50f8a04fc001806b00aa1b02002c04900262bdc57c800115ea2aac3b98ac9009e205c31487b50f8a04fc12584d715ee10242a3833707a6050c00285ad188e285c0b084bd053a01b45e6406b800218a440b86eb0dd211bc371814900262bdc2f98ab10af20aa402c824b01490156433810306f60dc2027caf507a6301c576404995ea1dcc56487fd0db22adc02482e505c6132c125808505f10126564888b13b9000e0008953102e244c0e78af507a62f6406783750006014c12d83f4808f094439b404589c6065a009ca8b0026000416f84010dd21bac237404395622502016ce130089006e55583188027147401f80010026088200cc1d9081a20ca002c1e301ad000657a832b000a000457584c50a15000657a800500020cac17e400195d6001404280190002006c50e877302ba0cac56481ab01561724425401995d6006c00c8af90002287454587cd005a2894445851d0c2e2bb422484b0805b001457582bc80372bd41958001000a00b4545877315d6004c00d881704962bd4042815d0a3a185c28583d307f6251432e8749113a025457c84f9159212e4572804f105a09fc0be81250142100a00dcaf915ea13e4576826507e2037c5c78ac909ba0cac572801b00a900b6002802d057a2baa016c02d15ea001400c832b04ae2bac021888f0a15010e40b84490ee62bd402188a50c2d010e55481ef13ae0bea016caed15ea0fc4132800115160014195846305ca0b8c627800502ba30545754019800a006457582bc80332b24575800508ee2bd41e9832b0c2e00b4010800100321a5c0008a1d000a2be427c831d15d6057426e81ab015621cc2b6802701c22cc200cc02d15f2001457a832d15d60cac28582e50032223c1e984f9063a0004545876502ba092c50680b915ca2fc40d2807d10b6246c5d980b0805b00b45128aa90eca2bac4458af50a3a185c57688a50083205c0f7402d95d613aa015c6df05ca2d52000c00515d6000415e402189a2152c1ef81328003001404280010ee6008440b830880432bb428e8aea80032bd40028af709aa00040ae832b15d6063c1e9824b147e311c023807b00422bdc0ae818f0496311c1e9832b00860102010caf9065a1b7c17284f6803317ec08540018ee600145468af50002) (ReplayFast.packedGroup 6 0x223c01b802a80ef00043728c83011228e42738d090b1601b631886391ab600043728c830112013c6c28e13094a389c3d2817700c609dc58e8c451cc2015c1d287c707a60cac78981430bfa026406189af04ce092c0078d451a9e30440168e6916c2297c2e1805d001a10a403b806d005e0b02036c439087e10d421e869b036e0602006c42d085e0ba40f582e7001a07a202ecef300da2be201bca1515ea1dac195800b14b2246c05084df15be0404451402b8c72356c000800f0dca320c044804f1b0a004470984a51c4e18c43d28ef315f22bd44d7826704d6050c1238aed1d3e223c3b58a391cc20e94195861709d2002c1f18a4d14b2137c01b80010ed62bd44d7826b0656002c52686e515da012450a8abd1586017403f802b13a6066c3eb85d3007a08743e1870d045603642ff8a2305e500ae125807f13a6174c3eb874b0e321c34113802b043901760008af50c2e0f4c19589af04ce050c12380430b2e1e1425d807d06de262c013403795ee3b84256869b008623fc03f802713a63514153817908e6018c68482770b16015c6a787c718221bbc0168e6916c2297c396808700d615447898037070627a404e404387c60cac57c869b101a23fc013402b845617fa008c00115ea050c2fe824b00760b641ea80110056010c160805b00722bdc623801916d210dc21d867e808700ac0008d850dca320c0448af51a8a05e403182771c4e004467a81411a9e30445bf805d00e6022c1ea803b111e003c5298e750002092c57a8a8d1b0a1b9464180891a8a05e403182771c4e33d40a08d4f18222dfc7798af9135e099c1358143048e2bb474f876b0c72356c51c83a50656185c3d4800b07c6296448f84df0192062c0c481831a12100c6078bad066238741e1803314be170c0488af7081e019c4c54039951a0184012402b80022bd400883d505b200ec0a185fd04960cac01582c100f600e2015c01115f200040a18af5005617f201cc2ef05da00e404f807d053d00ae19583d505b200ec125814305de0bb401c809f02ea01f414f813700e201ec02140118022000457a824b07aa00ec4be8a8d0ed61c5c4d7826b028617f4447832b015e2bd4000861707c62be44d78267049605fc483890515ee180434d801b0056035403440af8016026400d401195ea00040a185fd0496004404c801a8023003c3b5800115ea0cac44789af04d6002c52c8a4d030e0e9402e8d850dca320c0448d4502f2018c13b80731cc213a40598e750f522bb4024847700763a7c55e8ac3049628e450a84e71a12162c6a7801118221a4c00b896914be170c05c87bf0f7a1f0c2dc80bd001e00041258af500760cac4d7861707c602141ea8af904ce050c12389a3017e28547798af901221e14057898a817f100c095801a817b16d406c85b7132e083c378406d95ee3b84256806c80fb01f41d1836e81730cfc60040b3801e02140008af50c2e0cac1ea82d915f226bc13581430bfa1b94576876b070e0e14555862906f61234090836f09f601fc03d890d12161c5c160860101aa1202058ca8d0ed62aa410440ad8a160cac57a406f9c4e384c58e802d00dd013631c8d5b1a9e304400b896914be1cb4404806b009a110c1a98bad008e0cc42f48e1d07862e8478640a98db61b5445140a79e2601aa050ca151236247c301402195f2285430b891b123e00841f7860311fe07fc451408f9cd230e401640559cc218c47138e130002361437a8d5b0c72013c25287a509d20e940bc806304ee015c3e38ef3095a3a7c445832b07a6003c227808f0a3a185c5768c8307f60f8c1f781411a9e30440168e6916c2297c2e180870122154405082bb070a0b941de8e751e26342402a40a187f639843188e271c2600046c286f51ab618e402784a50f4a13a41d2817900c609dc02b87c71de612b4445800f12ee154401382bb070a12dc1de8e7500f6342413c80550256121c7894091895a123c24888ff133a00841008f13088a0242043c3ef07c63bcc256832b07a60e94007838706ee39d425b8e7d00f623ec5eb806b1e26207401084f9010d024e15882ce81230adc035408f84922d5a037ce1b004600cc037408589760a9457b86931516127a03ccaf9024a128c20140659c2639d40168e1b011e0784019805300c9015673086f502f2018c13b80571ab605046078d4f182200b47348e7d00aa01e452f8bd70b8601aa007c001001e050c29c85fc80c310fc21a8174804b09645c1400f91160004125800f02860214012876b15ea0d0c53d800a80bf00ec125814316d2226405d844701ed003e197800f111e142a007cb9d0002092c120800f028602143858a7b00921d642128a25060901261fd8616801f0cbc007888f0a15003e00081430bfa00040a18049001e078c0f282a2809314e42fe400f973a000404280491cc20e9412582410c7202446c280a919ea156c641814102ee018c13b8057013601cc27480931e261dac6ad8ef3065e050c51c8af51d3e002c2fe83d314c229a46a2800f0a560b4c26f80cb005a2bdc76f8e69195e1bb45b08d0914be303c02f8bad00c1024e13589ae81230cbc000814310750186198809080a310940968876809300040498061142a07740b980510091017e3968f0b0bd21f1c47d86ef1dca017c77b84c68127024c0308a8d15521dac13880a10002071c385824a8143))) (q (q (ReplayFast.packedGroup 6 0x9ac1fd8c1c801b311c05b866680072bd400086e519060224008888f1c4e003c3b5824b028628e46c285fd000633d40a081770136018c13b807300262a3452980170186131404c8a771d3e241c48289e71a12303c5d78c1116fe022c00680011b0a1b946418089000633d40a0817700c609dc7138a39002e13144478013001e1dac546801114ee241448389e71a12303c5d78c1116fe026c039808b1d3e3c4c5298e750c72356c125803b1a8a2eb41988e1d078600e4019801f14be014c2e1805c801b384c01680231c3600cc52f85c3001a1314789805b00b900360068428802f004c546800315f20044447876b0496050c00b80190006004c447801d0972000454689af04ce09ac0a1824715f21dac125832b0d36002c1e788ff1246247c48d8487030622644cd85b9161d00767898af9095a00040a1824b0006389c6c286e51906022467a814102ee018c13b80171c262c7474f800f0026294c546809b00e626bc133826b048e3bcc008888f0ed60cac30b869b00160f8c47f891f1236007457c8a0d15ca164c5d9821909110076770806500c2304200ccaf7127e283442d8ae508ba164c30f8079044a0a2c0f383ab07c204d4497401780262a340008003135e050c12385fd049600ec16c802507aa00ec1338af90496050c271814b00be02ec44c813305ea060c3608b8b0805004e0018e9f0026005c262803c802f00046c286e5190602240018cf50282026c0bb806304ee01cc73084e90026015c007888f00223a7c1d287c706560f4c7798af90ed6092c00b814315f2351402a401795ee3b7c10986ef1cea25a452f872d1012005c25c8d451a9e30440168e691cfa23ec7728ef71e1a012c16880470be23c1c7808f030e2a128409b828b011a00da00bc00f000236143728c83011233d40a0809b02ee018c13b80731cc213a41d287c70dde3bcc7898caf1a12303c6a2804c80273a7c1e98e610002000c4d782670286091c2fe8ef304960b5c7898d45074a185c00b8c4700322da4009801c802f00046c286e51906022467a8141013605dc031827700e613a46a78c11002e1f1c008800f0ed62bdc76f82130dde39d40268c0f1a12062c0ce8082802710dc11140038022003c3b58a1500262a34013801300560044447876b00062bdc00089af04d6050c123832b0c2e002c1f18907120a00843a64027911e13144fd80a914ed004e0158013098a3a7c03b401380021b94576804906560f4c31c8d5b190602240278d850056384c2528e270c621e9450a89af04d6050c7798af90022223c007876b14723a7c30b80130002185c1f18e9f074a39840158a15135e099c0a182470dca320c0448af90022003c3b58a391b0a1a6c02188ff00fe01ec6a28051004e12fc0348040804f18e46ad804f1c26129471386310f4a13a40bc806304ee015c3e38ee10dde3c4c273805d1a12297c2c5808f16c1004e57b8edf0d262a2c1098a6f0d722b9400985930976342403e858b1a8a02ac0bb8c811a9e1bb44c582771822009c2018b1d00ca0dbc09581f91e25014657c888f0ba6164c3808069103a31da015c001028617f4125803b05b20f540158bdb058100ae0088001001e1dac015805115ee26bc133826b0286091c57c84e3111e092c19580850c2e1a6c00583e302fe23fc04b801a80a305fc4ae402b802200043728049007626bc133826b0286091c2fe800f0ed6092c30b801d15ee1a4c5458a0f0b7e085c05c87a301d61cda00ec3e300762be4271869b008623fc03d886300e201a40c4818080231dac00086e515da26bc135801110922894554888f00920142008c001001e050c2fe8011003a030c262809900ce003c0008af51d3e0044015801d098a00f45298f130c6218e46ad86e5190602240278d851c26129471387a519ea05040bb806304ee2c746228ef315f2050c2fe824b095a0184608806f00b63b82033c00d085101863728c8319ea0504033405b87a6311c030843d086a10e401780b70582016c33f403d80021b946418cf5028201b200ec02b0022000457a89af04d61b94576888f003a01ac447800115ea26bc135876b0102223c008802b0002003c4d7826b0ed61b945768a5909be2be4256801d0c6218e46ad8c830112013c6c28e13094a389c3d28cf5028205dc0318277163a3114779891f1236248c3b5803d1dc2294c5468e9f1a8a0d6c6a783ab182222ec03789df1e250206195800a80d70cac57b8b890d16283422e8a8d127e2bd43b5800b14b2228c26f82a70bc2079c49783c90b9a143c46c40679a8a353a01eca0d11e2247447b869c803b3514000800f15ea26bc135876b0dca2bb4195800b14b2137c52686310c72356c6418089009e361470984a51c4e1e9467a814102ee018c13b8b1d188a0e9473080570f8e01241e98ef315f23a7c0a18d4f00aa304457b8edf005a28343778e6916c2297c396801d007a0234376806b1e2627a406c887511ee087200ecaf7141a000400786e515da2bd402483d306563bcc57c89af0496050c01b806b1e2602044f484f9139e03640c1801d080500de03386ec805718e46ad8001001e1b946418089009e36140088e13094a389c31887a51de62be457a8e9f147200ac2628f1309ce34242c5817700c609dc58e8c4500ee294c0018af71dc212b40378c111a8a353a015c011000226bc13586e515da) (ReplayFast.packedGroup 5 0x92c004888b000e1dac0008af115da208400288230a72002c53088fd054e11cc30b4005800a00040038aed15e21794410876b000628bc4458a0b09be012444240098a7608ea002c001000e2bb40028af10bca20843b58003145e092c57a841902a22c1c616888b0e4a2344004802b001500265788aed0bca28bc46888d5042220843b587050276221411886f102ce064400e861d0c822af4543846704de2812003caf500060774420811f071a222c0008af10bbe2bb400b88231532028c5178c4b001229ac003800a80132bc451789f8800f01d4014850a8007000457880070dc6137457b8af507a6003400140078a3a00045788a2f11162bb400c824b0dce14242f288210ed601240048a31077a16e447088df005622f454e8007151a1f6c55e801d07561d3c31f40078c6200045788a2f11162bb400c8af504961b9c28483a51c4e320c0448d8502c6026c3d28d07002a018c13b80070d9e004457a83d300022bc4576888b145e092c01d814b009228c4472801b008900467098b1d10421dac0248a310b720acc73a80130bca0ef401580d9060a0cac0028e6100ae004474f800b14be101c205840d0b86008421f8439086a10f444080b48033001c001caed0002030457c8af1104200c409887050bca222c3b58a2f04962bd41e9804914620ef444288dd11ca0aec1458167004e006401a802f08da000c2bd887f0a6612142b381f309bd001e0008af115da2bdc5458a2f0046092c57a86e7047a208c01285e51042222c3b583d30656012430b844f001228c41de83ef0b72238446f88bd153a00ac4fa884300162af4061809908522c14215800704e900ae103816f0741008e57b8a0d00022bc40128aed0bca2084445876b145e27fc01880c1039a04c44458af500022bc41e9844f009212fc2628022804f2bc457685e5104228bc442816700321d2a007caf115da206c007401f807e007a012c4dd004a1b9c54c4025945e137405185a4804728bc1de8a310576029415340219de62be457b8ee1095a1cb4053401f95da17940248c131461007657685e510421dac3e081fb02ce187426f8641154a2a7413e401995e21794517882102762214378861d03f630c200ac0150331005e135881b121100560b1808905c1004e62287a8802339d41d28968800b2be4578800515e2030428a83a0801f2bc44928aec801b2bd41958014800b2be44348af9146a0012001c09304fd0006000800304be26ba001c00315ea0f4c1958938800702b457a800f0006004455485bf15ee30243b58a7d0a9a02c4568824b02860f4c0068001001e00440018a250ed62aa4568888f15421b94131891115da)) (q (ReplayFast.packedGroup 2 0x159c04a89ec800f14740058001000a222c0248af10dc628bc003400b8a3a00045788005102a222c517801e8013000457880050dc628bc0048add0a3a2bb2004c88b00022bc400286e3145e002400181dd111600140008af1145e092c0a88989048a09ac00f4009959227e2003c00f18b1001628e8af50006) (ReplayFast.packedGroup 1 0x2bcc5758af500020fb430b400195ea000c1a1800115e200143718a2f15ea00243b28815000e0a3456e869f039a23f43798aed00b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808040400a00000800000100000000400000000a000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808040400a00000800000100000000400000000a000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808040400a00000800000100000000400000000a000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 85, 87, 122, 156, 183, 205, 207, 218, 226, 235, 243] 0x808040400a00000800000100000000400000000a000000810200004000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
