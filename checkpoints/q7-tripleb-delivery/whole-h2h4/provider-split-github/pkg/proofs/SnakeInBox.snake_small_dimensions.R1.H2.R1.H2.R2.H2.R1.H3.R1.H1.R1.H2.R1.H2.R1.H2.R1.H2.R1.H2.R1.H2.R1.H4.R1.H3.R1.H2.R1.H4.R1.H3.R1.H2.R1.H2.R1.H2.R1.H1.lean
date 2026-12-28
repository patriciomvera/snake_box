import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x161ebc296)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x101153) (leaf 0x7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18bf102ae)) (leaf 0x1e62d459893)) (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d479875)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x172ede2a0)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18628c41803) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xda1a432845) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d42a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x168eca29a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x12222408809))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2844e895) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea2e45a835)) (.fork (leaf 0xe619431843) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1141df)) (.fork (leaf 0x1a62cc49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e6f52a6)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2744688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x10216d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1be27c4781f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x104177) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 52 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x164ec2582)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1aa1642a845) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea35462895)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2bd)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x104139) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b63346588b)) (.fork (leaf 0xee1cc29833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1776e75cc)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23646a899)) (.fork (leaf 0x13623445883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c632c61883)) (.fork (leaf 0xe21b43284d) (leaf 0x122894))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2844f88f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e234466851)) (.fork (leaf 0xf21dc33837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 56 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16ced229c)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xf61742d84b) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2022043c841) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61b43582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x16e2cc53897)) (.fork (leaf 0x1c61cc33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1857032aa)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x10c15d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1131c7)) (.fork (leaf 0xde1ac3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc5583b)) (.fork (leaf 0xee19c31847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4e89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 53 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14c868)) (leaf 0x17a2c4568a5)) (.fork (leaf 0x1aa15429845) (leaf 0x6704e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2b5)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1021842f821) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba3546689d)) (.fork (leaf 0x14224446889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1518f2)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x19631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xce595242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ca1d434865) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1a233464851)) (.fork (leaf 0xea1942a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14e86c)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b617c2e85b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be3646b897)) (.fork (leaf 0x2022043f841) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xd619c31843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x112a23)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x181efc2a8)) (leaf 0x1622bc48831)) (.fork (leaf 0xba1542681d) (leaf 0x20230440841))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b875) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45582b) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x165ec4586)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021f43d86d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xce19431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13625449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10e1f5)) (.fork (leaf 0x16629451883) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17aeee2a4)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2a84d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1be3746d85b)) (.fork (leaf 0x13a2444688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722dc54839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722c454889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 51 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 57 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16fed829e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b617c2d853) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x14622c41803) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61ec3582b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ba2744681d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1d432863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1aa2744a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1887092ac)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1762744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f460881)) (.fork (leaf 0x1762bc5588b) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1626bd296)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x1aa1642a853) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235462855)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18ff1862e)) (leaf 0x1762dc59893)) (.fork (leaf 0x1be17c2781f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c23746689d)) (.fork (leaf 0x16224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d234464889)) (.fork (leaf 0x1021c434851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x173ee02a0)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c6a899)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x107145) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d432835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1696cb29a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xbe1742d853) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744a81d) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea2d452835)) (.fork (leaf 0x1c619431843) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1548f8)) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e6354698c3)) (.fork (leaf 0x108177) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 33, 113] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1656c3584)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1aa1742a845) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3544a855)) (.fork (leaf 0x102a03) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x63e)) (leaf 0x17a2d459895)) (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc39833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3545a875)) (.fork (leaf 0x10e1a1) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1528f4)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21742d84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19a324628c3)) (.fork (leaf 0xe21b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f81f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1d432825) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea39452865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc39837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1722a452889) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(finish h)⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14f8ee)) (leaf 0x1de2fc578ab)) (.fork (leaf 0xbe16c2984b) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x20220438841) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x16e2cc4b837)) (.fork (leaf 0xe61ac31823) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15687c)) (leaf 0x16e2d459893)) (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19231c62889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1762744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e434839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc78881)) (.fork (leaf 0x1762bc558a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1646c1298)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1aa15429815) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3746a895)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21a433865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b9)) (leaf 0x1e62dc59833)) (.fork (leaf 0x1021842c851) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x176ee65ca)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23646b899)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1be2844f89b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1b432845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc39867) (leaf 0x129822))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 56 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x16bed029c)) (leaf 0x1de2c45788f)) (.fork (leaf 0xf61742d853) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c63897)) (.fork (leaf 0x2022043e841) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2f45089d) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a23346284d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1558fa)) (leaf 0x1822c456891)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x10d1c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1a433827) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13e2744d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 53 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1686c929a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf21642a849) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722d452835)) (.fork (leaf 0xd619431843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13625c49883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15629c51883) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1538f6)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2a81d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x13e26c4781f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722dc4c839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10ea1b)) (.fork (leaf 0x1d22e454889) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 52 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x150870)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14624c41803) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023045c8b1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca19431825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1181e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10f1a5) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15787e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1be17c2d84f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x161ebc576)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x103153) (leaf 0x87))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235462895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x18c7112ae)) (leaf 0x1762dc598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14224447889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b234464889)) (.fork (leaf 0x108a0f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1736df2a0)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xda1a432825) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da39471865)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x168eca592)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x108159) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2d452895)) (.fork (leaf 0xe619431823) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023846f8d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x154878)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ba1742d84d) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b635469893)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 52 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1656c3298)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1aa1d42c855) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea35462855)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21c434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744d895) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bf)) (leaf 0x1e62cc49833)) (.fork (leaf 0xd619c32863) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x152874)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235464859)) (.fork (leaf 0x13623c45883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4781f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1b432825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622a452889) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 51 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 7 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(pinD h 57 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f86e)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x20220438861) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x120810))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16e2cc53837)) (.fork (leaf 0xe61ac31843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x185703604)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc217c2d84f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1181c7)) (.fork (leaf 0x1de1bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f62ec5989b)) (.fork (leaf 0xce18c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e434859) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7c881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14c8e8)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x1aa1d42a853) (leaf 0x79072))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b23544a855)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x10813f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2b7)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1021842e821) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba3546685d)) (.fork (leaf 0x16224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x176ee62a2)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19226444809) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14227c4d897) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca38c52865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc758db)) (.fork (leaf 0x15229c52889) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 56 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14e8ec)) (leaf 0x1de2fc588af)) (.fork (leaf 0xba16c2984b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2022043e879) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61b435863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744681d) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1722dc598a7)) (.fork (leaf 0xd619c31823) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15587a)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f62f45d83b)) (.fork (leaf 0xee1a433847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x14d86a)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642a849) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021f43685d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2e45a895)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c629451883) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x153876)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d855) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1942682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f22e45b899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d22c454889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1706d929e)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xf617c2d84b) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18622c41803) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x114a27)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ca19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10f1e3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x10e1a5) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x188f0a2ac)) (leaf 0x1762d459893)) (.fork (leaf 0xbe16c2781f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d232463889)) (.fork (leaf 0xde19c2782f) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c460881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1626bd578)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1aa1742a853) (leaf 0x4f01e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc3585b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2b3)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x10aa13) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x151872)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1a432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1696cb594)) (leaf 0x1622bc5388f)) (.fork (leaf 0xf617c2e85b) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a432829) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe61ac33863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1816fb2a8)) (leaf 0x1e22c457891)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2744888d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f62f45d89b)) (.fork (leaf 0xd219c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635469893)) (.fork (leaf 0x10c177) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x165ec4298)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1742a815) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x104a07) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xf21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x12e25449883) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x14e29451883) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x17a6ed2a4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xc21742d81d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 51 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 57 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16f6d729e)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xf617c2d853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x12622c41803) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x118a2f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2744681d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x128820))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1568fc)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc217c2781f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a232463889)) (.fork (leaf 0xde1ac2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee19c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1aa34c62855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 54 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x164ec2298)) (leaf 0x1622b44682d)) (.fork (leaf 0x1aa1742c855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1822f45689d)) (.fork (leaf 0xe21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x11219b) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2bb)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1021842c821) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d636c668cb)) (.fork (leaf 0xee1cc31853) (leaf 0x12689c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1776e72a2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11e23445883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63d4798b3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc39837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1722a453889) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 56 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x16c6d129c)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b61742d853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043c861) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61b43584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x17e2dc59897)) (.fork (leaf 0xe619c31823) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa25449815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x184f022aa)) (leaf 0x1e22c456891)) (.fork (leaf 0x10615d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1101c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 53 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 60 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1686c9590)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1b21642a819) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744a88d) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722d44a835)) (.fork (leaf 0xd619431823) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x16626c49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61cc29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17def42a6)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca334648c5)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x123896))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f22e45b839)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x10f1fb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 52 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1508f0)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xf616c2984b) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045c8a1)) (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1b434865) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x111195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1171a5) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1578fe)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x11718f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822f45d89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41c0c4433f9036329c40c433597362e8460b432f89be31b4270432798160844193432b82b60622194ca3b199628d2188cc05120a0c42193c5b90b510c964fa888b0dee1a8a191cc09063e31bc1e0432197b2263c586431f878a302218ec1b70bed0c6e23d8c0886330bd415c4317910e0bc218ac9050fe20c32189c95713710c466028a7f0dfa1cfa05ec6d501790c363358b2710350c2e1b5836503050c0626d84e3010214240c342ff9466054451c42f1974622e2175c18f10fe1ea43d042e984160ae2173cb7f16622fa216fca39174e12542d642dd8e86301216dc5d70b410b5e5498a97182d0b3e52082ce85ab0fe41fd818285a30aa450e82cf948a0622165c74718090b165ca8b870b510b064eb89db03090aa650c815b14390a9615282a787e20fb40c142a586de0812151c3f707ea060a150c3cb07a2061a14ed085212907a60f48ee8852307a4773428f83d23b92146c1e91dc509be0f48ee0837706ec702426d8376380a134c1bb1c01099e0dd8dfe84cb06ec6fe41cb839637da131c1cb1be909860e58df284bf072c6f8425d839637ba0e8c1d11bb1096e0e88dd684af07446ea425383a2374a128c1d11ba1077e0ef8d76849f077c6ba424d83be35ca125c1df1ae1037606e8d5683ab07546a3424783aa35120ebc1d71a7107260eb8d36838734a40e181c91a3508de0e18d168467300c4b5422f97fe1ee205fcc01017d02f660080bc81572ff4055404f97fa013a116cb870d6e229a102c459089107fe42a87af104107ee08d8c0683d33b740008ede83cf272c4e78c1683c32acc55a818483b72084646881e83a7353c35c8d5083a337340c78dce839737ac3e48dec838b376c6248ddc837f381c3f48e08837737e40d08dfa801735ec00581cf03be36cc0dd8d671aee361c0058db51b3636320ddcda51b46357461f8d5e801707840f381df1af2073c6b581db1ab607546a681d3037e07140e581d10376002c849909119b9002e0058cea837706ec67c41d183a2340a0e5c1cb1a2107160e28d20837f06fc69841d383a634fa0f3cd7b1b1507866cf8d8c8387070c682818b1a0d070e0e18d0883bf35b40cb8d6e839f03740ed8d5881bb077c0f081cf0392070c6958d2d1a4a346468d8d151a12037468341e183ae34ea0efc1d51a91076e0ed81d703a634f20edc1d51a95075e69980031a6907566a0818d1a85074e0df81cf1a5d06fe0e281bf1a3d07160e581c51a1d072e0e881cb1a0107460e881d32122423c66d41d3801633a20e8c1bb19ed073e0df81c91a3906fe0e281bf1a1907160e581c519fd072e0e581cf211e423466c41cf8016339a0e5c1bb19e907260df81c31a1506fe0e281bf19f907160e281c9211a422c66b41c9801633920e2c1bb19e5070e0df8cfb03860714844908719a507160058ce0838706ec67741bf837e070c845908919a9070e0058ce2837f33c40ddcc0119d9002e5fe8cde80130024645800a83730024644800a836f0024643800a836b0024642800a8367002463e800a800f0024634800a800b00146138006834300146128006832f001461180068007001461080068003000460f8002831f000460e8002831b000460d80028317000460c80028313300c5ff8c12830f30045fe8c10830b2ffc6018c0e83072ff46008c0c83032ebc005417f975a002a0becb41001505ee59e800a82eb261400341659306001a0aec981000d056e4bf800682ab25f4003415392f6001a0a8c979000d053e4bb8006829b25d4003414b92a2000a0a4c94f0005051e4a68002828b252c00141439292000a0a0c947000504fe4a28002827b250c001413b8fba001a09cc7db000d04b63eb800682571f5400341298fa6001a093c7d1000d04963e78006822f1f2c00341118f3a000a087c79b000504363cc800282171e5c00141098dd2001a083c6e7000d0416372800682071b8c00341018dc2001a07fc6df000d03f636e800681f71b6c00340f98db2001a07bc6d7000d03d634e800281e71a6c00140f18d32000a077c697000503b6349800681d71a4400340e98d1e001a073c68d000d0396345800681c71a2400340e18d0e001a06fc683000d0376327800281b7001c326800481b3001c325800481af001c324800481ab001c323800481a7001c322800481a3001c3218004819f000c3208000819b000c31f80008197000c31e80008193000c31d8000818f000c31c80008177000c31b80008173189400440b38c3e0022054c61b0011029e2f88008814717ac00440a18bd2002204ec48b0011026e1ac8004812b0d54002409186a60012047c32b00010236192800081170c8c000408986320022043c3130011021618880088107063c00240818316001203fc185000901f60a8800080f70374002407981b6001203bc0d9000901d606b800480e70354002407181a60012037c0d1000901a6067800480ab0334002405181960012026c08f000101260468000808f022c000404381120002020c083000900e603f8004806b01f4002403380f60012018c079000900be0198000805b00bc000402b805a0002014c02b0001009e0028029000d00960028027000d008e0028023000d00860028021000d007e002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa401f8019024200f401c8003031603bc49a832a81df3014211833f192a00743f3881d10ae216c2168c050d72108c0f7832901de10842128ba11736078460b81b9176e2fa41738b1117020cac0b6820b04620b841fa823c884b28f41ae810b06560bb42128846885b1acc0c4442b905a20dc40e44258e9e1d5c3a04421938a1082201c02b006600a401f8019024230142118a890689044e604802b180a00ec211803f007a000c0c587e3080610ac54e847b02262c9c05f4113964e249c60286f1085e06243f18423103a215c42d8c95061200740f78777022610b419a4113947a27b40894403981200ac602803b084600a401f8039000600b40c5847d08f611e4603834508061bc45428a8f13e20b2c3ba8771164e1092217c0f701fe1da2216c1b917762fa45a688fa885711ec6034429a07a06d481f4425924e1f8c60480bf103a062442d8335084a15f41e18351147a292c59b8c16884b0cd42128c17149628f44b38112884b2f145f84423920a24641748c610561048660382ef024110863bb8aa6883b241417682e886af24141ab440783122574510411b980e30f408d4401889631dc2234019803200e4016802906450fde7b88f8287633f440d98fd2875b417c1d64359980e0bd408d41298936168a089c9050de22f343f883b111f502e64f489f1088d006601d803d180a00fc001818b07ee006454e835902522a743698113020602e43078bcf077104a63058c0a82071c4c390812902050ee63f38b27103a02fc1dc801d16220ca40f081ef0d4a0622060c0c120d10eb6060906686b32c9c1fb802b06b2249c49a832a86b3000c01f803d00760fdc00c83ad180a044c36987e7020602e405f801d06b207bc359818886b3302c51a8a3b174e0ff41ac43c5931e26e21dbc495064d0eb660286d3022602e43f38103017e00741d68328876704a43b44175873a040c1d7415d82ba05d44db43af904e20c440e43ad980a1b4c05c81ef0d6606221c1c83d05da0d6a195c2b318ba0aba184cc05120a1bc43a041ef829a053c4db40b98e2a1c8c05c812999261daa062c9050189040e38987210ed103163f880bf903a04a440d401d8206007205cc7150e461da200ec32b0311006605c860b18160fdc089800d003e1b4c05f80c5003a0c2454e80b90166006401d8c05007e000c0c581ef0c1e02e20f7cb270fce2f3c12c8935053e0a4c1ce83bb068a07bc48883b9108a207c0b683c50485096601d8c05179e1f9c593803f00560ecc1db8b110772207448c82e90572086449482f110760e7205cc3f7007e00ac1c38c0b07ee1b4c54e803b180a00fc015802d0006062c20e893507060964001803f007630141fb86d302262a74016802b083a02e449a8a85151e0ebc20389f10759096612c8344870f1004602425992320ac410c825905e21f1c3e28ba3070e22fa1d6cb270fce20741dc83ac883b2a743698383056631741574383980a241437883830fc6100c1658a85151e27c43ba8771074a2c9c40e441b8dda1a8a204c7b10311101e5488a7f0891100e602831107062a44224440195120e0c1ab834486570cac0b289b687ff16f42d343f7980e11ec60443279816175c193432b82060caa1fac27918290fce5878cd116190ed642b885b182d08c60da823087034024286900a846314fc28285630b0d030683181b720c902b663d844e803308c41f98231076a062c01f803b180a1ae41c08c0705260a7c05986d30006007c006860f164e2f3c604847d017e03040628019003a02b418480ab187624d43f3839d07760d1448881ef0772211440f816d078a09021f9c60b18150f160438249060907be01d8c05007e0d1448b890f0fce24d45938039000600b4014818b001a2c4455a81e106ba1bb40f786a30e8a2d743b8877705fe0e940c4881f022e213a1ddc39d0fce2c9c5428a8f075e20744168b11075a27bc0f0439d873a301a1dac231078a00ec0c5802b007e301435c8381180e08c41da860f0fce2f3c5938c090da6182c23e83b716220ee440e891905d20ae4494821917460bc41dd8b6a878b182c60543bb8f8e0d721dccc07105a20ac1ce43b780761f9c5938c05007e000c015818b001a2ad40f0835d0dda1a8c44982b912320d14165881d150a2a3c3ba877107490ed61188381180e1b4c60286b9181211f41d9860b18150ece602803b120a00fc37882cb0ee21dd41c18a8f150a000c0c58bd50fc6249c47d888f06ba0e94593881c876322444478184846308c46048381180e1b4c60286b9007e000c015818b08fa0ec45448c0487630e0c1a2891906ae0ac4605820b043224c45d182f1117e04943e3838786ba0bfc1c38a3886bb27bc1ae43af980e1c643968768875b215c42d83a5066a28e45268c1707532f045f841ef981207bc1e18ba3074f0d4451942318702301c60286b9007e00ac1188a8907050e9642d8855066a0e7e17f8188873b1d8c64e8764870f04240c44385911622240c24345868a30121c1cc05120a1bc439f4381807200b4014832308f63022061c6f70e7d006e00d80c286e7043408588c286d7088c15743618fce2c521afc10b10350d764f6818486b7230c65b88ba86b3085c2dc85a686af24641aac21705610d4e082812b03110d264238ca710910d1e0c4895d136d0d1639f8c9d0e7908c6157823105650ba648c82e88683)) (q (ReplayFast.packedGroup 6 0x302a293cb75181514965b88c0a8a472db460541198232301a290c5a31815147e3b48c068a3b0634351451b8eda301a28bc763180d14563b28c068a271d9c60342578012189a126c7e7164e207a0ebc257180a09346e08d8d1b6e36e46e187791b4a36a46c98d7b03ad09361268d8d1b2635ec0eb450d85de0aea27dcc0512061adc16e4309980a19ac18440ab980a1ae405544f79c72217471d411d823a301a27aca5114aa305a276cb11197e2c22243c4871a4d00f601e905889af00f482b424d849a36ba0e9c1d31aa511862308d6089ab258c5458a1889a7085422b44d1a06615f481a44cf847e312c12144cd8af2159c60a44cb9e9a0f4c7a74457831a0fc422b44c99d0e233c74444c79f32291c7cd44c59d0e2354744420990d208240c484c3800a061a260cec305f63b0225fce951d0e319c74444bd85aa16b225dc60b057512e62268c73088d12de604836708f60ee225ac33b0b92136a259ca43147e305a255c9d913ba0b6e16d8c0a89530cdc28484de893f27645b8449d8da20bc20ccc577033214f2247c9930cc626e2246c7ed0fe6061217dc2fb1262301a115c22b0452060a23ec47b08fa301c245c6d10ec512260cf82b0878719ec0e8c3c31811073e40088030309072e0c58656838b1ff43fb81848377278c4ef818481bb3d341f18f4e8017071424481bb039607546f481d1001635ec06e8d831b1a365a005cd8d039e366c6d8800b1b9512260df8e12838b38947118489038a3852244c1d51bca098c136825b837e38420eac25b091209346d881d5039e3672244cdc7049a36b46d18da51b8a36e46218db6849b07546cc8d7b03af070c6bf41d5838603746c241c3849a122424581d503ae121c0e1448b83a63552244c4611ac5121e2438c071a4a19ec69144879a4601b469244819d9e001c768447f9e120014785447798123c5c1be8f1888d711ac6038fc509023f1a235cfc5153a3f1a234d029165240aa01ec03d20aa16ec829403d807a302a127d075037241da0efd07d001241fa0e7c0dd1b12077c23081cf1acd0376127846903a60372234c4611ac9074e0e98c0488cf302477e83511df51196249830085173a1c1458e8888c3357436a8d5e88bb36dc6dc878d0f16062222bc09f0125110e32f873e887f1994411443d8d62229a21acaa916422c3a219c6ef0cbe195a218c6ed0dde0612217c6b30dde286c09e8184885b4024289900a884b302c5b58cc716e5100e03d807504790fd65858cad16250f062d38c0a8777249c3b143b998120a840c383a780be0c8a1cfcaab155a0612041cc070ece020c1c1c77303110d7e23d844a866b15042a58c1486531d14602420f841e024a18bc5090a16061a179cc0907860f1c6188a9d180d0ba64e489d3031109664b18a7713c22e0c50c417f943a32f450f4083980e1d9c07c876280ff01fc04184fe82cf16dc24d85ac825709dc0c3412194a6295c0c44117963e2634585410382ce0cba059c50b02ce1382036c06d181100e63c78791182d00b6355873e805321bc4368c16803300a400c860b181500ae4c58184805300e4016802900560c8a01fc6f314e100f68298b8920a900ee46b88d1182d00ae59380190c1600ec0148c05007e006401c802d03160c5c54e803d121e245c604860f0fce2f3c1d7847b00562154089881f030a0d7409581170dda1b340818259126a1da41ce87770706213c59c8b3507860cd41d3402b80322f3c3f383af180a000c0c580b30da23014482802b05d20bcc00c8bcf0fce302401c8003005a00a4081839f16222ce41e18351059e0ca2059c929070a1b445d1810302420e7c5b5403d862e2a7400c80b3007600f4602803f0006008c0c5833f18120d7c30787e7179e24a440e885710b611ec0bf86d107720d121cfc18b001a078437689ef0ed2106c3b88b5d073d0d7e3f380be82ff1f9c1d78a85151e0eec19a86c70d9a06241af818503c2267c4d0810d16d62c445b98a25145e2cdc4c4817f182d0ebe4c68ab316150d7e0c281e10fda2c2a18bcc0708f6302200cc039005a00a400c832285cf1acc60242e1931a26e213dc3c1181108c671f8e5482eb3a1c13d8e88827f25740c4411f947a326451b401d823e301a00cc03b007a301401f80030056062c00c8c0b164e0d5c00e87e7017d00760a4823118162c9c6028a89070e00744948a9d06ae0cfc368813f01e60c6c0ba88c3117204045d3818903de28ec2dc849507fa16aa118cc0708f630220a4c3b7181504fe00e813f131a26e44aa813d031203dc51d40f381e604340c2413f827e05244dc4111947a326c51d410992aa04fc0c486c9146500660848019180a00ec01f802b046224a436881108463301c23d8c08822721543f087a3103d04465d187c5117222ec18b888d02560ac448c8b27067d0426593801902261b444948ba3153a062c0908a3900060bfc0c48109117e22341ad8c050ee200ac01f803b181211ec1ce87690de204441d74121974627b41ae83850f8e22e2089cc0708f63022082c6a506490406602810502021cf2088c919056103be3ba886b128100d6088835e80671eac3d04019964e3014015803b084600fc00c87e7017d00662018029006600640898121153a30240158c050076108c01f847b08f211cc01a80ef106a20ac40e40ef884610ac368839c806b00d401d802b0066) (q (ReplayFast.packedGroup 6 0xbd408c468f9f223e82070c0ed01c221421a7c34f0ad51a361678a3886d70bbc1b5468b96362c9460b4689849a1a1e650881c8d0b3fc4341d00120251a062dd85b30182170412d83ad04d919fe2828c148cfb232c0c4467985ee305232ec44d18ea112232bc7e10fca0612329c6690ca5195659389ba8ca72c9c328c9bb197626f2327c6ad0a390d0660386d114720bfc1a0851e8c9b232c36488be8c971aa428e4649855e314415a46478cd226ec076881c8c8b0614321c65d039519063e288c91181144e28d8c990a25101e16882cf0d6a101a31fc6670ee60ca231ec2cf0312257450f463b980e1dc4363851e8c7316f429041998a92066231bc9631726286231ac66b165e26e22b2c5650a7918ce6028a890cd6301435b89110b0518c6482863082fb301c177811882f705ec0be8b0c8c631f8c47d462f8cc2072a316c2ed057518ae3f787eb030918a633181ca8c4f126424b818289632adc2588c0a8c4b3014359877105b913663f888fa896b1ae4602422782d6156c19d84b518fe1362112c227044a060a311c3330ad5188625784ad030507ce0f981f5030d187e2db85ac8c3b2abc558818488c3403423046179fd63ffa2f1cfeb1ff50a367f08fbd051916be7ce8faa8b573ddc7c745a99eee3e222d3cf531ed1091e1238f3c8b4b3ca479e44819e523d0a23bc48108ed168e7468ea089833a34753447f84ba39da234ce631ced119e7318e7c8413082472a41b3836638c2214ce191c6110860d98e2a84df3864715425f84be13047aa425f848e11fc79f42478842091c12f826f1de510862338f2a848f106c12385af1d71106e1d285ab1d450e961a185a91d1d0d0e12e85a71cf1097612e85a51cc9099642b88590749097610485a31cad08260df82651c8106fe0d9825d1c5906ce12881bf1c3500de007800d03160194185803681df2a140d98420800f243c00380ee8407218c1018208861f27bc354818d11021b3420d4105831a1b0c082430797c225ba02bc30f00ad0a762f1834283a7185c18341c3838636a40e984691b7d09460e18251053a36aa01ec4290079173e21485ce8b7716ec2e7461ba00a406230cd007202d185680290168c073f9c7fb45fb9fce3fd22fbcfb5052117d67cb8fa68be73e547d345f19f2e3e922f7cf951f4917b67b88f848bd73d247af45e99e963d822f3c2691e6907a675681e88bcb3abc0f445e19d0a3a622efce831d3117767428e9a8bb73974737400b801639322ecc00b1c95070e2ec81c31b0117666be8d9483bf41b40ef426da0d6077a131d06d20e1096e835907083ab075471a423783aa38ca005c1d5001638da0ebc2371c3907562ec825b04da098c0eb81d51bcd176611b8e208bab08dc70f41dfa0de077a060d061018100f6828803c8b9f413c01e44d7a09a135a2e0d04b09ad10a681384288b7740942144487a046121a2d9d021090d118680f846088d7407423042919f860a42147cfc1051d0ec67df83b108d63f2a1d8c3b11fad130679d847f88ce3c9a134cef904d1099e77b826684c33bd413044779de2097a233c26f08ee11fc77784671dfd11fe23f8f0c88ef11dc78d41e99d7e07a2129cebd04a5092e75d824a89033adc123426f8b5e09bc2408eb509823b12240c4811da516be74f85ab9d1616a673a85a79cc2169672985a39c7a0996714825d837e385a128cdbd03a506fe23481bf04ca09746ef8dbb04a106fe0df8e0a88d3369c14ecd7d1b21072668a81c8849f344c0e441df853a077c127907a83bf077c841429d853a11a4127907888d3077c8404429885240ec2349030885310a48224487890e40e4234902e890f10a4821446188c240dc234902c88c310a48204291852211ac7e7429187623f6a147c28f08d63f32147c3b11fb10a36146846b1f910a361d88fd484d309a414684671e0d0a3623f8f1484d311dc791426784ce09a42338f0484d311fc789426788ee3c82130c26104ce119c781426788fe3c42130c4771e3d097e12f826108ce3c02130c47f1e1d097e23b8f1c83d307a412f84c11d99097e2408eda84a70a4412984c11d95094e2408ed884970a3c12584c11d91092e2408ed6848f0a3412384c11d8d091e2408ed4846f08dc13481d71bc6098211bc1bf1c1d074e0e9826704be094c6f041d3837e38320e4c24b08c2074c12381c9046e121a242ca9d180e121460442e785ce0d12084c13d0211127e2dc85cb093d0c6e4c789950636111a107c18d016e083a2d0c2c302d609022c3cb110afa30220abc18f093205840ab443f90b210fa2b3cb210f6e2082219c18b086500ce0c780328207142c081432d80020cc424b832c8753063c0d1817702ad002600483a8805b301437a802c8a1f063420d4325831a0c92182c2fb06090f5e2b381b50a1e0f5c2c342cb980a1d0464a82ca8b3f0ac462982b48b37302c2d48c7b0b49046e08d801c8b3316a460545958b42302a2c8c0071281163e00089528b1706d45a34589836e2ed22c2c005131106e60dc861c8b071cfc602457f8e7a30122bac741180915b60cb86ea8ad70004196456980061a522b1c18f02ad12460d98490812706340494561831600da1b1c00506c506460d081908abf06d42c34539831e1e821dfc3bf181114de0dc8be8878f0f1c60443bd877a302229acb6f181514ce5b98c0a8a5b00245f8452b96d6) (ReplayFast.packedGroup 6 0x1b940c447638f5a14e229ac6770ec50b2629a8c0a81eb1f7c07a87df180a1bdc37986fb042e0b243058c07005e11ec60440f5981627545d18a3901ea1b446038809043221dc049823d180a1bec1c28001181211ec0b18807030520266058ba3179610940f086fb1809201e032801c90072e4429b46c183721b0206fc0e901be21423eec1e10ff10b2604989d50c1612845e581e10ff208fc11e87dd0592058c0b681830002123418644a18a42024c25046df84461b7a3fccb870feb21dc3c747df94ee27545388bcb1816184c10b87de8943128425181828fdf1f7c3058c0a805f007401784508fdb11ec22847df9816148464183c08fbb0b0c11f47db92c618d2268c4d10bf51dfe7cf83b18efe3eb41d84359980e01ac1ac47d980ea01ec11f47d7811a060a36dc8590db51f564428883030901de6dc8db70262301439f8c0680e301c403b45af971e14da1f0cf4d07c23d3a2c7c39f12b6163a1eecf4f1e9a0f7460443e187c23022146c5af051900ae4c8802a80ef01dc11e47d394f629c23e8c7690dfd1f3e3c58c048f9b1b2446e87cb917e329445e47c18a1605cc27e464b90ea1b3c32547bf833606740c1437d86fa30223ddc66b1232206a3dcc23b00e6090239bce73099239ec74846858cd61cda0fac5b30efa1a120ecc1f503b100264998008825709d409547b787de16f42d647a590aa1f1442747a3966a2cdc25947a19816175c108859a8f3f145c092834088cb172419c8464897f3a5c25f8e731cf503864dd86e501c206221d9c3b3180d1e763f2865f03951e6e2e186a50311146628c8c148f33301453f866b0ae91e5e3f28432863b291c18e47958efa3fc23c9c6b303111e46443878f97462dda3c4c6ab12b60612398c48515321cc4603478792061adc2c1478592b62e0c510478382c6136a392c3df18290d864c7836086233014335831080ab07ec02a81188acb301c08e811b016a017c18b453f8a7e15921c1c771070504a660585b702511c2603b807104710d461a88c088d3716e436f4681950a2a3c60b45f7970e1c2a2eac7091435093e127868089a31a6c2fb428d8e4a1a6c1464461849e1182235c24f08d50ec634d83b088ef13442ea43a58d3211da130c69904c1072626881c9074a3a9a133c69904cd179e34c85e68367072426881b283ab13440ea42478392134434c824688ff13440e4847e868713440e4834284bf0724268869904be3da2210c1c909a2108220dc4d10392106a3c0c1c909a20e94750420989a2072410441bf89a207240df425189a2072412841c389a207240e1425d89a2072412e8e7c8bb7002c2ed45bb849e16ea01ec24f0079173e12785ce890f093c24345b3849e16ca301c7250c0517ee39285fa851f1a6c14742918d363edc148477f8e4a3f8a3bec7251fc91dee37a86f903091de654785368edb1bd437c81e08ed705e42b1475992061d623b4c1a3034e060a3b3c187062e0cdc26e4765830a1d444ab8a188ec71bbc3fe862e8ec306bc0d881828ebf301c06a867501051d3621f866510b21d323acc9270ff623ea3abca1b197628723a8c9e513ce06123a7c8230e9b328c40e474b9d0e0a24744474986a228f23a3c613179a167a3a2cc0b110e2e8c295474397461d063648a368e7f36e43bc8db68e7b18740c2895b15b11cee0d482ed056d1ce652280f914711cde488881a8e6b072426881bf09ee08c2399c3cd079e3052398cc0904ee09d41dc872f85420d2c1e3465b8ce2196c0e5472d89963d04395cf251e5917667ab8f5909963c942d24237917632c445c41d78c26182c212400b89a2176411b8e2703ee075c0054237846e002a0fbc1f71c291c967ee84b11fbd13466ed816d1bb9093e2688c0883930724337824e8e472a4460241d783ae0752331c663091e05544dd4721833e1c762b7853c8e0b1c1433b86288e370ba419144f98ade13e202ec05d0032158238cc15b029a28ea38bc1a903562c2a0b2c165029e28d2344c8590fce1a2238acbcb15522dda387cc0b13d21c3228bc51f01be145a386cc0b174614d231fc63f18091c2e4b286b714311c2664a8a2080b7006402d85608d9715c429e40a989ba136c054867e8a1f1b2c2874361964e0d82380c1a90dff0bd419546eb965e1ed419f46e9965226ea373c66b164e123405f4333866615aa372c9bb02aa26e236ec7e70db914060c281c50f8214022b5c34d0ad503ae022856081cf03ac073857e873b301c368839c8dc721543e288508dc30f640c346df8bae16b236ec8550f5e07fc64888228db721540c446d997461b4451946d78702404a369cffd201d170e74388d91d110dc62e181b8838736340e1436d86e20db434e46c59e5a3d02116c7af122208b20fbce3903ee38ea361c68b10391b0633f84e28d27062c0c1450183c21a4a27ec4fd18de140235fca450d8e28e219ec96517fa0cf235ecb5516a22c2a343c687103d1aee12d826c8d73397c73346af82d608ea353c5b90b591a8655986a08d4b3a1c46e8e8882433e640908f9a824b22fc09288b88d472c9c58546a192ae163a34fc2e505f219fa110c37b06ea060a10fc21f0442060a34ec213042a060a34dcfb915163eea34cceeb12ca3bb233fc5070cfd1a5e5d186d1093a049445f45358a4a334429a46958a720612348c691180d07f60fe855e8d2706143d285388d23)))) (q (q (ReplayFast.packedGroup 6 0x11401b492d82c2158a490c16b0b72136a48ecbd70dfa23ea053c4db014e137a12fc8eb11e635ec79c825e923705d473949199d26397c234490b96421fc4585490785023052338c6710c851306260824a9203058c432489d963e2aa4585416f92c622720acc16f02b2158a47ec16b10c923de82d8ba720b923ce7b189dd1ec912fe74084be828f0d440a38232850b0a24142818691e3257446648eb9c9e086472848e9981616dc1f785208253302c30383ef0251239e7a689c91e9d229660588a50b2923962718c4b09bd07d67d081f491c71e5480045a38b460e92470c2ef0c91068e0d181a705a9235e51b8cc9146923561fe844691a735ec6038da30e7e06fa128cd7b04a23012468c5351e89233654486b7142d07d620f81f4918f26344c98184916f05ac45ac2c3115b12d411d48a599020f0213fc2a104fe1cca128c25103861cfc6d248a38896111c54589f11441227653b8a20864b2644192489b9622330458747898baa1e240bf4897894a238c15843a98c420ea2400c8010a7106b60d281ad05a91226161821709111d4622a8750912b061c19c83008c5f1bec317489384963a44752488d842e182c15843b187623fb243fc87f0a55220610582b88c071adc440417982f2055a125c60304950e9630183a484a7180c12945e58c0617920f4c60303d1091e301824684bf180c12f4881970e286243fccb30a4d21ee3798a7f14e121e617682ae80c7018c2b0478f93d21e3a437cba713d22dda316c2c30c5921b6594866b0dc921ae6028a890cd6160a348cc0700d61a42434c16b05861a7404f823a8ec72ab43b146b982d2142c27040a39d2a12fc26486b88143028c05084e090cb172411d45b58b6a06e2431c6db03b5213e7a68f4f01ba1b822b9c851109e01b42b983bc909b035406c863c9093197c0c24845800a0622040c08109c51e4e3c982d08efb29043be483d818e032c3f087ab0f8e1872139c27904e63052008c01700220b522c3c56f0b0d20de60483c71862074241acb19166a2c52418c87f11020612417cf4d05d23d3a413cc090af601ac1de48238df60782294c5190a522c42312cc050eb2323431246039d66129475841d58c0607544108e2e83ab075472348219c7238ec62c8e268d2b1be4317461d8c3a1a5240cc0e90311022611d80890479205e62d8238902b0bec492832a902726443214811981201ac23d83bc901f1aac28e48099466330c51a47f988f6088420047f585861a74158462d841618b23d6c9250de2147a26ccbcd124a1bc426c47858de223ea33dc8550f6220820a8c13d0f0a2e0c0a88793143101b633d806d180d1e5e603891f0eea146a3bec9610ba91d4622f8c14819b1d4406647598eb230123afc0ff0f591d6635987710651090e1208c3b04851cf674382851d111c164cb8999070917865c186228bbb17842ee8e871d1239fc6338e7281ff15d407f85828d43085c15d46998b962e0c3d046239816148c65b85268bf7058c1d4458f9e9a27447a742918522163a130c2910bf5092e12582608c070754724458f8efa180a134c77d1fe5099e133869904d23cda2bec2671e6514d61338f30851f3ecc14745198afa3022252c919180910b65c1873c88530e7c31140cd819a163a209c6f10eb110461ba83ed0665103e4ec87f880132cdc00443258fca1c1214fc0d30ebd0a4e4c686a0823b264c29a40b58cee1e5a03ed009201610b428c407b84321fa447882ae80f311dc21440758d561b3c192406f980e02d408e402f880a01e4037840f00fa12140178075053e047454c8c09089e0dd41bd869c80eb00bc03e840f082601d403d806f00f210142428093082208fc149811d1532302422784a504411046305843a805f01f4207841300ea01ec0378079080a3024208802e894326644cb8184805f202454c8c0701262754604848514c62984532802f0fda0074110806d094a301421d864b09422e1c3fa8ab303c20714317480d964e1b92404c65d1811201e4b18b1f137112960b1823c882301f420784050cba2a64603807d0822103c0378079080a0864242844d153200740328215042e302c5d18bcb084a084c34e84a5044215aa2abc5570aa23052292cba30a491fbe37e87d99246221c318441f9f620a3a1b6c1a7069f019c2b040f5858e0af460a407d81ea10442078413083e01d403d806f00f210143ec89d51332265c1b68c09132e26644cd89d500fa1fbc64d86cf0da228f40c28c07031e024c4038065030612541a7480780fa30243f786d1180e11ec00e436d98162e8c3ef83850d9e0db23ecc40500f201bc03d8075083e104c20780f500fa0df43ec860b08911f6660587df0da21f6460447ef8fbe1fba311c185038a1f1c439876280fb086410b8c0b13b22e8c3ef86cf06da0df403e844886db302c660899903c214aa07ac40f0826107c03a807b00de01e420280f5101201f41b6443b900e302a1b6c219042e302c60289d90e1a283c509844906da0a56593866b137101f610c8c650c260a5414f8c0b100e08e44ec8ba30fbe01f42958a3d0d9e1b4426984b103c20d4408e818b0876188c0c148099812101403c806f00f601d420f8413081e03d43ec8405083e104c36887df0fdd1f660378079180e11ec32e811d0c160a4c60587d9100f27645c388770e191f7e4ec8ba314711f764ec87dc8f5b) (q (ReplayFast.packedGroup 6 0x28ae3598a2a807336e401c8db6947b03fc0c44a3b85d226da2d2cf3918123cbc2d28f411e4a132c4de48a790e219f4453450d85861432136c5cb1706148212dc25b04d928562428446915b1aac50c48619186326c32047378e6e267242fc85f10c2305a3c3cc05151219843c346b58b9622b231cc06d07a60c8a2b6c6b50d9215b21ffc63919060ffa507cc830a4127961b387ec938f070c13749919eb6228a4c2c3f907f627d21ffc3ef07fd25d62e6898490032ab444187a70f8620024a8c19512a124ee79285a49233397c7338467123124e67c98fa08b4b120449d8f390b490eb680783ac8f4312542dc87a0874b397c1a185a312360e921f4cc97143d0f962e685b10b3509fe13983e907c909f613f827d0e6524c625a817e920f035c0688792901f1bd440748699d0e3a241458906907b12543414203840638e23c7c19b12611c565d187148e0b2f2c382878e8ad70fe42b540ad94f602b21d4c22900260ea231bc015001a21a2066c0c9019e033226cc90509b117ee06788891079179624c82130bf5099e2f2826683d307a413345e78bca179a131c1e90bcd0306060826284b7030412d45ed8c6e17b249bc6371f01228e31b8f7e83ab075449c42539d56094a418ce45126d0ca620088a282a30ca46024145828a0542280c8310a0124f650a8c0a926308344e3487392ea3012436c93d1809213606d884c8f5b151c43645b58f5a301a232c025004611922aec55d0b691d8e439876291e71aa447948978432225a317c9910c5d14a659485288823125c208429393ca0a4a117c16d045d08ce1a882328ff3067449841f59f2207d2111c223141d190e339864288af115c3fc413380be04cc0fd499b8b721482107c09f041d193e367864e8f0302c44cd45af951a16ba316c1950c590e963c083a485a70b4c3dc4463924621c447d40ad88c602b44a64a359d22130222bc0b708ad0f961f2812a94630624518823c853f301c06a829e94630014095424b87de08120e4c1c904951e1e3c38c04937f26fc65f89b691030b0c4404a2f8dee1bec0c24a2d9532169a363c6c70ad9146e10588e08107301c1c1851b01051abe2dc86ae9457291450f4a258462119a50dc36706bd28565db8b7d0a4d00fe5e5898f153200fa35dc60b142911ae2d9846b0d75250653d86f31281285611188e092773d6449d4a0f8f7e14324b5c7fb12d528362648e90922b11642274779976e2c8c48a877886530e0c218832889af36e40998db6875b00f423580c109ae098c1d681de9407138c62384dc932f36dc09a899693fb068442749f988ba091a4fac7bf05610bf617e8118857f09a480042bb857e0aea071c0e30b0527ce7a089bc93d70b9434e82ba93c705ac2ac85c509b5246648c81751d21277e55983850a1e07824e9cea904a516d62fc845f0b69273e721893693972c346668b088ecb1a743b245e198162aa42f049c9892a24824e3c15f0ed5080e1018e3a937b3d5c49d43e587ca09ca10ec21b043a060a4dacf7b1f1926ce11e8c45047d26c61188e68935f2b445678a18935b08c4234458f9e9a3d3c2c789cd182d26ae26b83ac93533cbc7a049a79eae24ec7bd43d99e9a0f647a745d98bb224ea4a4cb83129126864a180050f3524667348e730e6e39ec48c499f97062dda4cecea50495266e04b8092932f04dc60a4279841616fc13c85a08b6b0b642da441b88360e92341c55b1241093e30a87950d06093a4a8c2c3042e25424cac6671375262e161888c90ab21543d8881e9313062417d87a4902719cc40947838b721e0a2d3ca77131e29c2123c24704be169c4c3c4cb1e4926162d88598930716942d34085855e0214158498181d215fa2b0c06d0ac125fe0f0842492fb163426d497b96f60ed2361c3b50d85158e0b1856292f30bbc157497796f60b224bac6650ee60b2a4b9c6ab0919136644384d892e3222429cc7c70a7125be3358b27017d25b63f38b210cf50ade17182bd056d22161c182ca8e8329143a0480f910a203a4b5cbd7124623ea4a5c8590cca207216ece271295038e07182dc92d3086444382c30561258623a8455089525561678a3a8fef2a4453d84488ec71fdc3e3876292a708ac2ca480f8d9e203a4a8c2f50975252e210894a929f0b3c359817e926b1bc437e8934929b2a4453d844a82ab1adc0aa473b84161cea35dc03d09ae1aea4a5c4f70461176679c8c091e5e3d042ec450f8d56143a4a4c9631431251e3be8792928b256c50c49439d0e0a14744429f87060a7c33a851b9932146a4a0c4a1127f2a64538476582be158a31ccc0b07de18e20b9c1730321016654487648033006402c493d8df619842c148f79196232431e48f390ea143a35dc0c1075a1aea2e0c5c1075923ae2e58b8309b51cd64758d7b0e69093e47b824e8b4f23cc2d341c99af623ac0e445ed91e617b21fbc8f307ed06ce6bd81b2848f35ec475824688ff35ec475847e868735ec4758342884335ec210441b9af623ac20d47819af623ac3c042099af623ac10441bf9af606fa0e1cd7b038508c6475823084bb23ac6bd825c8bb723ac2ed400b91d6002c72e8e70818323dc06043ad91ee0eb249dc8f31ed924e64758e5a926f23ac72c463791e63dba0aaca890c6d039e07382cf0312055450f405980b2158249acc0708f6111a499c47b088d19f6464867c9263) (ReplayFast.packedGroup 6 0xdd41bd821f06ea08843df817893672c9c3f383f2932b2aa409c493f878e00c41de48bd920a22f22acc5591815246e5c58b8f182d0c7e604831f18660f1a29bc9170a6d24662528905056903be5248a9501dd104e5e684128f8711ec3e145038a06313c27f40c5964e19ac062473b894a1cea47ec48d164e1a1240bc45b08a619fa19cc33914051c0e0b585c9102e23f21ddcc070cee1c0c1dd4575980a061446384310cc21b941c185748f53068404e46858f521a1234ac60f0d2917f6603847b00d601520dcc5fd0371142e249860f06f2142a34ac3791265073e4c981cf0d290ba60c482e913291c1e4ea870691db11ec22745258a4a302a435cc090af601ac43588268fc724143f1874c917b1f8c33d45258a4a333c3a246a386a20ef2196c34d0659170e05289b288c31fc435140d381a2034c1744139963e0fd2096c139025a076a1ecca3907b228da1f5cba71746165219ec47f0b86168a19bc33d030d0c060c3833706010f9e2f1846084ff03fc36d427584ea09dc13f83e707d6061a44ec18705420d2c41b486b98e20efa434c963078b2c7c1e2434f894a160a185c18306161da41a740a39cce3a04051481986fa263c2004419867610623e1cc070306019402a4173862e061c09581728f330134223461d818e18723c9c37d11391d3e12884771c5e273c734825d141a0722392cb211615148660585b9092a1482348cc0708f61a4207ec9250d2d03de07b80fd0ead0bf61a18a50816f301c05b82fc8dc33014544802c8c63301435981a487bf0f7c2af462b95321e4a2acc8870a5513063318188807f29fc4f4803e86e315641b842318bfe181460a41c984a211dc71789cf04de08c448c8e5f0686072448d84c08a9f153c390450b8a921c82011c01f0042008c25b4471980e2e9c368834088db121423d863a87c719a43a743d5824a1a3202bc37900ad0d1e04e834b077d0cf618b834b0a0506966028a890cd615fa074c1690a16137202bc7f1180a241402b81a510d619ac35982cb151219ac4828c0708f601ac2bb849314fa2ca42a38549017e207438d80e9068d04064e688bc80af015c60581a5110e301408089270c61052e335881c821f2a24335810f12ae052a087c6f5120a18ac3bd810f1035052e0a589b88333066443441a580ae302c4438101180a1db45d1842483330f541ed4057980a241402b849b0aee181c3f88199035214f459485470cd62a244b78315005a043419e88c712ae2574323877b147902761f186e08103275449f405780ae301448286fd03521fc46028a7b093615dc30481990a7a2ca42a3898f0291018e04084da80af04043f881a9180a19ac02b8c05124a1e1202bcc051512301c23d85770936181c29e85450a8e06640d28a730ca60fbc1ac844b00ba018c04e846d009e015c238409584f602541de467986a20ef2329c2d514e516be6058ba30a4d169649288870f09145e1fb85ee880f2cb42d7427d87960f4413e43418a2e0d021edce871d120a2c4a1828107b61c92141c2e30cf109f6141827c87b30d4417940dd937a16941ec80dd1286168a0b7c9d51716290c0b743738db62072080c101179a302a0d6cb87080d04065eb810082933014435866b0f321acc05f881d0dca2062014ca43005104065e684a715162a34602890506f21f0c5818577035a14f457487f1150a301c23d806b11da25340cc85470cd625bc18689b90ca6255c08086b30ef615fc0a480f906e52a36602890506f21f0c5818577035a14f457487f1150a301c23d806b129a06642a3886b12de1acc32947db95121f6a4e0c96d128d194e38d89c10ca604fa545c379150a301c3e1847b088d2a1625383790f862a142bb8547035214f2442cc050de2241405f8884950f0d2c0c34a8586f21f0c59387f10332301448286f1151219ac4398625017e062458186e487633e7c1d883e8910b30144828884947702fc51d4a838116060a3c2c9050f09149660588870a4929f60d4860f0a7929d6030827a8f3f196c0c44029947e0b3c334802883df07bc08f433d9512211214ecc051512105404e833d053a11b2369c48508f61e7a1f4cff907021b4a143c407059e0fa2141c2870506061a45ec9d1182d22ee0b881f0805300a440e4563917632d445e446f8ba6173419a429d853a11ba27ec4790895086e0fc8190824f049c09d88ba836b06d425941a5834a086c0bb8562813705c428584fc8123024404d883694e711ec22348458cd62c9c46389b88f8718345e68c0a8f4f3a44129428591b22114142461d8f861e9c30e47b381a61ecc4534a6f980a199c3b985748f0f301437c878694bb094452e4a6d8da222fa535cbcd0fb9233666188cc94d33d6c2f64a678b4613241d24a619b4a11fe1d2847f0992168a52fc219057124864b1892094bb01e44e746a592c6270a101c6a50e96080a52dc47b097129664278197105d295e17d86488f271b4451c46038c061e4a4f9cc091e72132c4f94867859e219c2594a2d890a1f7a495c9230ff628b2296ca97174a24ac296456b86ea15aa301c95d0ba9077e5448602818303040ef4a55931e2f5c5864a2d92062472383cbd70e0e28b2529c92310e221824cbc9971b71294626484c0853f034c14f428f9f3e0a3a527c2ed1101170e2e1845c948f15f47a249fd93fa20ba430c7c511922182461cc9b1185))) (q (ReplayFast.packedGroup 6 0x566048017002a088440548218926239203cc079139e20c4410826e955f0bd415740b381660c02547ca251126223c4e3c175138d293e6038da30e7e1082526c9ad03ee11a2525c195149d211e035884690cf027441b485f9486217c43344438ef6241422144f589ea1b6a46bc2cf11ad16262c48a4d149606222b6c9110ad92a0613789ac94bb0fe43b0836a938f39cc4d649ab8cd629fc4dd499d89c231ac26e41c38386273c4188821138d23364d586528bb7385427b8a5c82ab258c5c988cd02a907a62ed81e8836726ac0d948a39eba228a49bcf5d126d17b67ae85ec8bd33d6c49b457d8afa17a24bbc57d1e8d14d629a85e884a73a4c129488f9d2626720eac1d51cd51cd60ea8e6c8017075400544678e6a119a234c73508d1094639a8e6880f3094403c447784a211da0e1c1c300f11cbe3978c0880c70e2403147eb8fd6223a17ecab7181508961128c0a82f31efc0bc420984120bf230ec8890c391fbe5e887ee85d71f84175476b86f22aba08dc217023516d64bb8c0a89472a3c605420d841a1daa108c47b0b69026625180988327125410841578326055a43fc87f18150b664f382d890eb2c945de8a810a6d1676258859c843b003c10e40bb819202ea0e7c0cb039d193e43a864e92b329044b3811083d317744ac81e8951b1f9c533cb271796263c58549ab838611da3c1ce7309922a3238cc7191482287a2c0c8cb0d8d0fc6249850286ab128458a40318062061a0bbc2c306a9055e0bb8156869f2a24330834e86870d0c533420f87e2083a05bcc0708f602da031c2a1071e018a241c303090616022fcc4a30f05165e2278597089502de603806b016d11362fc845b0899130e03b84d709861172300ca77137515ce36d857287cf0f9c4d544fd86f2180427e49538da22a64519465592a6302a2cdcc0b042e166a07fcc050cd603fa102c8c70ca9046e10c870c806300c4020811a8027004c00682a7040916f62de85ad8c0e129c2d645798906095e2bc825686630cc426d45f7807a096a2e3c9d90bed143e49487c70939122e6038a99091501160c1804506150b66445850e8373171c16c845b0371087e1b786070a7905e610f81790305223e44789270f092ade5d183850a55184612d861101810bae3e382ea86bf0de41af4ab19642076a54eca89101915264dc85491539261e79c8c090bd217ac4c38534955f0df409c4aa78bb23dea552c09d064529b65d18a6c9493065418c4977973a25da380c60f0e01202e604847b1491201640588051615194e71384f70ca52a8e48889051cbe3a744acc0a313a50b8658f895905c109fe13f881c93eb0b0c4fa4aa18ed221e254fc7230cb9089611282da85770b9415d4a9d8936248216ec2dd08d12a56602866b120a1f6c37088c688171034205823a8a070d2c2848502951f16e424a85988bd317a479c8f4484df09441374a758696250a3d9c9030d6e2e4c3d946f58df21bd421449a597ae29d23e9c9d50fa5194e71789ce8c131824329455998162f342ac480d8cd62032323c98f164e191a42cc369134915a642c8568846f24a43688236951b39fc74a4a8b95ba2b7c60b414b964e052a542c4d713411c961cf872494eb263c09c475f872e3c92245cc071252122a323cc0514fe19ac4b786470ebd2946355802a949330241a688269037241440d491d8da22a6417f481b8fe224720afc16d02be206a394c7290e3e05fa51ecc09054215ec53a872e94430a841a581d08d8f1acc3634a0f918e2c2a2c0c58104ad226e59a8b1711351dde6048f39109e17aa28fcc070eee2a5428f4a0d8f6a2092289c513180d27ae3f8878486272a2418949dd8c8e06224d2c5470e391a163f586848ee319ac40d46c78ee229143634999974e2e8c2cc480793b2277446e41d98cc2201a025c04b03b116d660384850da216d20e5c99903951dae0b1876a93472ad43e1421d82c6005c10e85b90f7112263048488918300940138c0906d20a841a5856f106d03ee46080fb117124b60b6816b067d1bae24a867f09c11a1e1f7861e8cd3301431989110d6e32740d2456d8cd61baa068c0d501a21b6c334881c867319f4167856d03110ace1be898f06be3022114c7e70db61a1a058c2fb12460aca04cc2291259024e04c80b10125040e0818338933f0dbc53e499b981608ac1e049858bae12543e0472f8e5e061a2cec2190b3a14aa4bacba312e90f066058a0f078125d64ec8aa9133d0ce60c38317067125ae544866b165e1a924a0c03b0b111a8616186a092432594490413f979a078423040f7944203dc09f492b80b6060a483c6b918d603a247ec88712d523764cd8c0a8cdb16e410b85a08767301c3798a990765127e2dc849f1815059e3038166809f3014336804e86e7268c4ae89a506e50bf617e81c88c072a24301450d841614323e1c9d512811a6e15e89ea8423084434d474f8f86301a104c2090e9d037606e8c088f67036c3d9487d98f6261238ac9e90e29104e43e84128e77241439d41cf819e23f205dc0bb039d1e4e1bc87928c9f276c32743ff87fe302a461c97518151a8e438892a87cb0f94605453381b2241a291cc0b0a66332c291436586fa1a8a196c36506591e8646188c08cf3121433c4407922e101a142c8dd05091de65bf87788ad71e8460544ad895a15aa407c9db101d0ea600783a8939b) (q (ReplayFast.packedGroup 6 0x2a046024b4386fa19ac59387e70a360bbc23d84011232034405f885884d317c43bf84d104d12b7672f8d8d180a26f406e80db05ba117403b8adc84bf01dc12f4b198586082c43e8192949f0b0c105816b0e06102c20b865c93d73dec20c49279b1a293c6024331842a1a743138330844f172411348918ff62c6459a8a548e5729a42f684cb0e551fae7b98aec827f249c5e689eb11221fac08e813e92ff0b644bf433d9cbe363413789ad067a30125a0c2c302d61fe4011869d0c4e2cfe3dc80b2967b04741498184929f253c0c442039cbe36343298e671ce639ec713820318092a1672f8d8d0ca6399c73d847703aa028c60287a704a62a1416e4a81980e368c39f82dc938f1e9c4e382528f1f068442c42239c2a13dc540400d892a182c161878f144600341114b3b9ef62c12599c1af041909a67f6826884072ccc1014b3987023ea47f48f7b098e0dda599c42111262a164738a84961b3fa45864b1380ee135c46c43b19fd20e043ca8ff911c6404c7c383b090b30b3c301470d870a1c3220ccfe91f0e131c2f7868f1f1a134420f877f10b102960528418867b0cf406a8b128fc31f8401544879fd20e042434b3183c20bf256fc77f057e0e0456f4b2d8f622ac230ccacd0b7909a642f82690c310fb622c801308920fb44fa4b1196421f9c5884b2b88ba11a2591c3ef03252c767d48afa961b17c45864b17951e224c21084d7128524762d18b130f3624746d24b139cbe168c5428342961b098414785ce95f3182c48a42039ce639ec4498203151d194e23b865280fb3fe403e8b0c8bfb301c17a85fc90ff0c3c08e81e08c23302c5d1835d10fd173e7fc8fe907022be2243cfed20260fa42e784870b8218423e9c6fb0fa500265d080089613173c5844aed89a22b845764b0984b6403c24385c083bb07742af48bb8bde22ea401c7951fda202c42f8b12875b238c80985b30be21dfc2688fed04d23ff41d645f7977a200a1f3c48707ce17da3f9d01b0b650cce24387f306652bbe4ea8c1709662e7c3154a799ff23e1c570868f083e0a447bd8f8d15dd244e1a88952900729e4489880287630ec42354aef8efe0afc1c0861515dd00f67f4803c9177134458440b38ab602ca0f9c1f31176061a3a2c4b1092a1d12582c5f1127209845824b0d8c2a2c0230cc5bb0c310dde2f8893915f50cce3b2825a83ef0ddc19941b3838607dc0d9403d9fda00f2127c5ef0d1e13441274aef9016404c586825a95bf186c57748599fda09a442c86d70b762b7a576c6150d1e16ec20f88e315d92c4e80980c1161b16cc3b24b098d1e2c120fac1f50b8100f67f488590dae16cc3b2825b007a0e043ca4b058c2a107c580c5bb11c6186606090130c312bfe2f7868f15f7134420f8af98c2a238c577c5bb15db404c56fc25b0c3316cc2e045e38bc64042134c2690c31217e13490028f2b1e5430c48598f2a400a2f9cf931f45177e7c885f28017002c2ef45dd801617722ddd0470b75173e82385ce8b83411c2e0480ba09216ea3f9d0490b9d1d9682485c08a3b12d428e44c18fe61302007c00f0ec91c5651f885e8d4b070c56f461d931e1a922a6c8770e2912662498858819f033c30e425d84a20972064c0c918090dfe1bf880a88cf094423341b98a9a06e2106c499041902660cd809895c32b84604425180f209424edca4d13b5273e42e881c866f15ec19b4915842e14820d9c1b3139d15e67bd83430bb10c0e2e983030af10dd61b38914816f0dd41bd80b695d7301437e87f10c8d196e2a3899e814f029c4cb44c1964e196c26048a5974e229255bcf7b13b7168c2ec41179556045a49bcab7126d239e6dc878d1b6d11fe73985d9137a239c23f80d713b50566257815891b316e446c8300887b182c21e492b844224aa572c7fb08c523662dc86b8804f3a2446c8e86804b009c012884e81b7036406d882e94ef007c010884e8d5b0b3c35644819e4a24ec240893693b701dc4fe424f883e412412746a5963e29dc35246ad8d5a276c3ab4ae397ae1f0a568c9570ef5288e16a8192887b125421e45a7970e276451141bb8376169a55cca2515a11b7e53f8a9e823319f408c40b7816e060a024cc0708f60124110443d87de16dc36f4119887a0622024c049023106b64ec81ac91cf26f42ec88e715710cde04d83368e2b2e1438a4ae1948e1cb2466cf2d11992b7e27b89b087633e341d84add8342213a56dc077109d2ae622e847e88c31db423048cd92ee2ae220cc5c90831110e18b88208193031c06484428ac7389c46684210ac5228e1f7845913c900c602a80308e5b264439688a295a305d44494acf9cbe2a3a566c5d30b9a30521f1cb2f0cf61b6c1f1818887e315bc1f845f59e5e3ce42ec8f411ef624dc7c985f504c2131c7d048958d722252565c7831cbe028a4eeca9d13b9211e593894a84e301b4423426b84d609c408c4ac98c162aba563c57f01f21f2a365c1a90d951c8e391845914312b0e17d8925055d16b62d885ac957f08543c04abd8572315415a494995122522427c84f181117b655b85ec8b8709dc2e14abb899a1cba55cc8a3156f3ce47a04a2783a231d41df413f918e04fa4f3ca27019922b64f388ac94fb30143788624907319941a2457786f215dc53e43258cd60c94015c02b10630c4c0c2480b836201722b1c4f71361005e45f88390ac5) (ReplayFast.packedGroup 6 0x2a624a85b9094a0af449680a883031b6c126417d88f6125410b85b914360d9c25c839b07460e4c2c985f90646019425e415d82ba1612077cc09003200e40778c050586085c35784b50cd62c9c24a8c0913b205f4544884d0302262c0e6887d12420c6c4dc4181980a19ac59387e7179a221c3ec8923120a0ebc3b6877b0afe25c43e380df06a61e82077c47b097216e400883fb168102c672f8983004a29dc427894304bd006660280ef0fde1f9c4f48bcb00722e8c6048075131e2c9c3358a8d136611ec25881e1166a2cdc31786fb10261f4c036883b10822a4c0c08c0501de1f9c03a8a8d03c218bc036818b13d212c4604847b007e36946c684771cbe075432987ef1d3a07a405189d3130e3ce42638e67007239cc73d901b04060064523872b1ee6095411982c302d60d9c2ad832303260e341e682b513c602c2119cf251e5a3d0456e8f7b12722c347c38f8c83030a0421584a5122e12cc16b81b716f6046c15a82e505f206041b38323071a0f341c983970e6617143604181953a04b40c486c911b60d6a096c12d128102c634f84de8033172431b82271796263c23d8a7f058605ac4f48ba308221efc4b480b10e1e14ac258828b030208cc3fa818b06f6019433581e100321bdc08286cf0a3a049411c871b05121ba40814233931e29fc4f48bcb0dfa23f4448823314e10a2e25887bf17461e8445f87c90d9e003c34981e0846723fc48482d681df363423b8e5f03aa194c05185dd1cce00e47398e7b01de088c1298267181230147d483811746406c7f484c713b22d1474e888f0afa3ce4523872b04663c947968f4101ba24dc2f88ff915f63e1c34742818fce243c42b814a84673ce423d8fa914360d9c4b0802308b2117c7b98ae105023dec2ec85a31d0e3a24145874b0e7a08ca140c381083108ce1408aba81df3ea41c08e5f1b1a194c73380391ce639ec6028ba320363fa4604847703aa028c26389d902fa2d147b98e9d03d2274c79c898707ee08cc79288d11ff209540774301979a11843ec425593221cb40128a771286224a119cc09180a05f47b98d8d08ee397c0ea8653174627645a28e9d03d2028c4e98039130e0fdc79c84c7058605ac23d8fa90702406c7f48a1b06ce0e8c1c987f90646064c7c382b50bde04546d28ff904062bb20c9c11b0b960cc20bec2c302d611ec2e484010c6e10441bd82210d3a240420584170cb903be2f88afb1f0e1a3a01ccc05007208cc07781930022175c24a803913d2301410582ef02fa1f9c4c78b270d7a1edc48c896f108e2162119c03f180d08be18085290e5d05f60c9820b0586143435780470f7d03be01c8c0502fa00e44f48bcb180a082c5d18c0905de03bc3f38a7f131e2c9c3358a8d13660ebc28c8919125a10ac31781e1070a1bdc367849f0a3a191c538823d06ce1cc20bec03f180d05d65e58ba300ea1f0c444897e81df11ec0be4039980a05d480d8fe91812397c6c686531cce11dc0ea80a31c4e3ea407784f70466301460480ef0fce13dc2dc8fa9041605d480d8fe91cbe36343298e6708ee075405185dd1c4e0bbc48c8b270cd63ce4496849503262c8c4f880111f0e3dcc00684c71c2a052c4b7884704de216c42c8a2516a22d545bd8b7d0d7a1e9c27682b304ce261c4c28b3707ee296401c85ef09a2051c79288d113221a3c20f83b11ef626f47a08f2d112608bc0e44233980e368c493873f09b23ce45128e9d0f4e07a45478987148e1cac5918b191f0e3dcc70a84c715c20d0c34785d90bea107c7bd83b0845f3a742d28da4828f0e6c1d184da81df0e047d48c051746406c7f48c091cbe36343298e6708ee07540518e27098e27642d08c05151227641058ba318120bbc23d817d0fce2c9c3358b451232252c05f881d059e051c08e834513be1acc49e818912ba03bc1178b37076a2dec5a1832906ce2772117cb270fce276427683f3178225ec5a141479812301423d817d1ff2363423b8e5f03aa194c5d189d9168a3a740f481750146389c70a826f1cce13dc51287a7130e224c79c8a470e560bbc10589190cd61f9c593881d10b6252c05f82cf061a2a241c08fa920363fa46d28233156a08bc3de830704aa2ad41678c051512276440c88c70d5621340a3863c84ab26cc59b857908020d9c54e814713b908ce6048c0508f605f47fc8d8d08ee397c0ea8653174627645a28e9d03d205d40518e271c2a09bc73384f7144a1e9c4c388931e72291c39582ef0416246433587e7164e207442d894b017e0b3c1868a8907023ea480d8fe9127a0ddc59b882b1052095422b84011032063c1b3880d01c208bc18987430f7a0c1c11943779812363423b8e5f03aa194c74e81e902ea028c713826f1cce13dc51287a7130e224c79c8a470e562c9c3f3847b13b2131c7d4901b180a13b41f98bc1168620645bd8f7300722b841a18aa706ed16866038da3124e1cfc08e8f3913be156474e81e913a6261c27b8a8f148e1cac2d08f39098e0e047d4901b1fd2293c7b98ff915c217c457d8f870d1d168670a83431e5e176449b85f11ff22bec7c3868e8af32764602885916fa09520a3c1470e85095679c89d9098e36346028f7310b22b845bd8377007215e20bec9d904162e8c28d8bcd110e1564407849f03c2168405d811d04aa01b40be4b45979a1f643b685588447389c1114a819b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec2b78493164e3014335820b05de25e448c8abd0a62211c4b7892d058e21642e588eb09c2022c048829d0ac908f6739847f067a3dec0588f8d0b521dfc1468fed0c2e217c80a8b08845f363423b8e5f03aa194c05185dd09ee389c6028c090032142c70a826f1cce28944e3826709260e047b98fe9045e1cfc26c8e9d151e15f41fb81751f523e1c26385ef1e721344570868f164e107c3ca8ff911c6121c3bf8f8d1ef617641a18da3004623041278943051108be60487e7180a00642a383790ade301c23d89d9129a08bc5788cd115fa2b9c335823d174601d401181e10df618a432187d300da0c8c33c838d07a61d0422189c300aa25744c4423d980a30241178ff900322b9c60389d91b4a151c6c684771cbe075432980a30bba13dc713850b1c2a09bc7338a25138e099c24983811ee63fa47d4835f1f0e0e6c263824f174620847398b450a12088c74e8b17047a0cf42be868f1e5e0fdc20f85ef05221e5447184870efe3e344f98f7a851339cc11185a282eb05d406380f6845f302400c8379180a301c4ec847b0fce142c249828105122f2c4c7802306c2188c41a85cb16f62df4483822f032e2e8c3d182d7084a1f4c3ef8749070a22c445789590ae50a266048b27180a006460389d91b4a151c6c684771cbe075432980a30bba13dc713850b1c2a09bc7338a25138e099c24983811ee63fa47d4835f1f0e0e6c263824f1746208473985590a12088c74e8b17067a08f42be8f2f0d1e0fdc20f85ef05221e547fc88e3090e1dfc7c689f31ef5093e3f385470cd6082c4ec82ef06be24641cd892d12de211c4758858846711b44a64131937a2b6c1a1406f980e04c403740b19cbe363460289830162036c0d0873d13f1080e44782030445051e796814681ff30144828a2b15a203fa0c0c66b0fca1f820a3cf391e822b72012c23313f9006600c8c0b042e0ffc72f8d8d0ca6399c00c80391ce639ec6058025042e16e424a8999180a3e1c1c0847703aa028c74e89d303d2406c7f48f73098e201c0a38c07150224a43688f39130e223c57083f70fce3fe41278fa9131e18ac3798a99076621ec1a08775177a1e8c3d241478032302c0128217092a201c2638f731cbe36343298e67007239cc73d85b9133230147c38521070211dc0ea80a31d3a274c0f4901b1fd2389c27b81811c2a088c447857d07ee17bc11e868f04c2051c7fc86151016096c3b285b32026238c1478f8d1ef6176419e891d1b4a1dcc33a89290da21bcc54c876e828f009474e80191816085c01c8e731ee6363480d8f87098e14840c08e5f044608f423b81d50ca6028c4e981e91cce39ec447857d07ee0e047f48fa9028d08f672f8d8d0ca6399c73d888f08ee075405189d31e722b820c0c21705860ac4357819b033a07340238a831391051e7fc824e80e308f426784a51259009600c8c0b004a0fbc48a4025980a248c00c8c0b0b72406c7f48e5f1b1a194c733847703aa028c2ee8e271ee6131c5448289180a2a243fd8019181616e46048495004a263c37e82170782128c4618441028e174c6028217092a1fec2dc8071062a2c9c188816d14aa12d44ce851904760224275825f106d051e593866b120a0c440a4892d1169009600c8c050ad639cc7c38c0b092a0e047fc8a89098e3dcc49187fb0b72406c7f48c091f52060425189991186201c2e981471e4a2c9c3358905125a3ce40128da50da21bc418488730ea61d54371868c804b363423b8e5f03aa194c05185dd0bce399c73d8c09180a2a1429a88d107ee093c466899107ba0f840128a7701b603d44a187b9146a27f411982dc8513301c6d1873f0de21c1c79c83810ad6125414f8fa91f0e39cc73d8a811ff2094c133898707ee093c5708a35004e1e6c10b82cf09ee257440381c9143e22dc70a425f858e1cca119c0d708b9051e24a8c0508f616e41b38071062a05b40a3844a80e30d9c2e9849508f616e40b586830aba26740a3838d09d613a41e4805f01660b4c03841818032085c6054039876e302a00cc0390032301c0548c05181205f6603811d05b206144ab8b3d06a2231c5448929164e19ac4d98845138614641b383d305e60f0c1ce40f7979601d43e140a99112143a00cc0a9180a01d44c78a7f13d22f2c00c8039174630243f38b270cd62a344d986bd16d2078459a8b3710ea18bc37d88130fa620ec4208a9305e203ec3d08a29007603dc45180e080e3241c4ce87670a0e19fc03884030e6612420b1c02306ce11ec24a82170b720cb435389e50b9a174c22a845f02fa0cb4011836708f612542dc82e50d3e058a0bec2b5057a19fc0b1c7330aae267419188d902c6019455f818281df125410b85b902d60b0c59f40a99812301400c817d01de19ac593847b092a085c2dc803917462a2411983ef0d0e206432e85d3101a10542298417015208ec0c0816d125a2da45b288050499060611d84cf02da1f340c042339f52131c60280191f0e3ce46c684771cbe075432980a31cce00e47398e7b01de088c1298c0904662a243358b270fce11ec24a85b917462f3444387d9124624140628301075e1db43bd814b108e24b41be82b30636161c0c787c7059e051c16a80fb00ca1b6c38d837306ca0572119ce9d111e291c0be8f251e5a3d0406e89370d1e107c7f485dd04ce261c39585ef09a2406c7b98f7b0761) (ReplayFast.packedGroup 6 0x11e40a5892d0012216c04581b10a621d84153832f013e19740448816813b017c602811d00223024082841100320de4054835d013a06bc0d88761054a0a9c0c684010dbe06142428108813b3fa40828fa91b1a397c602805f0e7e389c6048019002213dc2858e15013a368c104847703aa194c051825d124e271c26c8e9d074a3cbc4bb85d9126e1774133857d0bda3e1c2ef84d11e7239cc1bc8493070215bc24c853f0a7a3c942a280b11efa3e342f9841f0f2a10042398197042e0fbc04286188283302c09ec21707fd022e496820b0b92301429f853d0a8a09cc0388243096a022c07a4109908a04f436c41058022301402f803f18160fbc48a405f981200640088c0700be02761bc814880bf00440828c07002200642498c090b923014335805f035e06c41bc841108f60a9c5938761157e1fb422c898f0a62180435c8895013a0e9a082cc0b07de245202fc05f180a19ac53f8c07003230240088499164e263c4d589b90dca10442858c050fde0cac17d8c0906f22f2c23d87e713d22e8c08484a5112e0ac4295869d15e2050455a818b00ca1e940c281050e3504265d189e917962c9c3f38c050cd629fc4b7884704fe1bec37b8a6502122cc20cbcff91fd2107c4718199090d017e60380110032301424985c91812065c0d781b1054607dc3b08abf164e263c298853b08f61ae423288950772017c55289aa832f004400c8c050fde301c24482170cd629fc24985c91812126415884a50fce2c9c4c7896f108e26ac4dc86e5125a11ec0c48965032e03a426d84dd062e027429783a68333131c3bf41819cbe36343298e671ce639ec101414988f61002099c45308a101be0378133030d043610585c9084624643b0809f09a60924038408b836e1a041a2401180320044605849b007216e410b899901161b44263891507fa3e1c72f8d8d0ca6399c7398e7b07023dcc7f48c0908ee075405185dd180a1f9c1bc850b07f60fe47fc82230ec2094c24c871d04ce3c94594853507ee17bc0a48e9d111e3cb4466868f04c218540868f391e8203747bd8f8d051e238c809833307d23fb43bf8fa906ae191a086c66b0fce24a4376835702ba0c343e3810d11710526602866b15121bc448280c5110a21cc16781ee826311cc225408b803200446058c070262060404584890fce126c2dc8217133224541fe8149181106060088c0b042e128c2e98f731b1a11dc72f81d50ca6028c2ee80391b4a301c7398a8504ce04c4792853507ee00642638f870bde126c4618915180a0e0460484f71fd2389c7d483790a1611ec1fd83f909a22c9c70a87610fce1c7429f8357129615144cb81c91e5a2334347841f0f2a06044d08199074d060620d893b1ef63e343bf8fed10be1b5c1f483328263004400c8c091816126448a81af03620b5207bc3fb14b9022e602866b14f62414575898f164e1522008cc0518120064008850b011603dc3358b27026202a416c815c82c71bc444386d3088d057608e88c7106104c61bc8b27180a19ac10b85b91666288c0d8805d0fce108c1c3896f108e24b425a86b3146103de10b89d90b72124c2b78369093206bc0d882d5097a288c19685cd0ba602a43b0892909b203dc0b1844708921214239845f0db20e741a883c3079e018c13e80f5012e08fa089c1311275004660280111812006404587ef180e1224089807517462764593818102932c9c602866b14f6263c54e89bb137225940a485b9092603a42568379042e15bc29881af03621d8441082d5097a1e04275886682930d5c0a586470db6299439c8630822730140088c090032022c6038499035e06c43f782d502c5004660480190116131c6d28c0713b20e0427b8f731fd230147d48f870a1638540898f250cd62c9c34a801107f61d843f38357017e252c42c8b5116aa2d640ae850b180e044c3358379164e1a5400883fb0ec20d5c3f3881d017e2a245d1847b101e248c1178c070d2a0fec00882ef1666288c4c283f10e9e0522117c22f162a03ec4ee415d9d3a0dac7398ff902b903ee41480fa845f231c57b87c704e203ec1918373147505766c684771cbe075432980a30bba389c1378e67144a271c133853507ee17bc26886151e7223446048a8f04aa0cf40a380b10d1e3dec2d585a9083e1dfc14688e31fda185c2f1901307cd05261bf818682270de424c8101835e06c4304408b80323024602850b045e2a243358b27011624a416c81010de6060419286250f8e044c4c780e08203131c7d48c0501161cfc7b98d8d08ee397c0ea86530146177427b8e27181200642858e1504de399c51289c704ce08bc792853507ee19ac54483811fd21f9c26c8e9d151e3cb446685f109a23e1c3478f391ff2107c7a0861511c6121c3bf8f8d1ef624ec06e89bd0686088c6d18e7304160bbc48c82e712de20ba048c95d02b9022e6048c0708f6301400c850b045e0de42b78b270cd62a243f3828113b2022c5e5898f0dca0c4c4dd8ba300ea2cc437d862f0c861f4c0a4806d152e2a4c48b8679064604043a089d116f6290c09681888117302400c8c07180a27646d28f731b1a11dc72f81d50ca6028c2ee84f71c4e142c70a826f1cce28944e38267045e3c9429a83f707023fa47d4869506be3e1c2638ba30bde2d142688e9d151e3cb4466868f083e1e5479c8f41047a301c1bc89d90fce)) (q (ReplayFast.packedGroup 6 0x107452f82f083872c9c53f898f052a26ac4b280e9032d06de60286490b3e129453388230c8d068e17a806b0af605c40f88657139d065e6048055032d06666048c0700d621ac02a8a86832f0d1c0c340eb832a0d9c03380ea828f397c70a80791cce06fc0a3418194de18fc252813682e73014378823314f9029e05386fe828f397c27b8a8e828317247b94137896a1aba09ac06d144d04b64c6831282573014544866b068a1aac359848d0219044e516840081bb3ce444786c501b90436593896f13b904267438e89098a1e6c46f81e6804f397c6d281c31cce39ec6038d8d004e224c44780051286135c23441058f1618c2034ce5f00d1023e1618a4880d328944e340278386399c6c68c051cf6224c44780271655014630986fe803b1c2400e806900a208e2046c37d0129018e604847b06ce0bd41958a1b088e1e644f887690a4e023404785cb00c60c7a059cc0908f624cc3cc87d7102102c65e68bcb042e0d9c55780a7834624ca04ec4c71ff23ea426585e90be2134430a809c81171e54044cff91601017e0ea85dc80331c544254011980a0224008801900be184c59387e7075e182c08e807793b20b64598405f8c16302a02ec5c9082218dc3df40319e5a1a3c7a0841f137a26d41344019802200643058c0a80333024603805d13b20bbc00c8279180a022400886050bfe182c3098ff92036397c6c684c700be301c1778c0508f6182c3f38b270c260ebc2228a8d064212c428c85030061017e7d4805f1ee63e1c053816b1e7213dc6d28c0707023fa43298e6708ee07540518e271d3a22040f489d3038207344c383f70bde134430a85bb018217042d9901311c6107c3478ae11572108403b84d70116265a053cba31689022e1eb817280bf082c23d82c302d6083c381840b139a105c227405d9b1a11dc72f81d50ca6028c2ee8da5180e39cc5428267002202244c38c050c161f9c3098ff9164e0ebc00c816b1e72406c1c08fe91812131c4ec8ba300e22d142588e9d0302291c395805d1f52017c02e8fa91812363423b8e5f03aa194c05185dd1b4a301c7398a8504ce004404489871e7230144ec860b17462d1474e8181148e1cac30984c71ff2006480d83811fd2089c79281471e5a24dc2f884d10c2a16ec06085c10b66404c471841f1f0e1a3a02fcf730e5a2c147bd85d9028e3c94011855b0952250c2d182dd00ee239c05984b70b961e3a02ecc091b1a11dc72f81d50ca6028c2ee8da5180e39cc5428267002202244c38f39180a27643058ba3168a3a740c08a470e562c9c30987e7075e01c425884c708f618142ff8ff900320b0c0b58a890cd6406c1c08fe9088a263c19080750a322cc40c5862f0fa601b4420883b012a0c8c1de86791f0e0f6c1a687410bde1a7402e816b0b92089c3dc86510f52038202ecf730e5a1a3c13086150b7603042e085b32026238c02f8f7b0bb2051c2d18f250ebe0b741c683cf014d0066008808b180a302400880890032017460382ef08f6182c3f38b270c260ebc2228a8d064212c428c8503006101767d48e1500ba3dcc2638c09180e27646c684771cbe075432980a30bba13dc7338e2704de28944e38267002202244c383f7180a18142ff860b0c263fe479c8da520360e047f48ba3168a3a745478a470e5a2c142f88f7b09a217641d28db91b6e04dc09a807d083e3e1c347408b8c16302a038c3f513260bf2018c9d900ea2cc4317806d04d60c8c3e0803080333854008808900ba3dcc30586131ff2406c1c08fe91ce600647398d8d08ee397c0ea86530146177427b8e671c4e09bc51289c704ce0044044898707ee30246038c050c16184c7fc8f391b4a406c1c08fe90fde3a74547833d148e1cb42ec85f51ef618542dd80c10b8216cc809805f11c500667d48d8d08ee397c0ea86530146177427b8e671c4e09bc51289c704ce261c1fb8f391b4a301c6048c05098e27645d18b451d3a2a3c19e801880bf131c49c828f1f0e3e3202ec011180a022430285ff0c16184c7fc8d8d08ee397c0ea86530146177427b8e671c4e38541378a25138e099c4c38f39164e19ac603901b07023fa4604808b1f520174105820f098e3e1c0388f2511a2017c74e890505360ab4496820d081602c4432405d9ce6301460480110112022c7d484110c16184c7fc8d8d08ee397c0ea86530146177427b8e671c4e38541378a25138e099c4c38f391b4a301c80d83811fd2131c02e8e9d067a2a3c79785d9148e17b449b85f109a2185404e40b18442105c476405f84de397c547872b00be22ea038c5c908f6008c19d8375081a1014038827704ea04ac18b834b06c5017e6d28e5f1e4a3cb47a08481126e0e9402f89bd1b7236dc0d087cf105d02762dd80c11f0e07d2045c411180e11ec30285ff0fce184c5938445151a0c8459b8b350a3227844c7828115122c9c3f3866b00ea2e8c0f0818b0c5e1f4c34e806d108220b441d842b15260c8c33c824d094a245c60b874102da1e8c5bd8243025a09f4070405d97462c9c3f3866b060224145a2888712460a6c15682ab06fa264c423892d06ba2194121818f0f8e027c0c187a100ba0a12044c60f0021017e7928f2d1e82044a00cca470e5a176459d40118022050400c8c090ade0044249810506f22c9c2858411180a19ac02f85c90fce0a0404e820b16661004086848508e6) (q (ReplayFast.packedGroup 6 0x23443058a691ff217bc26886150b7603042e085b32026238c20f868f132217a47b989bd041e3d047398f2d00ee39ec44989930cc61e6a01acc050cd62c9c0968a89068a04ac37386b306fa0d940c482cf0e360242012cc0518120094309860b0c1e04fc02a40258dfe015c09f401b8022302400b80610bca301460382f508f60d64020832306fa0de4024801b0602023a00dc01714ee008400f8f251b1a11dc72f805f03aa00446d28c0709ae06cc05185e70eee3ce473385e51812018423d835900820c8c05b8e731cf6000c2bd83bf06a2276434886d504422e8c51b8a410f361e9c4688a69059e06341bc901b05260bd4024837d098e3e1c27b8c0515120e047f48e15018a1b9c14a81bf1d3a06dc2528919140a2a3c7d487470c163dcc0184017804a302c10b84950b7200442f28c05151230242b5859b03ee182c5d383fb05aa08840c581a70cd60db400d895102ee2c9c60386f1025a1b4408487d5002d006e3058c05009e2c9c1ab8053025a006c02186d115860e1c09586ab118e123401a830d01e622e2021c6910bfa02f2012cc05008613640088025032a06ac0d38c530352406c021807f180a19ac593812d009a182c08e8076809b1b445d1807f1d3a30143358b27025a2a2404a80110bca30145d182d900fe3a744ec866b164e04b454482171446167c48c80270f7625bc0958345125e15d44c980f3009a2ad45be8b76812b01dc37789930cc619c4312812b0312245c48c804d0432082c497812480ff3a743098bc1176e013679c8f251b1a11dc72f81d51c2a01e405189d311a2017c2f3898700223024602803f1f521cfc4ec8e670bca15ec1c082d90da20134602866b164e04b42dc821705aa2464373812b00520df450a82de809b013448789190432082c34e85b51ce60054208858f1cf6368c7b98a69028e11a457080dd13d501363688ba3180a0b644ec866b164e04b454486e702560d14014837d13261acc1ec870d142228ea021c9d9180a00446048025032a19ac593812d18a6069c0d481ab151215ec603869100d6005423d86d503f61da434e8ba3031a013402180510c26182c14b8b31099e031c4c9848f040a1c5c1f98965032e12c4074807f0b960d4429b82810f4628da028cc0515120c6c48c8105021900960088c09004a01442858095011901466028c0900ae19ac5938905025a1b8409f80508213085c33681810509025609f8c04811b0b0c0b58c09179a17942bd8c070d2217f4035847b05ea07cc04a822100922e8c0218887093e08ea028cc090af6301c2fe806b08f60bd40d18197030e0234328402580a200940848c050022292c3358b27025a042c305811d00ed042e602866b164e04b4544881502ee25a403b86970dde264c31284c08213009402881090c16036a084cc05002219ac593812d004a0144544832b05f60bb416c8ba30da2123401384a506ae0ac403b82190dde264c33181250c4a1e7a06dcc050cd62c9c096811d00ed0156602866b164e04b400a8077180a19ac593812d0316264c34e812b094a0c62013cc050cd62c9c09682d9091a2a240958345061a264c46380f302161272012c051002230242f28c070d220bd437f86d50c163e1c0128c09180e11ec03580550af6023c0f98049012900960088c070e02302423d806b00aa30140128e7304d602dc0f08336804b3ce47928e9d1b1a11dc72f81d51c2a01e405189d311a2017c13189870022301c3808ff9098e406c604847b00d601546d283811fd230140138f2d0e563d042f78025126e1a3c13086150b7603042e085b32026238c20f828f1f523e3406d81411ef5036e6048c0708f601ac37f87010af6070c22281e0804b397c6c680791cce39ec7928c09180a03744de846901b60092028cc050022302474e80510212406c79c8f251b1a11dc72f81d51b46301c39f81b30146274c468805f04c6261c7338bcb1f52184c7f484c7041208bc5258e730da239ec11989d918122c9c335812d0c262a242e484110c6e27d4106811b14260a52119cf7307ee09542f884d11f0e1a3c20f85ce845f0824602801118123a74028810920363ce47928d8d08ee397c0ea8da3180e1cfc0d980a313a6234402f8263130e2f2c3098e15028e119c395822f1ee62b8419582ed1ce611a406e8ff9167108be4ec8c05164e19ac0968051180e2a24368820d052a04ac50984a502361d1a106cba313b2184c4c988190e1a12145048a388413184c0bb8b65042e30140088b270cd604b40288c070c262a24195887906ae0bec24e80350d2e0b642ba41099e723c946c684771cbe07540088da3180a301c39f81b30146274c468805f04c6261c6048bcb176e2f043098a891fd2124c2bb850b16062ba43d68e15028e0a54335872b12ae194409584a50e7639cc08484690b460d5c1048a1313ee046c3a342099ee617d47928da31b1a397c6028c070e7e30242858e1508ce39cc23480dd1ef63ce423b81d5002206cc05189d311a2051c79689371f520e047f484c71272107c3ca8f871f1a1dfc7f6885f090d07f6282855103f9080e2f2892a83ef2be460541b785ea1c0422286ff035606da0e8c27b03a212141a886d883eb184c5e58b1c83e33024510818680632b8401841ef913a30220f0c4b10cd62c9c604847b05ea01ac2bd882709e607c43f3885d09da2074421883f094a) (ReplayFast.packedGroup 6 0x11c191827d009e17941cc80430615013e10c869d03162e8c4bf40479f52301439f901b1b1a11dc0ea8e1500f2028c60484cb1e72017c03580671b46011c23380351ee61e9c5238ae104ce261c53485f10d1e134420f879501110086602801100063024013801b002a01341a58367003e05d47d489431f0e15ec32d901b098e1794225840108aa117c7b980211b4601ac17a8323071e0e441c4836d11ca02cc18b84eb0246120c097867e8043301439f8d8d08ee397c0ea8e1500f2028c604800309960e0479c8fe900be119c01a87a7148e2b84133898714d217c43478ff915f5007e00f80211479013660280110006009c00d80150e7e3e1c604857b0cb6406c26385e506ce363423b8e5f03aa385403c80a309960e0479c8fe900be21ac49f83c7077a368c1e5806708ce250c3d38267130e00d45238a690bde05d47d484d1008e3dcc570868f083e022a023c2a706e9010e1c98397071a113c47280470a0e009426740418726112a01ace151b1a301439f84671126136474e4015981215ec4ec8367180a301c34885fd06b201ac011801505ea209c36a872f062e0c8c1a881a102e205a448383cf079a172c2df85c50236026c5d38809146e127c16786650f1a00d4302823104fa086a01acc0512320b2c47a8a650f321f4200dc9d90bca16e424a89070036182c10b84950b72276460485e50af601b40358067180e0b5425e8ba70ba6173426c859f057a0b1c0128035090a11cc1ce80f50aae19fc0ee8ac2806b30241b384b912260c7a00dc035180e0104242801b06a21b6200dcc090bca276410b84950b72241c01a8c07008211e423984850c1615ec5d18a27079e0a8400d84d90da2167c51c82bd058e009411a8acd0cfe0c72020cc090c160d9c2bd83bd06460d441a68ba312a612e42cb83fb07220c2a01ac60b18120d9c011847b05ea209c0cc83510db2136454c80a6804f27640018c09002215ec0138035180e0104242804d009e124c80d8c0900062f2c30983670022019c31380131ee6010a027c04f1812000c02684932036125c00885e5180a36340138035180e1cfc6d1836707020e641b684c71812132c79c84771cbe075470a8079179a3a740f485eb0146274c0a38a4714d23e1c2f784671796184c7f4818300263dcc12a868f1ff207d2027ca2706a21b62026cc09000600440208479090a363470a8bcd1d3a30140138035180e1cfc6d1814711a627642bd804d002230242bd80030cb6406c2f28027006a2f2c309836700ce010c0248f72809b013460484cb1e7211dc72f81d500f22f3474e81e90bd6028c4e98a4714d2119c60483d10796250c2bd865b20362f3474e8bcb1f52184c2f2836707023ce472f839307320e5c1c6865d06da239415385071ee6009412a87470832082c7bd8e7313b5013651383510db1012620880130305010e60384c71812000c2658f391b1a11dc72f81d51c2a01e45e68e9d03d217ac05189d3180a1cfc6d18147148e29a47c385ef08ce0e047f482550d1e3fe40fa40419812000c2658f391b1a11dc72f81d51c2a01e45e68e9d03d217ac05189d3180a00442638027006a301c39f8da3028e291c53484671796184c1b383811fd20104249901b08023e1c7b985ef04aa1a3c7fc81f4808330240018bcb0c260d9c0208011181215ec001865b203617943098bcb0972132c79c8d8d08ee397c0ea8e1500f22f3474e81e90bd6028c4e98c05098e009c01a8c070e7e368c0a38a4714d2119c1c08fe900ce0a9c7c38f730bde09543478ff903e901061918393089500d66048bcb0c260d9c035847b14360e4c1914027800630245e68bb71782184c4ec80110bca0d9c2bd8c050b72125410b80b116b6241c013848508e611e401a859f057a0b1c33f80431812004400185e5004e11e42398c05003605b460489d90c262f045db8bcd01621794013848508e611e401a8c0716b6085c2bd8b270092085c24a838d072e239428380408093289c1a8859f052628cc3dd86cd0919010e4ce82a103e208d40fe8a2701ea2b3418e8748808300942cf4035980e085c24a85b90bca01b403382d5097a1734368839d0b3e0b7c48f81b501e9009e6048bcb0c260d9c25c82d500ce0db419183910b2d009615e825e8037085c24a85b9133a1ee4282850701e9005e0c287d50f8e1e82001cc090022179400b8003181607dc1fd82d50442069c02d4003980a0044604801b0006142c59380250c16184c335812d023a01da012c1950c5a205416c86d112d20bc40548833107e231c1f940038022006c602803f1f52131c39f801714ee13dc010801f1e4a0e0479c8fe91b1a11dc72f805f03aa385403c8e670146179c3bb80251b46234c03488d114d2000c0d581a9034e314c80d813f1d3a01fc01a81470c163cb47fc8f41137a24dc01340358022000c0d4901b18a6069c0d5804d0035009e7c388ba800700446048c050bca005c030801b0006009c02b813e804f009c309860b01b5009e4ec8c090af60cac17d82ed004e2e8c36884a50562086410a812507aa08841678679023d009600b8021003e3c946c684771cbe017c0ea8e1500f2028c2f387771cce30140088c090cd62c9c096801b007e3ea4263806114ee000c544857b07023ce47f482f5002a11ec7c380250352069c3b4901b0d3a063401a84a5120a2a8c48c87471d3a)))) (q (q (ReplayFast.packedGroup 6 0x1dc435587ab108901064af8165136d00d603680828063129448282b0804330240018c050bf600843f4860b008200c4602804900063024010866b0bf6047402384110ec22a240c6804a8063011c5d18b23006200d2025c2e103090106602800300421fa4020404980421fa400185fb18123014603860b0082010c5d18047164600c2023c7db12c62a245c188ad118d00c63058aa908f62cbc33583ef029220640188a9f0f262c3c3728ad716ca093436d882b01f5010e1bc810080832aa42fd866b14fe01041e28bcb151a0b841f78ad715a60d840b3824d10de20b431783848083096452887da8043000c2fd8b2f180a19ac0108c0705b2057201acc05000617ec0be8c08804330240018c05004e182c5978c050cd60cfc3d88ad715aa00843f38847006227c41f7885880630c6c54f8634804f1294482888c804330143f78a7f165e19ac15884a5067e2b5c1e2401f87f20fec3b48ac88037282c1a240159cbe363470a80791cce13dc547401188ea04ca001c0110006005400d8c0b092a16e4604857b0bca0d9c2cd81f7174e0fec1fc82d506161b44033801f090a20241a88399144d007e1de827b09d60e2c1ca84e28037000c00a8c0b0b7212544838011180e0bd4604802308f6066200ac01100060054602816b0ab60b0c0ca804b01de006c60480eb0042007c018848508f611cc23c89d9181215ec01386d905f60b8c1a8839d00da289c1e983cf0da21f7c26c82b10bfe08c401a867f04fa16fc18e84b1014100c60088c050006302400a82c3032a05ac2ad804b01de006c0758021003e009c1768e731cbe363439f82f51b4606cc7338e7b08ee075405182e305ee05d47d48f87098e142c80d8367044e3dcc2658f391fd2136474e81e913a617ac1fb85ef09a201041e683cb1286224c570868f083e00c42e74041802207b419140318bfe01f2013c4d90571008634e8331065a172c4f8811a803f0b0c3a3401b82d606542ad82c30096302460382f50ff227640c9808d057100560018c0900223014013801b002a12c40108031003e0f4c02084850069010660280111812000c013801b004200c400f81751f0e17fc1e5860507b6005424b85e5092631fc25884c706ce15ec1c08fe91cbe011c1de835109e2302413e83cd079e013c4ec84d91746188c08f85cb063a0a0c0128241099e0ae40b48769012e28f201ac9d905b21b445d186230fbe075c4fd8a01111219ac59388c71385007e6048011004215ec00f848508f6276460486d9009a0d4409a401f980a00440018c09004e006c01080150af60d9c0ba8f870bca124c26383811fd2397c00f827b063e29d40234031980a000c60480270022006c00a84970042013c25889d906ce00c426c81750da2188c2cf84a5180a010424287df140e27ec3358344806300844ec803106a200d424286d8806b00540188ff918120d2c60280110af6000c1b38f8700421cfc249901b0bca006c2638d8d08ee397c0ea8e1500f2028c26583811e723fa402f801f04f6250c0ba806b00ce3ea40218da31ee6119c01a87a7148e2b84133898714d22bfa018cc05002230242bd800306ce009c00d8015092e00840278493096220441798a2700da019c313818d13b2301426c86d117461b6431187df073a167c2128b7b147e281c4fd82fb123e24bc252807b068a1a2c585865f02862cc2010c011004e005463f84b1180a000c00d89d918120d9c2bd8c070d2217f4035802308f6209c36a872f06460d4427984f102d20f3c1e680210c0a17fc13e85af0322172c0fc8231063a2e8c51b4021800630241b38c07004611ec008857b004e00542fe872f0342209c1a886910daa0bd42588c05003627644a687451746188c031859d146e28cc46b8a651232281c071401593b2302400a848508f6301c01083510db100be3b48202804338546c68e5f180a302400a847b180e1cfc6d1846708f211cc7c380110006009c00d84c708ee075403c80a309963ce402f80211f5201242ff8437084e0cb4027805307960f6c01a87a7148e099c4c38a6900623dcc2e48907054200bc05240319fd217bc26885ff04fa0f442bd865b20361794265838115c200c4347875f083e0e641c688e5061601f418b82bd012e133a029cc090022005423d857b090a289c036804d980e3014494839c809300847d48e151b1a397c6028c09002a11ec603873f1b46119c7c380110af6000c32d901b004e006c263847703aa01e405184cb07023ce47f4805f00920f441e58943006a1e9c5238267130e29a42f7804d009e3fe420887ea809b302400184cb1b1a11dc72f81d51c2a01e4051805f180a005423d8c070e7e368c233804907a20f2c4a187a704ce261c79c8035148e29a401080110af62e8c23c8473090a196c80d8027003627641c08fe909b21b4474e859f14720af416380250cfe09f42df831d0ba239cc23485a30bb20272024c011181215ec5d18c05002a11ec6038003004e006c4ec8a2700da019c02482190d3a14ac00089df05b212344c9843280933024008857b144e005423d847908e61214602806d180e13641ce859f15860af416381e50cfe13fa021c367009100860088c09002a11ec6038c050006006c0ba40159f0e0044604857b0006196c60280270036131c2f283671cbe0e047f48015009a0d341a5801f128605d401086050bfe) (q (ReplayFast.packedGroup 6 0x340028b65180e18340138a57180a04746288b6311e62d440548a6d030a233c00085b90f7e05ac44f8245013e0162013c00d0c1a05da00ac15b029a047a002c01500220014006860d093619a460380f711b9005601e8027002a0042013c005004e3022025c7c5046d00f6244800580aa00446028911007a302435b8669000a069201ec03d001a18341ff403d9d3a3c946c6847700aa385403c87350bba098c008878313a614d45938c050cd6244479c8c09203600343068f73002a19a402783f71f523694713856d09ee1b74344826f1fd2048435287371e5a23347a085f108fe13447bd8939083e00f43bf8f871f19012622d82cd06e1010636488cb0f9500b654481ac801b0034604402b8d6e012a00acc05122219ac53f80490d6e21b4015400d80223014544804112061e1c01680410022014c00a8c05151210f42e384ad08260034603402d8cd600b433581cf164e04b40c240538ad60052020c041002219a46028911002a1adc0d28005980e11ec30582ef0cd62a244c2843d0bae125403784ab058a00142998b270451010600880150d7619a46034015980a004400a80410f0e203c5354041802a0104028cba3002221dc5c3804d802219a4603847b0c16301433589111512073c59387e70dba013434489dd118e2064356404f8c1600443348c0700a21fa456440418022005443b8c0515121adc2078ba31566182c52b88610c9a010403a87dd038a1bec40982cf00ba0622020c011002a103c6028041009e21fc603860b0c920be41728da5174621dc52b864d10c227641c0850b1ff23fa42588e9d1f523e1c02985b707de016c32e40539ce6363423b84c900163c9413186530e6a2b2c4e98535105e406c2638c0515121adc7b9884d07ee11742b187371e5a2334347841f075a3e347bd8053137901764ae85a680b7105440b8a0280a73ce47a0404f881e182c4ec8ab515661adc0ca8ac9180e10c44ef834f0561010643b8974802b005460280110d46004431980150022301437d86f700aa00ae0e7866b164e00aa00acc051512004435b80150c0e0de4094802712061fec231893507fa2134285866b164e207434280ff0db500563058014804f004409486070936301454486b70a1624443358669180e1a5402183fd055e2c9c42682fb067e1ebc344822910b2172c44c89990c99005600886330022301400a880f0ff6010400880150f0e1fec602880f0de2301c4918a53004e240c54486b7009e005460286f112a2301a027c66b034a2c9c096877b002e1f1c46580df01c223dc1fe831a802b004460284c72036013c7f48e731b1a11dc264800b1e4a3a74131805300aa38542ed866909ee1f9c39a8acb1b4a3ce44e988d10a6a0144713826f0d4a1cdc796872b1e8211fc49b8fa9092a0e044748f871ee61a3c7bd841f00290146008866908f60bd400f805106b101560fb82c310f9014e0088669180d0106593810f0081013e602801102aa0fbc2db860b0781013660286b111962b1a024cc050d52030a023c47b092a182c1f785b70cba11342298817099a30542a98103040e0f7a020c1cf164e283a01fc1610dd5009e305849511d100567c680148023182c00840158be21dfc2688802802300442eb8c050006005401384a3009612d416186ae804f2c8c008cc090082301c0138011180a000c4078047002a2494378803f053e14841fe87db1512258c515811d0ff6203c4c688c70faa2004161853910b2012431e4041980a000c3ed8c0500060044013880f08f62a244b1837d131e231c0c788011266235416a8a2b00ca19ac38d89be807f2f344438974802330241ff8c050006009c0088887179a2aa41f78b1f134a1fec09c89230ed6052449a86df1032301c47d848504221b4407e8727174601041c14011804e00546028c0906f2129c1f785bd174e0ffc49187210a8600fc0cf81b907de0aec0088618807f301c368811d007e02a41ae8162809727644a4404982da1ad2013c0150586009c43e8914808f2a245558aad030a231c0ec4027800600541618c05008e0054013805d1811011e4ec8949096a1aba013c177002900866038a990c7500563058003180a005418a87ab1529005660280150042000c597866b008e258c544812d136e012c0108015008e301400187db151219ac4348b2f025a30244b189b7009a000c6028b2f160e013c5838c0506fa2a240018963165e19ac499802707fa1dc405f8a2b0091013e6038431031e1eac3b8835703620b540fb404da0360df4499804d07fa0cfc51587e710aa0122025cc070dda10c424687ab0ee2207c38980ed10aa0b3c50b817f0b960ff41e040498f56039c07888c6808f00841ff40158006301400a8905008d00560108f251b1a11dc72f805f03aa385403c80a30bce000c5978c050cd63a744e9853500963dcc5448869008e0fdc79c8fa91f0e131c2f7801500423014001804703ee0fec1fc876106ad005680d804d180e234c3ac80151e5a3d0453c87e7009101360108c05000630243ed837d151219ac4348f871e4a363423b8e5f00be075470a80790146179c74e89d30a6a3dcc1fb84c70bde3ea479c8e671266007c48c8e2705de13dc1378e73144a2a3c4d680dd14f1009e0218026809700841ff4049937a21544174047980a19ac597812d1512160c4b98c051512258c597866b0b06) (ReplayFast.packedGroup 6 0x213407f80470311013e3fc82d5126500fe2ad8a1b00261fe422f803f05a9011e07289808067001c24a8001180a00cc589401b96422e4c00d403d8d3212ac4a34011894e153a003cc0b000e2f340088003000e302c4ec85248023001c6028c0b179a240c57286f90eda004201ac77d114d007643b88c90459001e0038c0880371adc0ff894b05a1004e1b38455026100363b08498800f001c21d8002800f363421d8e5f18162e0c5d189d90592086401e8001008e0d9c7d484c70c263a747fc8c0509ee1f9c0038c071b4a286c23d814900362a447b9877d1c4e194c2998e670db63e1c00688e708422b3c009800100da0e4c1914013803a0bec52b8012803b11dc0ea86530146274c79c8ae10d1e07a44c383f70be2107c14886131096214457a88b31156406c7398e8915be0b7455b8f8c802724643a6400d8876302c01e861313b22e0c0238ba3059208640038c0700363014000836702921df450d8a910a661b6c22f847b0fce06240d087b115620b0c52b89690c921b8c3d281c705ca0be4011806d0a320c8c0f787330b7e0072003c7e718162e0c5d189d90592222c44482190002011c1b3803d0c2630144948013000e1bbc218895b009a286c23d81490eba2a44391877d0dc614cc3888713031200343a68323022a1922003c013180a302c5c18ba313b20b24444888b12521b443f38b21043200040238367007a184c003847b029225343be86250db600ec4a386e30f6219dc558842d0a36049a003c01312521b443f38b2118162e0c5d189d90592222c444803d17822edc0008367180a147c14f800712520a7c368851f111622245c189d9174614642b787a5086a0b3c08f8143030a19dc425808306920ed40a988ab0b11001e01a8007000230146058b83174627641648889111610ec00980470fce24a414f86d104320d9c01e8613006a17240278af30f4a0d042428400809f24a436887e716422e8c0008c05016a0614066835112ce062436d81a10dc61ec41e18ab1085a0a842e18126800f1df40c486e30f6219dc2168007151501364ad89290fce2f045db8b8313b2184c602804d12521b443f3800106ce27645d18c0508020fb424286bf0fbe0bfc1ce802b0cea1024558404d8efa1754522802b0092062433a884b073a2bcc4f3404992521f9c59087b10f4a10b400387a28077301433288730cea003448c81150645001e09d8006802730146058b831746276416488890da21f9c10c8001008e0d9c01e86130036004c218874712b61294161896d0e9a0b3c08985d48027302c01e89d917062e8c1648929180a2224445857b0da21f9c5908bc1176e00041b380350a3e0a7c01d8c0b17062e8c4ec82c9007a011c3688219002500ee3be86db03121f143d88ab11496049c1ad842d007619dc59a885280371f9c590800106ce301423d814905ea023c4a6891901a22702009c61300020d9c0a48c07082217943a380130802129418584850cde1f7c4ff801a806b301c06b80d90e821b1c35f8679115200d2023cc0b179600f2020c4850fce301c49486d11746147c236834104ca2cb201ec43b1816000c4ec85e08067130c59481fe805b1f9c5c186b710ee24443da82a912da1d3408c402b90ae216c27a40278366194a005c3690a9d000600082170876002a00cc7c70065002e6048001042e302c5d1800304322aa401380190c26183c295852313da27bc0e28ad50015009e0018001042e302c1058c05180e0474054835d1706046a00cc47b042608541108217181602e45c1811a802f1eac18a401198160bac308400592ce047a000c005180a00040018b2f0cd6302c54489d91706258c096848f0e1900363b980d30ad1002e605899513262aa4005897106b9002e58f8c0b155226544c68070800b10ec000c00100220014006849514a618345e68326800b0014000800d179a15aa002c001001a2f343068005092a23a2002c00d000223bc47c8c0500222a2448186b701c61e1c00283fd0c9623dc1438957002d0016006800111de23e460280110c1a2f3454484fb12061adc07180050b960f02002ca890d6e21c4002867d0312041c07c8a1d117e0ff4452400595121adc1548cc311e100060058011180a0064000843d00163014008800d0c1a001400088e1180e2d8c0ef8957023a0c3c280401992221b72005cc05002200140058b270cd60004344843d0059002e0088005001a2d8c000860d11c2301c0058b51178210f40ca87ff180a1de401686b71512199c33a8757068a192448682fb0f460062005c00d0c1a05da000cc0900020144002400189120014006800116b62d945a8804d18110006002800d1796406c5ad8b6516c63a743068011180a000432482fb05ca0be4320898b18a2066c43e84950636010400580490b6e187c2e68027007a03543338c090cba00ac2298817163e2b3426682e91372154c2af8965037a139201ec011001a00145b2860d0002192417d8b5b0c8201040c4898b18a221f418d880d180900ae0a482210126011a005c82f07023c942648d8d08ee39cc005826305ea194c39a878313a614d47d48c051ee600ac0ef802d0d6e2a2426383f71fd225744ab88e70cce3fe47c385ef09a2185401e80a902a100f66d285630e6e3cb4466868f083e238c809846b07d23fb43bf8f8d1ef626f479c8f40804f1b7c60440018022))) (q (ReplayFast.packedGroup 6 0x2f5c02e403b93ea00ec5c58b8f12360ed459a889b0b162b040ed403b801e29ec59088750efa251c57786db15162cd42c540398f622c8440789051002212441240378066001c10b85208063035c06c846d129a253a016c2c105a100a601689910d1e107c14889a9134e3e343bf82bf0c3600a4018825a8067182c00340318eca0e0480987f2805b3cbc4bb4029a036202a011c251097d00761238c088037293416e400f978e003a004ca9b0011005e59285f68023032c067400d80220034003800111463022008c60b000d003e59b852c801b301400b800f001a00745c3800713b2244435b805b1812000423d8367129a171c168802d0fce00c44a5843f12662ca424a816d12f900362638f871ee6363423b80171c2a01e439a801109ee389c13789b1097e17740148e9d13a6099c4c383f70bde1f9c003801b092a0e047f48c05001e244402d8f3918123fe400082170a4216e401c83f907f6241c7398737001a00cc570901b0d1e098430a880b04b61d942d9901311c60a3c7c68f7b0bb219a45304011800e016c00080290021006e003805b181211ec0008367004630144a6800f002e24443f3801a80530004604836708f6005c007805b000e008c2b58a53008d008e4ea88d4802f302400780170046000460287f910ee2e1c00389d90d6e016c23d83670d7625342e384ad0456295c324886105ca0be41688029006224cc2c6803e806301d45e587dd0df61ff402c402980020d9c3fc822b0a9a24cc1fd89f4804730145c389d9179a01443c840178002001c02d8031001e301402d80011812001c438801708f60d9c4918a5b129a23541fc83fb0ff2013c011817901321f243d080070002301441e88a10e15008e60289030d6e2e4c3d9801f128e1bd4071401f9726251200bc00f0d463012007c05b1812001c0008c050006003c00b89d900aa2f2c5c18bb70efa085c50d847b06ce253425c845f0a6616341fc83fb003e27d43f386db156205b43d889470e9a12944878919048208ec17d82f904fa12d4191817f00da1e8c42540179b1a11dc72f81d50006016c2638f87000230242658f391ee6001c602802308f60d9c01b8fa9002e00dc0008c0906ce008c02d80070aba085c02782c3002612bc0cd88c305760564266821d03dd005e70a85db0fce13dc5908e6701462a2433588550086000c59087e7180a19ac42a8a89001e2efc5e4880f0fc6241400b803b0052180c4a7814b118e2e2c1da89c512d5010e74e8011042e24cc50d81e913a6389c1fd8393074617ac137832307ee2a3c03285ef0c42017c2ec8a79203615bc021853c80bf389c27b8e150006397c6c68c0500be239c3a68343123204546d2405f8006397c6c68c05134200f4144403b8002302402d800707fa0d9c53940378002003c001805b000e30145eb8bbd178e330453187e700622c844ea8a7b02de0a04335896b10aa079c4a782cf029e0442018c21718120d9c2ae898b0c921fe40cd82e505f20b544f283c108aa16c43998751099a20dc2aa834d069627d43c084b70a2208042af4011842e0042012cff91fde3ff480a83e90665003e0018c05001e101c3f38007042e016c604800108f60d9c4a6802513b22aa45c1877d0a661b6c558816d0f62251c3a684a5121e00c401b890f12ea222c2fd8b831552101c59087e70e0a0d543d1817f0f121c4c03140379266010c2c68b1104761e8c4984025800230241b3847b180a016c4a6800f0fce001c10b8003004a24cc50d801311aa0fe401d84a70ade010c29e835707421d344b68037128e1a6c2e5846f0b3100ee0038c0900020d9c02d802512660fec23d88d514363ea4602894d0046363423b8e5f03aa003c2ed80a31cce13dc3f38e15042e017c00184c71f0e3ce47b9901b12c6045c1c98a2b064601b403580651c4e188416a826f031e01a4133898707ee17bc0308e9d151e29e42ec80670d3239cc111833d0b4636944d084310075019e59087e70cd621543be885909aa0f8c3558713118e1912031c6730f39018640780bb0309009600180011812016c0038217004a129c030826d07f20fec0064061801e3014001800118120d9c23d805b129a001c10b802513aa1f9c3be85330db62ac43d889470e9a00c40d881af05aa1482012c00118120d9c23d8003180a003c20387e702de263c140896b0272045c030817b155a28bc16b81ba802330241b3847b060601ac2cf801f06460f042d88024801f3014003805b058600046048217000611ec1b3894d0022003c4ec8aa9170625d44b487e70336013c3828b0b026e26ba007c001000e1574604836708f6016c4a882c3042e003c000800700b630241b3801108f630144a6855d0ff2085c001806316421f9c4ea880f12461bf440d89051106128448587251396197c3ce8673105a20943d88ac5128d018e324898b05ca0be40e681c103360b541e089e50b6211543a884cd0e66157c41b84eb09ce0d3432a400f9266013c50d801307f20fec257819b13ea1fec46182bb124612ec00784cd05f21f243a887330aaa0c8c41b806d09de214442e855e80c330240008c050cc218bc31c861c80bb1fc44078ae3124a220c3c2405b8c16001a02cc6590ce6072a00cc019030901564ec8aa917062f343c84053859e2e4c3be872906710146481876d15c9011e3f88c0512221adc54481cf0296) (q (ReplayFast.packedGroup 6 0xd9c007824a8013301400480030d6e00145c38877000e003460389d90002182c4948c0906ce1b445d18581001600443b986750a2a12144a689111071002e52080150ba9002600280070012181c2538001180a0034604800b0fce301c5c18aa9001e24a426c80130bf627643be8ba306de005c1fd83f90ec20d5c4b6874d0031005e6028c0717062aa400780170bf630244948ba30da20b6400087f70972121402086d914720e743778431009219d40a24013800e181c25380011812002c3f382170ade30145c189d90efa0dbc0068c0703520adc0098593055e0d5c0f681eb12da1d340e884f9129e0eac4a64013800e181c00d82170002129c2b8899f0a82152c1b7844900261d4456685ac801300346038929181200145c1800713b200046028367001221dc35b87630da22e8c3be8581003a004633e81890f8a2312004cc05001a301c0028b831552003c00389d90efa01540048217003e302449482d90022327437785fb16421f9c00b8431009a256c4ba83f5162217540a187a300561b6448785910eb622ac4284011980a00145c1800713b21df4305800118120d9c0068c0712520a7c0188189004230140028b83000e27643be8c090c160034603892900020d9c14f803103122aa40078055042e0b64161817703361ffc0ce82d500221fdc25c847d0cee06144ad8137143100864b68b210fce323442a401f800e085c6028005170627640008c090efa2e8c02a860b06ce003460389290b3e1294161896d0bf62c843f3894b0031007633a829f073a10c424280ad003d00660c482cf00621d04376842e802f2edc203400f97961bcc53d8705010100160038033027a00cc6048017000e129c000800f001a301c602802d0066302400b8007094e00040058c051642001448887b5005e0cfa002cc05001a00cc0078007002e129c6048001042e0f94603856f000a1bc400c81af03620b540fb40198026087c04283a309fa0cd2002c033001e001c00b84a7181200040058c05098e3dcc7c3800d1b1a11dc603873f1b46009c39a8e150046177427b8e5f08ce06fc4e38267130e145c79c80211c4e0724570868f1f52107c1488929053e1b4410b8b2106d215bc2658ff90fce00740198c09002e001c253800100161f9c602800d180e24a4007829f042e2c841b4880f117a05cc1678189004a0ff401f877d073e172c00c899900090096602880f0fce301c368800104da12e43be848513ae0eec014401d9d3a0d0c4d489a71f1a1dfc15f861b004a0a342d4866b1512215401e82cf1ce6007439e874b054216e4403899907b100b600184990d6e24440d781b105aa2a7c19683450caa266c112865f0cca2e9c2e582370f8e1f14016402f8cca197c488876312da0b040294029873e0062010c007001e005c253821707ca00040198c0906d21b2c2a0801b00ae06a415b854b00263052007c007001e00cc09e400f980a003460389290de61b4428f8a990066302400b8007094e00044ea800f0066302400b8007094e00040058b2113aa30140068c070de6122c0368929053e2a6436883690ade00dc3f383fb07f210e43b08357077a19ec1a88954801f000c24c800f03620cb41158020802f001c00b80330279006e17b85d308f2095a00bc00d180e006c3348002801f001c1fe800d180e30141fc83fb12221f9c36886b71252000453d8a990766003c00b87190eea2bbc1c18b351636085c3d281ff02ae0112010cc07125216541f582db009611c200dc033001a301c0038c050fce2c8401086f1042e07dc1fd83f907fa27d400d8b930f6a16043be88628037131c604803300423e1c7b98d8d08ee30140068c070e7e368c01387350de2001c10b81f707f20fec4fa8e150046177474e89d304ce261c28b81bf0de63ea43f384f71e7200042658ff91cbe051c01483a51c4e1da4550859f06ae39cc3a6801b0b463a1c4d08235075224aa010cb21180a1f9c0068c070da224a40198007053e07dc1fe821700422e4c32789110b021df436d8a0d0cbe10a41cf895b0075008601a8e9d00423ea40068c07180a001c0fb8f8707f20fec494829f09ee3ce42638f730066000460484cb1b1a11dc39f8da3004e1cd47fc8e5f014607a44e985eb0a2e00bc00381f7006a085c161887c805f38540a381bf00520e94713856b005e39cc4d0801b0b4500d600381f707fa30140068c0712520a7c48280390d6e2e4c3da8034807330140068c0712520a7c0008c0906ce00cc0b98021002624144078007042e07dc1fe83f907f61b4428f8b210fce00fc1cf80390032172c5c58cbd171e010c00387bf0d420b0c00080070aba085c00684950ad6128c357866d0ab60f942e980730156021c13e80af099a19fc60a81d30abe078c1824043917a0b3c0c4895912ce121454d8a37129a0ed44cc8a1f103a159c31084b50e3e19bc11d85130532158201ccb210fce1df401d86db0312256c01c403f980a2414003821707fa00346038929053e1b4428f8b210fce000460483670066062c33b865f07760b5423e87971536057c1d4894d0dc603244a384b50b962e2c5c7823b05861b0a00cc7d5003100ee3be81890f6212542dc856b15b226640934021800e07dc1fe800d180e30141fc83fb12520a7c368851f16421f9c0008c0906ce00cc01083b3001e122c21c82170eea01b419183d30076) (ReplayFast.packedGroup 1 0x3800907de000422c8005001a301c6028003170e182c604865d05b22f2c4d1800e80070014602800d180e0024003800100062e0c554860b1812))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000a060000080a00000000000000000a0084000000820000014000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000a060000080a00000000000000000a0084000000820000014000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000a060000080a00000000000000000a0084000000820000014000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 28, 53, 59, 86, 91, 101, 103, 173, 175, 183, 205, 206, 213, 215, 230, 235] 0x84000a060000080a00000000000000000a0084000000820000014000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
