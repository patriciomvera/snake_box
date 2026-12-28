import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21642a849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e470881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc217c2d84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2844e88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a2334658c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x128820))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1722dc5a8b3)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10f1d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc558a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3182b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d4598a5) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be3746d85b)) (.fork (leaf 0x18628c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3344684d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb155b2b4)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe16c2981b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13e2744d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x87)) (.fork (leaf 0x1da2f45688d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546689d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc59833) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842e859) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043e879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3346584d)) (.fork (leaf 0x10c16d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744c895) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee39c6b8c7)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b435865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x1a224446889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f636c5d89b)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19631461883)) (.fork (leaf 0xe61ac31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb5563234)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21642a819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x20238460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0x12581a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1b23542c855)) (.fork (leaf 0x1e62d459893) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1cc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232462889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2cc4a835) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x15226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d42a835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b23544c859)) (.fork (leaf 0x14622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1941a825)) (.fork (leaf 0x1822c4578ad) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea394628a5)) (.fork (leaf 0x10e195) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422744d895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x106a0b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1962ac45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c234466851)) (.fork (leaf 0x1e61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x15a2ac5288d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x110197) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11b806)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1b21842c855) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1101ef)) (.fork (leaf 0x17a2844e81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc5588f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x110a1f)) (.fork (leaf 0x1762bc568ab) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2644b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0x10f18d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc59893) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043c841) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239452865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43582d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f1a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a228448889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f636c6585b)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a233464851)) (.fork (leaf 0x1e61d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c638a7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb6565234)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xbe1742d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744c821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda1ac32863)) (.fork (leaf 0x1762dc59893) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3346584d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15229c52889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2744a893) (leaf 0x118629450))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1da394668c5)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc33857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x17e2c45782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x720dc1a833)) (.fork (leaf 0x1822c456831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c436831) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb4561234)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62744d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d42a835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6704e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19231c62889)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e23c4580f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3345688d)) (.fork (leaf 0x1161b3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1be2844f897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x14624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x114195) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422744a88d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e42c839) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1121cb)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x16625449883) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17a2ec568ab)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x124898))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2444688b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f470881)) (.fork (leaf 0x17a2b45582d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c63867)) (.fork (leaf 0x13225c4a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8569236)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21642a819) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e460881)) (.fork (leaf 0x1da2b45582d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb215c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1422744681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a23346588d)) (.fork (leaf 0x1da1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639471863)) (.fork (leaf 0x1a62cc49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17a2ec5a8b3)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba354698c5)) (.fork (leaf 0xfe1dc39857) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2c4578ab) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232463889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11018f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d459835) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10e18d) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842c851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043e861) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0d416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a2ec5683d)) (.fork (leaf 0xba16c2681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c698c7)) (.fork (leaf 0xee19c2b837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023846c8a1)) (.fork (leaf 0x16228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394568a5)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f636c6589b)) (.fork (leaf 0x19623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb5d64234)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21e42c855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e899) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822fc5789f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2744a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1f63cc5d8b3)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1cc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d452895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762b4558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11a804)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0xea1942a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1101c7)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x10e1dd)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17e2dc5783f)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2844f897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x18622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722c454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10f195) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d45689d)) (.fork (leaf 0xba1542681d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10e1ed)) (.fork (leaf 0x17a2744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43b875) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10d1cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1622bc568ab)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1b432825) (leaf 0x124818))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc39833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f47c881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x111197) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb7d68236)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5583b)) (.fork (leaf 0xf21642a849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023c460881)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2744888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x114a27)) (.fork (leaf 0x17a2744a81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba334658c5)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d855) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0xee1cc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x16a2cc52835) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c698cb)) (.fork (leaf 0x19224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c43786d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f47a8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16629451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4d897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742a84d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc578ab) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3943a86d0ce19832c4504a)) (.fork (leaf 0xfa1b435865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20230440841)) (.fork (leaf 0x1101b1) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc39863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x10d197) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb6d66234)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 101 [102, 103, 109, 117, 69, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1b61742d81b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc2a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7)) (.fork (leaf 0x17a2b45288d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f871) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3346588d)) (.fork (leaf 0x10216d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c45788f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0x16224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b634c6585b)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c434851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023fc778df)) (.fork (leaf 0x1762b45582b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xf21dc39837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a232463889)) (.fork (leaf 0xde1b435863) (leaf 0x12681c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d459835) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17e2844f88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f637c6e8db)) (.fork (leaf 0x18624c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x115195) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17a2844e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1131cb)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x16625c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x17e2ec578ab)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0xda19422825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e478881)) (.fork (leaf 0x1da2b45588d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c6216bc6a30d350b4e2518b8d094d033e05e80cf0cdd053e7ac814f1eb509ee58c82a904f50b4675983ef1d690b2e7948f2b143a287c0954271905e09c2164c41d170a1062163ce871d350b16779814d1de90af67bc82bc85870dbc20c42bf963a137c195415182a23e0a15ec1511f010aee5088a0f16510ae62278b1c856f185c32642b5956a2abc5944275963209d45b78268856720bc30a864c855718442e242a38d5204aa150cb1d09be0cb214fcb1509be091214ec1bb0a0505467be81511efd0a6e3cc879702450a661208a84852f20645e5881e851f19a45d5866a851b1e543c98122851720bc30a864a85032e1c20d427b9632074413442719632210c0e1827281df03bc095425f905e097a135c88d153e2772134c2711631099648d812284c70cbc58e425f930a188c325425d962a041c26c817c84af2c5c07d8234849b0fb41f48128848b060c58a4243951a2f5c5444241938a271c0914229933a268c594422786f20dec08e4225962e14ac050822a8447222c50989de84430ddc1ba811c843f2c5c11a8b5d046108761b283610239086e19a833b025108667cf8fae834f069c6fd4217834e37e210ac1a71bed084e0d38df48423069c6f9415582aa342a107c1551a1108360aa8d06840f0554682420582aa340a0adc15b19f907de0ad8cfa83eb056c67c41f382b633da0f8c15b19e905ae0b58cde83df05ac66e41ed82d6336a0f5c16b19b107a60b58cd683cf002c66741e1830232120edc181190507660c08c8083af060463f41d38126318a0bcc17918a5073e0bc8c5082f705ec622418982f6310a0aecc350312057461341c98312308a0e3cb0d0bad06ce215841a836318bc5708820835f0dc408e41ad85e20ca20d5ce0f1c2206a61798b1c834f37bc0008df082fb05fc58a417196261c6c5cc871882df316c04c8c5c814717cc0518b1682d7334c0998cd482b733c46798109962a04243658b1682b333845ab8ce282af3434687813f827e2c520aaccff0296340204eccc319822d4464f400b801632c465f400b834e02740c08c8702da31e40be8c6902f231640ac815702b605ac0b7815500163eb47d58be88017002c5fb415582aa30120b7c16f181d05ae0b58c1c82b7056c616415782ae30f20acc171189502760c0816d012605e40bd8c9b193a322c6428c7518ee31b46328c53188a06a40ae8159184a309c6108c15013a304a0d4cc350cc630c20d3c18102da024c6568caf193e062c64b8c8518ee318c62d8b4718b9062e64f8c89169e322a0c4c189182204b4609418982b230520c0cc7b029231f20b6c09302fa319a049c181031205b40ae8159186e30e46188c25184e308460a8093182506260bd8c46830305e462a417d82fa05ec0b88c4882fb05e462b417b987e000c6204179989a04c4627417182ae05b461d415782b6055c615415b82d6056c60d416b82de05ac606416f82de05c47d58fa917cd05c60058bf482df0554601416d82ae0574614415782b6055c60c415b82d6056c605416b82d605b47d48fa717c905b60058bf282d70554600415d82ae056460b415782b6055c604415b82b605747d38fa517c505760058bf082b705545ff415982ae301c0ac815b1f463e845ef415b80162fb20acc15517f5055e0ab81591f4a3e8c5f0415980162fba0abcbfd02ab2c3c5fc400b96162faa004c009172e002a0a9c009172a002a0a8c0091726002a0a7c0091722002a0a6c0091716002a003c00916ee002a002c0051672001a0a5c005166e001a0a4c005166a001a001c0051666001a000c0011662000a099c001165e000a098c001165a000a096c0011656000a095cb11161a2c92094cb0f16162c8a091cb0d16222c8208ecb0b161e2c7a08dc00b1612002208cc00b160a002208bc00b1606002208ac00b16020022089c00b15fe0022088c00b15fa0022087c00b15f60022086caed0015042e567800a820b2b3400540ff94a2002a07bca4b001503c64d9800a81df22bc00340e99152001a072c8a7000d037e43b800281bb21c400140db90ce002a06cc6dd000d035e367800681ab1b3400340d38c1a001a068c609000d033e3028006818f17fc00340bd8bfa001a05cc5bd000502d62d98006816716bc00340b18b5a001a057c5a9000d02b62d380068157169400340a98af2000a053c577000502962b98002813b15c400140938ade000a048c0070ad60012046c0070ad20012044c0070ace0012043c0070aca0012041c0070ac60012040c0030abe000203fc0030aba000203ec0030ab6000203dc0030ab2000203cc0030aae000203bc2ff000901d617e800480e70bec002407185f20012037c2f7000901b617a800480d70b240004069858e0002033c2c30001019608d800480c7045c0024061822a001202fc11300090176088800480b7037c000405381ba0002028c0db0001013e06b8000809b02d4002404981620012023c0af000900fe0568004807302ac00240378152001201ac0a7000900ce052800480630204000402d80f60002015c079000100a60398004804f0194002402580c20012011c02b000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x2e0bc800b1a8105ee0e48d2482f311040ec820f03ee05ec0bc8cec8883072469444378392349a0edcf8903b505467bd815086ff3dac1bf44359ed20dfa1cacf670729109e7b28394829f3d0c0a743839e82053a197cf3d065d085e79d8216842b3b9410a42139dc6084a162cee1058a0e0c77642c5858a3be220fce8d083739f41ffce6707fb39441c8c1ab1c750836705820c840f382410341f59c0e07d21c2ce0303e506ae1088391070a38040d58e12870b0e1471043919c5638b20d3cdcf034d07ae6e581ea83af37240eb43899b8a073a108c3fb04220e246e183911bad0e261c48de487f736b41fccd9707ef36041c5cd6b070335741bdcd47040b34cc0f8c1351a3d07a66638188826b0de409a820503e2339466281e8826b04d46884379996608666468ca082df30840b741e1983e05ba0edc21903b607847ca41db83b63e7210cc21906f207847c9437983b63e6a0a7c14f1eae0e047a6414f829e3d82197c32f1eaa0e047a5432f829e3d7a10bc2171ea60e047a44217829e3d7210ac21507063bc210ac2c51df9084e10983831ddd084e1628efa841b083410981ab1c35084e1c28e28841b38ac71a4207840e08340d58e18841b0e1471342079c5638ca0fac1f5040e06ac70b4207870a38920face2b1c6107ce0f981f5035638520fac3851c4507ce7158e2e834f069c0f983911bbd07ce1c48dec83d7085c0f583911bb907ae1c48dea83af08540eb83911bb5075e1c48de8839f084c0e783911bb1073e1c48de683930724106817b19d207d20e4c1351a2906260c4820703e607ac6734189826a344a0b7c1d706f605bc0e7818903920e2a144cf4f03de3d420bfc28505060a240bf8b1280bf017c58b40e1826604e408080e0864f00041bc42d782660b5a042c13101090c9658b80fb065d0aae5078a11064e0c9213bc1310555002626d800908921532139c64d1746194a0b2cb1904e62d9413b41538862054c25e854882c72c4c0b18b5302c90a5e14b8b18816f052405b43f58f9e2c5a1f9c71d16250fc6000887a87af054c2a443d590362c621e9c81716310b3600082cc879704cc07043c582961b82017c12d005d06160c28b14860b0014182411f8296047a0b4c16916250f060b18b1282bf057c589416782ce2c4a160c1330d3508be1178b16846308c458b422d845a2c5a003c007058108ce1198b16877b1c4c58943bb8e362c4a1dcc71516250eae0a98ae886630cc458e432986522c721d4c81d163109e613c8b18874f04c42e243a590322c621d1c81516310e86004854c83db28c455189dc82f707b40bd8ccb198219fc661417b996205ea17dceb305f63ad21cfcb19105e0c420b0c16116250e7655d878f06a90e6e58a8139020205f21ccc46102390e5e004854c87170e2c619417b82f632e21bfc37f1ee50e561bf8f7082df05bc62f437b86f631ba19ece63067a39921c9cd930fba365218bceb3128e3ad2039c31500e60c5a1c8cdd502b6374a1c7cda11b46364c6ca8d8716e635fa1c6c7c7162d0cb620c8b4d08450c663178814855b20a440b41ef89c22c720f3c31d167a0c620e9c46b09b2128a0c5c35708560eda0c3c1871629060658b8237046505b658c812f050609e20b5c4df024a12ba0adc85716320ab442f8b1682b3112c2f8866882af0cb458e4155825a15ea07ac0f50d5e2c4a049c3eb07ce2c9a005c15903de05540ad817919de05ac0e981570016024c0b68181199e33440c581e71916330c31c8c5c83cf318c63b81e71916330c32b8c6c83cf32146398c83193232a46588cba82af055c64981e7013a32920e9c1e7013a074c6548cbd001633420f7c1351a3105666968d2b03de346c0ac8d1c83df05e467581f7041e076609a8d1682f307bc0ec817b197a05e40e98caa83b333340bd8cb1197105ee0bc8ca7194a062c0ae8c8e82f305740ab8c9482bb07641c6838f02f205ec1c5815c871f05bc630438d86f631c21c5cb1d162a30c402c8c2e871337840038de2870b38740028e1e87073b9c15c8ee887030e047a28a351e8d0e065898f4509963d1a1bfcf6f15463db20f0cf8f02a63e420edcf9700123e620e9c157193207841bd816d18e9055e0ed815702de074a0abc37b18e504d668681351a1a055c58c86ef1a1d04d658981351a1d08ae1158b1686fb0a341328a8486f731ac0518c6c83070d6416a83b682ff15fc325405d962a05fc02e818286f30bac166437792120d1a1bac9e1179e278a1b4cb1700be0d7e04f812886ab2a145e98a8c835f0db40d74235846a2c5a1a9c04d008e07f21a8c4d709590d3e1ec807107bd04fe09f86ef16310d3633680c7069719e40954349836e06e408e4347953e26dc5474345896612f45934343962603b40c68166810b06e4042434188e611c408e40c78cda031c334433f84360c5a197c2390465017e115823100be0cae11d8128864f1a3c3488b28864b28545088a0f142604ac344868b16510c8e7948a171e550c860fe8b4304010a76295829c863f1db43b98b2880df2c5458e82bf09be0a7c194817f00de0c4e02e812884cb2474132431196321bac3cb8816860722cc09143019eea14dc7bb42ff9632213c3c7881a85fb20bc40b42fb92a2253409542f98a360eba17bcb5b03090bd61958b1c85e735246af42e59b2608fc6ca42dd8cf619f415a427384e6)) (q (ReplayFast.packedGroup 6 0x58602281608643038c11c83208b43225c1f8459f95422a4227dc43b09f5166e09f84a884bf162412f4599936e2ae45484597812a0eca2aecabb150913261ab80c1088a15720c1c35905aa13240c1434b8cee0d2a2cac2df09720c522bec66d174a19c2031c1fb00c607fa1e5c2db063903e607180f907950bbe1ac82ef0955158e51a84a680b3016458e429995760a6223cccb101390eb623c83ac8a73025c2be851b08f32e0c1d744378a1e0eba144c2890a710e162b18478842f0a2410b42c58ac60b120f0c1e1086d06ae29f838482df078429f816f035639620fac53f03e90dee0f0816f06f636d2103c53f040d115629f8454839307840e4417b83c205ea09ac16f03c204d20bcc1e102f1073e0f0853f02de073a20dc16f03c214fc20d437983c205bc1bc421182de14fc0f0821083e705bc0f0853f03e639fa1c5c16f03c20e2a1bfc1e102de0dfa2b2c16f03c20dec6d741f183c205bc0f841e983c205bc0f4409d83c205bc04e420583c205bc1028d888893002c224438385120e0a0a7c289029d10d61448434865f0a24197447d8aca11f223dc56508f5084e2b18212842b158c76c82148b27159478245918aca3c1a09dc61b0c3e048a09bc137027604720a3c145028e04722c7c2e51b41106622284188b1b243448781228b0f2aec2aaca9f0aa903ce5898045052203ca2c1c4df0282128a2c0cd9304aa3652020c33b00820c6a2bec0970a360eb22bdc78f157a2a120b2cb19050a05922bcccc30cfe33022bbcc890c32322a0c4ce8b05a206222bac0f50d5a080a2b9cb190f1e2c6417f884f177a20522b8c9b709a2278a221c4870886048a2b7cb19027a0aa413c456d911604aa2afcf290abe3caa2b5c16f03c207c46984569866e0ce459342e984360ba4198456189820494254441d963a39c419e40ff81ee03fc504428188660a0420e4443953e22144ee400b83c2110c2b48d2f0ace158400545698392002a2b3c1951a35159677f89bd1e01078667080f519c505be2b2816f0b1607822b2cb1303c2012c0b745639dba10f476d456182f605e22afca25144604aa2aec42f084902b633780ad0cd1156e33d867d165109de2f5827685db0bb4166402f807a00ba2acc6830d022ca22abc445065915564db8a8884d32c6415482688aa7350c0d18d448aa3364c3f38d948a9f34c41c041899d2605767538ebc813b057404e81888a9b390472b454b9a861da46a241959a8606546a245499e1e3c7a2a3cd691ae1143628685028a8b364c3f58d948a8706fc0e0811c8a833aac760453f9bfa0b846ff4269827a09a2059c3b901660eea29ec11f025114ee7908f308a730e0c1978151084e076415e820e8a6b0abc593452d9ae2361a293c4d90a2d14962e583a68a3f19cc5d3866c8a3b19dc2f4866e8a2f04f42514513827a144626f84a28a1319dc2e8864e8a0f130458986ad146a278a282c0bb017e0472280c97d13120aea05ac9e309a202c405a83bc89f713040228314896b08bc5ad8230878312d40c34073962601cc24a83c089f31e642768371053513d61d18bbd07a913ce58b823901f6131a278c2ab09a2161413944ef855209f2276c6ed0dd6048a1b8c58302a9040e08183ca810b0dc405d808489d72c5c11d809f045d13a637582d689cf174c33b864e89c318bc4c085d30cee20bc32740e993c603a44ee44db897212da0cec52b0a6e2a120cbc197033a09320e6c1cd01c1134e08e834901c113465098a150255133e09e8125162604fc17e44cd95422a1a25dc4f50975132e0ad82a907a9010e58981910086058a264cb490769131e58b8233169608d217bcb1505ee0912262c50f09772a8c543403b817e00ea25bc4a516ce12b21ccc45f073112d615382b1164d12c64238825052d12ae16a82cc8943143c04783ae893b213c58b449b85b20b3224bc18d03220932093c121024e0e8a079cb13098e03cc0afc15f16be058224ac18d032204a2045c097075d0216050808b0109122e14a828305fd00ee01d8141005d121e4df89c10245115e1688ec086a312e422b8350890b3a3c75444419d1e3a8a20fce691cfd106e0d58e5287ff38f472943899c7a39621c2c38907090ff66cc8dae87f736646da43f99ada360a1fbcd6d1b1107c60f88d5e826b04d469d43919a4234ea1c5c1351a690e066908d348423084420f8ea48423084420d8e90842307cc1ff8e8083e7073c1fe8e6a839f06ac1c88e54835706ac0e781f3042238120d5c1ab1c7d073e1bf81cf07f6371a1bfc37b07f236c21bdc37907ee366a1bcc20507163612102c205070235ba102c1f106f635820f8c1e9040a352a0f4c13503e234da09ac1e9026a348a156c13d163204940a182ad162508665728a4482bb0574220418982ba32d40c48379199107a60ae81e9043232da0a7c14f06fd10d60a7843487070e0c21a44839e4a3cda240cf271e6911fe7928f3488fb3c2478c447b9e123c5a23cced7042911de7588ec688df3abc763446d9d623b12232ceaf1d89118e7438e9c88b7397c73a44599cc239da22ac20d1c91069e6dd81a688a736f40d344519b223692227cd8f1b49112e6c88da68893359c6bc400b8016355a221c00b1aa9110665a81e882bb11040ae8c908883323465141db9f0e076a107cf8503b507de7c38f8a83b33e147c5417982f234fa0e4c1791a79) (ReplayFast.packedGroup 6 0x1aa429c80d702e107460de81d107a502c6058864e8d1b0d3c02f422f865608ba11bcb19036a15ba11ac23704691a26043808d0d5615c2339c88b0d11182e29b852b068d182614a882f0d3109566c982551b2915de5d3867288330524095432786e6242420c422184420c9a213c427057915ae1b7855688371a342bb8c9f196215e420d43018d1a15dc2b5428986020a2220fc609083d05be34685770c1605ba1bdc5770d1a0dea231c60908c50b1e30482c6826b15dc09a41cf8aee1a340e746a58aee1a3420d43798aee1a341bc42118c121a342bb860b04210e2e2bb838a86ff15dc346837e8acb15dc346856483e315dc34681f083d315dc0f4409d8aee0272179c68d05e50816346857704091126346844880171a340058d671af505461808150857b0c0415e46a18c123a0a34fc68d1ac91a763468d62887f1824742442988522c9c21f842283e71a3430485771c9e07ca34dc2e51af91a6658980ed02d2019410046979546025c1d646959b3e35a41fc46938d1a15dc1c582f30ace07c21fdc3fb03ad17b655085ec8d232a2c5ed860c889b11341d0430186023dd45628f7686030c0458b438f9b1a0e3a0ccc15b04ce0f520cbc1970332024a347c64f1736194a12ac25504a204a2346cd59037a356a2c7c4c1096d071658b8d7f1b16163a0dec1c516321e440de8b168a1b14ac286468b8b6e3c82344ca1313c91a1e4c0892e8d0b0ff40d5404b8b16012c589431d85be0c72252c399028e1292101c32b025202541014683942616921f0c3e116960f8a340cd6905ca35c42e44431887610c233ec4c3094d19ee22e84da8b87048c2e183f08ceb2c7426f832881d703ac070466d8656131a331cb1d09be0ca2330c32b046911e62bb8478877735cc6c383ba8cbf36ac4068da88cbb047405083d88a1b11741b7850c8cb31e043c181228caf086c12585688cab17c44a046518bc21114316464d825e192626084a68a73281c5e88a08844f04e40a0822688630b7c29c4429885210c2323c1d71b3a36ca322c3590239190e03281288c83014411543db87b22e0c1ed463b8c762a1231fc1b504f118f61d78047076d075e30581d68357182c0d541eb8c1607aa229c60b08a5069e30581a6839f182c0e7441b8c16106a0f9c60b03e518ee5e28a8e8c732a4c2ad46378c2e26144bc4635805a00c4115403787c600dc1ec462d88560d5c212462993221624325462589be0b4a310ce5d08391876570891315090c5e18b8e9e8a8f36841c783930a8d07ee5518aa103f5186e6a187711a890eee1728d9c81b302cc06c83ba8c2703d44db826a8c23001409543519e360d4478542d793820b5a150cb1d04360a822d1cae10b4508f611e8237164d183e0a5821a85831b14160460d86e62a122c8c4c704720da2273c5911732139a305cdc1052a36fa0bcc1791a6234e2304ce7b06e639e2303c9db17b227720c9caa3153e0eca038c06d00e20ed20c7c6270c56048a024c193031e2c9a01cc1290656025401c8049006a02da302c357088a17fa301c6151041180635483ba8b3b1674194443188622c9a2ffc42b084517f62c2864c8503030414045918ba619dc328456d953e13442b885ab0d5215b2228c46908d617820d0c90908a106660cc81a1049914fe1da8b49076d114654f847a8747213c1d1444b88a2112c6c98d951b1635fc5b98d7c88fb2a844ee410b93ba042c4f0400f801e00540d782eb088a0f6223dca8717922a3a1e0cb1507d60f9c24b83c0842b085423e41f5842a11ea0ebc1d703e907260e48d5082f305e46a9447d8b2211f2162c5911e2908361628eb91da1081e103853f041a392a2fdc2071c8d164e1038e44858b0b142c942139daa084a2f0c0c30bc10a5614a8843162501be2d6806e8bf307142ae449b823a0e6424d44ef850a030409e84ee8117146c04545af954616ba210c4450841141e25c8506896312c458c45f7953e26dc54342ef88d20bba16cc45f06b20b64193410388d6040a1cbc4dd055e0e5a27ac4f51631071e04c81c6872307841c845f595722a3a2f9cabd151517be234846b023917b63c28a868aab241455c85548bd72ae412145e789721292176c46905d9179676982128bc70a1c13f8b268bc3031408e45df9426225450245dd93160aea1c2c38508f5016602c8b14806b00cc01a81fe863f350c18f8d44834b350c0d28d44896b0c1c15f404d896a2c5a024c047009a07fa01cc039009207fa2ecc64f1732194206cc0d902550eae55483aa8baf0e945e383d2860722d418145b5962a04f42da4169962605a459f81668bab18946458cb10139173e03b8128807f07ec01f82008b9b2c5c6be83930b93361c6ce432b84720caa2e3c3630a1e140a2e2c6a913b9170e4888915024517065508570871f368c1c78d7d1b0d16fe4db84d1141116f658e815716fe0bd224dc2eb06b2126a2ddcab9068d05562bf81548aa315442a2812a8b7310f44c2831a8b6f164478945b589be05f22d9c2db025116be54f85ae8b632de41d941038272040a2d3cb190c6e169a1eec3df16fe0f722d4c7850f1e16a22d7c43b012e0eca17ecb1909da0bf22d3c07d00f2169c58c438d909e0e322d6cb1d162a015426f82f500520a7a2d5ca9f136e16922d4c321162d058658984c102c1169e41484ed07a516964ef8bb313c9168e3c78abb1521))) (q (q (ReplayFast.packedGroup 6 0xc36570860485af14c42264209909e089c3c78067137a0b8426f839d15ae2b74104861505ae1cbc312813d0e690b5e417878f0b5614ec2c382ab0e4a1632104c70f0b0d073638285f70c1606f402640e189fa16aa033c4df0e3a136c11382d70f2e06f418683a3031e111417085ab153e26dc50a8a13141e07341d182e1044e16ac50b89b7061a14bc54f82d7037a063c22284df010a1c54387860b00ce015407080f513ba130c254813902ee06bc36140e181c20822033c3a30e2a02144db8a9f088a137c03384ac839b13f441786150e720d2c35884f304e613442c585890afe0524273842b0536163419f8993131600041a384c3056a277425880f5039a1784164406785c2137c261830713ba0ccc07a806709a50826222805500ae06bc08e86c3069e0d7c0338b5b041205cc04f853c85af137c38e84df05ae1d1c39f8b7a8e8f0c3441783a881d706dc075466b8ce22ebc3354745823a0d240754743810a1c5408e42d7844e0c341708a9f0bee26dc546890d0a2616ac4f982d70275063e1ce89c7138a144c0c785728747137c38e83a28c4f189c2b941db953e076a09dc82f02750e8e1138b170f1e0c341ce89c7138a144c1d14603905e180a186c4df15c2160c25184ad088a04e40d78423061917ce3c785f28e8328842ad473f827a12ba39ec717023a015c12e473b8c2a133c257413b82760f4a0cdc19b02511ce60ad82a90e691cde02a82f4846b0a9c11a45bb865615d2297c9050b75002629782b100111cd64178615052d1cce094821b00aa0cca0eacb1703aa05d40bb82248e63141421984248e5f04fc169472d827e189238bc1410e2d093e129824f0251153e2a785670d951c46388813900dd1cae5148b288e533ce419744f189e20aac2e985d88e4f1aa450a89e08e4b15fc13943cf8d0a1b521e4c3cf07920ca2291c52308991c8e02c86688c93049432447218352055a32cc8290cb20f4a24ec1bd0376127427a46e38dc62c5a2e4cd710b921ada0b5c4c102d5153e1c8854f0d390d7e010835e8e3f28d425647118e220ca238ec13f09451c6e26f85830e2e128a361c3250d851c6616783688d870da41afc07506bd0b3e02a833b0b79089e16782270d860b8422e84fd0b551b0e16782270c4620bc26f8513094612b409f82970986188c41784e10d621c642b644fd8c4620bc27086b109a1089e167882f05c2089c22e84fd0c2a16ac35884d109ce10f42228422844f144c167882f09be128c09f82270c2a0a5c25684c30d621b0c38cc84f0a1a2c5a38bc13902391b0e222856d084610f427342cf88660b3c03484fd08e614142228424859f1b0c570871509be144c25184ad02720c1c3178573162e06ec2958445010a047403382cf066601540ba81770b211c5602b803a8e271114212471180ce04740a0806e8e1f24241b985568e172a2c5ee8a8687530f4c5d783a88e1320ac383c62307a51c164db839c8e0736740f546ef8b261bba36cc92b124a10ac36c43939ce210fa148c6850726114a0b0cb1305220582369cb1d1c9e0cf436941db890e11ea0a8c15103b5171e0dd85c68dbf0fec36f81d68dfb3af4109427b9632178413d463f96320aa431f40e781ce038237dc5fb1cb50a260fa82888deb2a7c2d1420f8a1e0d6c14e41d983b2083a379c03d06810a2610982888de302741c046ef9cb61b46738869e871b3ab4242838c8b4726dc2d146579ad235c41fb86d088c73ab476044539ad20de4342869b0355092632b82490ad10b0e22282c284ef020403c8276840f114c10341a7834e081a22ac45308a907de0d3845482a305440fb41d982a2076221fc43f08c51ba621f8e988d3f10fc74b41c983921a7a0bcc1790d3d07ae6dc81ea8d3b353c34e45a9958a14dc58b45918b222c5a1d1c3a316310c6618c8b188a1b06ec28643e587da14cc1ab8445013e0bc41f24565837a16a2277c1b509dd12ee4de84ba833318c40cc453b8f1626ec36284e887770eec2e6438d9d823af429d42e3962e17c41c642cd85c60b321d5c993075506ae2b281aa8dcf025405b46e58ef220821f1cd9d07f50eee1f183ba86f70d8c0d941d786f6075a31fcb19050618fa371c52b0d6515de1a5857706990a2678d8f0b06460a22370c2f307ed05760ae82128d4339bc35043e38dbe367201bc03707c50e8e0c783a28dbf0e4c6bf43fd87fa06aa36ec0f513b90c6642783188db70b1479046d9862a1b5e025864a87fb1af41fe46d59c722c74727833d0d6902c6058864a8d8f34745898b151a62065436346d39cae1b22368c5cd05ca3672367c35701260f8a0c0cb17054e0602366cdb703d500de01b85cf8052173a365cd4d0d3919760d7865c8d9339b435046c787020bca361c36f0aad0c1619a830481a7034c497422d96da08b2360c2f31ae50d3e026834f06551af617983f88d770d5c126835e872b0b7413942bd872a0af235cce431cad1a561ab842287b30fe4342420b9cda1a8474942098412082c1ec455184aa00142a845cd9ae635f42e68d870d290d7e1f183df05ce0d7a35bcdb303ad1a9617582cc86ff0dfc0d5453b83ea084c144c47f0b6e14ec14442218442047220fc6a5083e0cf235ac3ff083d09de14682768d6713cc1b445f9838606d42fc8b168d63161433c827284ff0a9413f82788d5f0d2c13946ab95662ca2353cb13142a) (ReplayFast.packedGroup 6 0xcc1ef43b18b620ec21ddc1e1162a34c469c854e875335c40e28d8d0a8d0e8e58c804d1629081623c81e11a721b2c6b982050776075a197c46b08d21412160cf31065e0b021cacae112122a1a1c6cb1509e6137c58b839b02020154263824d06560b6c29f438789aa129a1b6cb1706920cac29e40d38ba6034c327435586f21b7a0d5cd7f03550d3e1cc8744861b297452b8a0a858310d421381d885471a7c236838c8337350c6a28b150aa6066a14bc78f0ab90a06215859484e72ae430e4165837a05920c8c19100aa0bda135c3630c19089e6b48b171afe0b941ec41d788f2078469c86cb07020bcc32b8d6906f2075c34d83fa839b06f40e184f480db18c4060829680cf18bc036404d809a137c3978445039a09cc0de830d044e26f41ce8b1709be1ce403385370449019e033830d039a0d1a033c227031e09ac033804d0c2a20bc5c686d884e70c340e68227009a2e3413986ed0dd616342fb4273861a20bc26f823f075109ae02684df0e5e073413581bd061a089c4de839d162e063c417861509be18a4222873912560d1c29b822484d70c341138615009a133c26f8b8d094d08fe09e84a6844f013426d422589e6028438c41e7860618da0c7c30d039a063c4de839d162e0134042845f0e2e2e3426f84a6831f0734186818f162e019c11380850e35073602681cd0f1e143458b41db84820b020e6c04d061a1cb4301884f0a1a2c5a0b9c82f0e0d035e31184ce80db213c372404d81ae26f4186882f0756013454f84df03b62a1c547847b037a1e6458b853702e6073439c84f300da0b9c167836880db013454f830d01ae26f40ed847b150e06f458b882f07562a3c3cc8173039a1ce4279844500ce137c11f81e7000a0cd4036422391161a0a0e6caaf156a185441786ed054628a437f839480db01b42c5842b063501b630a882f04e601b416e8a2909f905ce0268a9f061a035c4de81db08f62c5c5438799151e185441783ab09be2ad4112815b0e7213b444285ab055627c41f8817305ce0b3c19581cd01460f34337896b0aad05ce0ed804d01ae26f454f830d150e1e6423d8b17044a1ce427688850b56285c0008743009e2d6c22282230472047c0b98674844b013454f830d01ae26f40ed847b162e2a3c29b8a87037a137c279822305ce0bac1b4874300aa0e6a111c04d061a076c22284df04d6079a104c51902a5076e30a882f06e6242448685570d62076c14d857f04e619dc26882090b55076e417861506e6242418685570d62111426f84cf0ac6076a071c84f0f1e180a06bc615061a20bc1d5804d09be038c35880d7136e0d1c2fb8ab5155e1e6411182250afe09cc33b82dd145215b2112c615105e0a6c2898885096216ac2ee84f084471bb42cd84c30545079e3828b17070e0a0206bc82f0c2a038c358804d061a137c1b9890f121a13b422281e703520bc406b8a6f0e76130c0ed40d7936e20bc30a86b1153e0d5414d857f04e619dc2b684d1176628142b0822307e6035c03641e7809a0c34382890f121a13b458b87390c2a06bc2798445105e038c35884df03ce2c5c0a4823b0ada131c26184a902ea198a0f3c0a10e65076e211856c835f06f40da82fc81cf0d2c2ec40e38c2a20bc026830d00ce10cc38a870f044e06bc0ed8b17010a13bc3a1860b0bee0894269839f01ce0404275879901ea038c10d81e70636130c2c584430dda0ee2161c29b150d0a061958129013e0732135c4df014108fe0268a9f061a2a1c0de8b17088a137c4468a3104d616ac1678663014203d450b832b039a027c39984f301f60d3a113c36d0d4908964db8a31044a09ac1b68226844b28c42c341db88660c340ed862f0a2615ca0edc28103b615cc1b98224835f0c340338715031e2c5c0db8349035e1a92112c6310841028619a83a2809b08fc23889bd061a10940268225093a20bc35884df088a0dbc21180a1047e11cc2388225078a0b0a050cb170a562a7c0708563027a04fc38b83a50142056c167868c878b242437a435f858e1192161c30d058617842b9423f884a089426f871f105e1ac4222836f084615b2112c6310c460b0a0eac4cf06be13d2026c30d084a20bc1d584df0c2a1ac424e844506de108c2ad89bd08ce11c4268856d1452158c5d9813d027e133c38b83a502b62f1c42a84f3162e0754112852b0142042454f804d044608ec11f812b04360f14390870d140a1384139455b884a11141b78423105e185435884df0e3e15b2270cab30ab5108e270842b08450eae51783aa884b109423884730c251096033844506de10cc21286a501761c6a309c44506de1cc2008c011002a184a124c3350676092229ac84f0a69184e239871a8b2303ec09441db8ae6189c31581da8b0f1a9430984d28a7b026c026449d8386127229ac78d09e913f63548a1506e911d615285348493093c12443a385ce0cc21afc15b02f90a8e30a8a9f105e1bac15184ec861b2b8430242a38886221435486f90b4a01b43a08272844f03d42694209924e248c14540e189a2278c33982a280db20bc357406780ce11d417080e100ce26f41708227153e1694186844504122c5c03484df010a1c5c50b835f12121c2c30581bd0e86014402782cf00da0c1c253406d89d62c5c19885bd00da04a4195834f0b2103860708604870f005c399435f870e155a1a7c173023d)) (q (ReplayFast.packedGroup 6 0x56c3714025963225d431980b9163200644ba896512de18cc09f8bbd162a02f400080dd01be2c7439684df0ac6033c00885050bb201bc33b80b10049033e14b8b18817b2c64319853509d902e641785d680f32a6431c406f8dee1be4325405f865205f403580510bc1006600c8b14804b13444f0401992ea04dc01281bd00322c6402f84df1639017e38e817280a70b441514025803204dc4ba802516322c7426f871d02e50096319841712ea04dc00c8b19013225ac4b78415081e00943c784b7163a12f426f8583094600b42b083af136e00c2016c139163a0b5416d8307023a0afc016805502ea05dc29e4031963a137c58b8aa30a2a2a3c29b80710449006601887a9003100c609b8b19003220a4319897507a604fc4de896512de172c2e882fd0002037458e84df0e5a129c26186ad0bda278400885050e4e284c1fd84d08033014c00c8633026e25d40de84f502b62c6404c841712de105420780308033014c09b8b190132105c20a840f0c6607f4037805303fa03d409b8b19013225d44b5841712ca1054207863300f204b405388b50152029458e84df009a192411783b3075e01a403a8505023a00b441780bd05660e942eb83b9038e19e40ad8855162e130c51485db0032086402f853d148614dc08481070b7d01be037800101ba22cc2828b1d09be013411783b3075e167c05c802d0e2e04742538023096902e671c8da9193e11e41dd8cb11a6215e434986570d6e39046b481e102f235d41d486cd0b26188458c8b1d009a3a2c3698e9300ea20bc4de897512d6259405c8573162e041c004823505ea087c0ad8b1d09be0e9409f84a7096612f404940b980ea2c7426f8b19105e3ce407a80b90bae213c09f84a70ac60c1c4f08727057e284c02c834c81730c8c78d8b19163a01347458e4f067a36a471c8d69089211e40f081791aea112c0fb845b058e3c2c41784df01ea089c36a80b9162e2c7426f84c30ac6006409f832b074a056c12b824c817327843938a1306960acc2c284d1019e03440ad8eb505460b3c3718f6280df26f409b8b1912ea25bc0378aa30a1e0b0a037c053026e2c6404c8975082e1054207806f177a13b409880b903322c7426f804d075e01a408e80230aa61c42037c975026e2c6414d8172806300c40de89bd163a013426283af00d21c5c08e80230aa601ba20ec50500d217dc1d743fb8696161415943538436098a0fecb1d026e2c6404c8975082e10542078633009a08bc0fe83b3075e01d417acb1d09be15cc58b832b00aa0bd419d422f963a137c4de809912ea25ac20b896f082a103c3198aa30a1e145428c8a8f08f62c5c29b822500e32c5c58e815b16b60a9c1588569057e098c02a872300e2028c1174191962e14dc58e84df0449040e05f834080a7014c26f8b1c80a704dc20b8415081e18cc4b789751c9e2c74027805b00a604cc6b48449137a36a458c80991e7218942538011020601347858f631d160a5c58b8d7f05ca32c4227809d03c20eec0bc8d7707521a0436686b7040e17ec72d8459083a0b1c34f819101720c0c71c8e410da63a4c756847706622a8c5478ab905133a7c22b818905110cc658e83af03fa0b6c18383fb06550646027805b00a626f458c8a87150a13d425d81930a6e0ebc1a98075162a2c740ad819100dd04de58e85a10bc20cc44de80c3162a04dc06089750c6616644b2862509be19342d3823e8b3316cc2e986250022013426f81a10b3116ce028804f00b626f404c81fa84b3061c013864283f72c5400884df12ea105c4b78415081e16cc551819303f60ebc0fe835300ea09642d845b3962a11ec58b82a9071916c62d68643030d169e55085a686632c542898b1c84c72c741318b410661168658a8417082a103c2d08b1d162a144c4ba80c501862c5406085d30c6626f41cc8341027a013426f81a10b3116862d8809912ea25bc03483af076a2a8c58e806b137a2c54238813d09be198c547847b150e0cc402a8b17037a01dc154853707da09342ae80fb0b4116c62898b1c8b4f130c2e8883b0a0e1ab405a85fd09a1168603282328b33158c2cc856c8b3f0b7c17c40bd8cee02f43384025804a2c722cdcb1d024a137c2514599962e1654358402589be144c2518b19024a01345894019963a005c00c833b067e009417a45978bc608da2cac295046d02460488594823f08e40c6811e8ae31aa42b84595869604ac2f486708b231e145508a8c87970b6c1e580770a7d022e16f808a8b1b0b541d741a3825212540d181708b0f145420485968aff16d458e457b962a04f426f82a90ab915862878363075d157617b818700aa16422adc19705ed009e0c3802702f9154e04a83ed076507b628d81ec8a8f18f42e783b68a7b198458b450d96322b843c285a70cb113c657084e1922617cc5ed857a89ab1e145508a88872b2a7c1ca44d38972117425b44cf95c21812254c6ad1542278a24ec1a906510c7625c831c81df171407789e488fb0d6416a83b488d32a8c2878a8c8887220c2d044258efe2aec121442381f6061c03284c688431e142cf440b88160d121fdc055057d0c4e014831287e710f412683b1076e02542d943f187aa056c03743df8d5a11f2019c3ed00660eca18ac3af062a026436b43d995420f3648985988323056c02a8129109e0c92023cb15024a137c0c84033808e) (ReplayFast.packedGroup 6 0xc401280150682088458e4031800e2c5200cc2870411001e02780250002000c2ea81e10182327c6588579026a05e40058965003218cc2ec86770cf225d420b896f082a103c09e854f0a2e08fc1698d77137a1144034806b0986112c26884a91ad20ea400388b504be16243258595162e09dc02d40079c72193422a8d1b0602195c0f58d3112ca04f4169896f12ea1764020853f047e130c28b89bd0cf219dc26884a90cfe32c479c864d096612f468d805300622aec55c8b170a6e0f9c1f583970d9e08f42f180068063259409e896f12ea17e40188e390b2615e464f86931ad21764020853f1d1619e433b855f1e363c2c7b18a8f150a2a8c146829b0c7a2c5c6bf8dab0b2a0b9435b82270c9639041c4858b0c42397418d845900ee0b1c0cd81cf03e61a8474a803680b70a3414c4007832e001a029c2a5055e024a027cb1509be2c72012c0030186051c01284510946135c58e4025804a2c52020c9b70cee19e454f80e1145e26dc33b8679153e0d1c0708a2905b900de7458052806302940bf828b04f1009600185e10186051c20b8025037a00c408082a9082a01045e48537157208ac119809f163a013c26f802105ce061c01b8262809f2c5426f85b08083000c06080c50186105c01281bd12ea18cc00c85e1008200c420a896b12ca176433c8677009e0ddc154840f163a0e32027c4d1136e1efc3e087c30cd216fc502805903de1272018c6330032000c06080c50186178401280411ec625942ec86790cee0b2c78d81bd0266051c2ea81e102f2002c2bc8cb1193e3ce44ba896f082a2c5c6be82770efe2f243c783031ad236ac71c8b1d1c9e35d401889b707760cf42258f0b075207dc0d086cd08b63a2c2c982c71cb639c434f805b009e014458a8d3103f61a4c04a85cd07f21adc72086d31d263ab423b803300de1afc3dc82fb1b2a0f3c151406f8cf219dc2688b1d140a177c0d4834b0c1e098a02dc513162901061a08b1d0a262c52012c0030bc2009458a8011163900960128b14806312e4252402d9ec62ae40194025800603144ba896f082a1c2c5ed8a850a862aec58b82a90321000e4ba8b19000600940b9402b936e17d2012cb19105e016c05887970f322c7418181bd0006009458b801912ea25ac20b896512de1054207863307462c5426f84b70b36160c25184c3027200b401580a505160ee428280cb0192010416685ba805706f425b8b1d0b06137c251802d097a1e6414d848700021c6c0158031075d016e58c87970f320c0c00c896500b6118422f85050516162c140405b937a02c458c87970f320c0c3c281bd0006009400c8975082e25944b78415081e18cc02d8b1d067a393c6d48e391ad211246bf8b1705ca113c0fb845b163232c404e81e102f235d46c58da10d9a164c72d8e71087e0eec34086b71c821b4c037818f162901be19780bb137a3d8c79c8417082a103c74580970d3e3a4c756847700662ae45478aa3075e01a4282804f162a2c7426f87170662129a02dc0cf105e0e9432580a50536037402d806f163220bc1d2815b03222c52037ca8f1546056c58e8b1509be13cc2a982cf014204a202dc5d901b62a7c06983ab151e1a1c08680ef01e2041439540339e160a22001c0b1004a2c5c58c801912ea25ac20b896512de10542078633015204fc58a80330006033c05d805b037a200414d8785015a000406f80a3163a1414026871b09be013c2538097097a0cc45518515151e14dc55c80710d19016e319896500322c6401980cf000602c40128b1712ea105c4b7840f00de26f45438aa31542025c0c9841d00b60c84126406f962a1c7426f8b1c80672c5405e8b1500661cb458e4033937a2c645de80b1004a2c5c00c897512ca25bc20a86330066009400c8b19016225d44b789bd162a04fc054896b082e259420a840f0c660a6c06e8b1d09be158c25384bd162a2c7402684df100206f42f68b17016a03d4037809706622a8c28a8a8f0a6e01c411240b5896612f458e84df037a2c5c4f084d102920b3c050812909e60ac415380c70126016425a853e806713d40cc8a87150a2a7c29b8033074e028c05c80b500d62ae41ed40b58a0a196c2ec40338162009458b896f137a25d45428537150e2a8c58c8bbd03322c5409f8417082a103c31984ed00022c7426f82730066089405a83f0817b1c7426f8b1c8173016c32040b580460d22059c405081502c60128b17163200644ba841712ca103c31980b3027e2ef458a80b904be176403780b10c96162c38086ff0cf602fc4de80bd016a134455189e106ea0b8406e83150c7a0ebc1db831b09da127c01580770682008c17b83130f32075205fc0b3162a1c7426f8b1c817302cc58a80bf01760d0438e84df163902ce58c801912ca18cc05c80cf017e02ec1a08b1912ea05cc58c882f0166009458b80b91632006420b8965082a103c31980b1162a12dc0dd8b1d031e025c54084b9098629a42b0850f05c21b7419840cf905e02c2059c0b9163220a458a84b70b36130c35680b2817318cc4b28019017202f40128b170a56171a05ec47108e6141433b85d881732c7405c8b1912ea02f44de845d09a205cc53485a4817b00941078b168173009458c801912ea2594207863305c202e417080bf01760d0458a8011044102e612f8173105e06f41d2864b0b160c6c19d8335162a)))) (q (q (q (ReplayFast.packedGroup 6 0x28a028c357162a137c222805101f6178403583e107d20fb4126857b00aa0c4c19940a3804e19b203ccaa3012e0eba03bc48d027501a658a8b1d09be005c00d80550af60c4c2de405f89be192201fcae1052e14ec07186ed04c900f612682db060900ee58a8513163900ce17584aa805316a42958a8c800f2c5400385131639001e003847108e61782003c2670c62001c4048ab9163a00a45098a150aee01640198007101218c40148a13142a15dc02c8267162a2c7426f803b00b201ac2f0839a807711141944033826e00ea014c00700522a8c1378b150c62099c13689bd030a20344048add08a22c7426f84a70986155455c87ff1022098401982e3140a06a401f814b007a147c03c80ff0c921804589403f800e11444de8ab904c218c4133826d04de061458a880d10122c740148033140a177c1718aa309be15dc02c872100ba054a01ecb1d09be09bc133805906520e6c20885e100d2055a019caa309be129c2618add10122044084803f035e147c03c80f700660d2c002803d02e2192201fc10909be129c261880910220c3444a85b500b215dc3538648807b03d401f8259040100ce26180d502e21922014c26f162a18c41338033137a001c406880915ae2b742288b1d09be129c2618ab91512059c003863104ce09bc58a8809163a137c0148a13142a15dc02c844500bd00a64de8007101a2b842288ab915120dcc1378b150c62099c136803310122c7426f84a7098627944f182e101ea028c0d7803d000e099c136826f137a061458a880d08a22c7426f85551572098402c81af00ba091402f8109081a281429f872100ee00a410140a3814605642ff40a38a3e19e433b80a3051e0ae42ff4167838e284c50a82ab0aee059c02c8a01021205f20e3ca0b13c614e444a816701aa0d2a051c0a3126e281408480d5004e184429e4007838e001c58e41c78c0a2c72003c4e1162a09b41338007122626f455185f4800f13cc3188b1509be04c43248b13134a09bc1338913082e105400385ad07e625e20bdcb1d0436138c39b817a82af0ca40ab8245081a151a0dcc33503c506de3cb8272835f01640f7817c832f27945da89e0830b1e140c2418989be158a0c2c9bd04de03140618341154202944048ad715ba06141558507094e2c7426f8b14830b00cc13782670c62061455089bd00d6062424f84c30d12141c5098577163a016422283288313129c58e84df162906162f080510a3e01642bf4167926e24cc337415f8472095a0a9c335067600e206dc4450d75035e1a98b1c81a703c42dc40cf849a0ec2019c03308be11842f04073832e033a024c4b909be12ba01ec10900772c5c3c782e2806709bc2f3402f85c20b7c4f2402d827a035c58c40159236247458c84ed0a19003e58a81b7037206ec58c862f15c206f44db8015023a0e5421582d5043a00b400a81b7043a06e408e842b163218bc57081bd000226dc0dd82730392003c58c862f15c206e40db8015023a000448e81ae801f13140ce858d01320bf41d380a3001e2c72016cb130982049427d8043079600b4551858d0c7a07741a18128805b2c4c215853f037a2a1c4b181c7092e059c14a81df0629005658a8b190c5e2b8400a83731212247448d81af03b500564db81bb037a00b44db81bb16322b840de8a87153e2c543178aa3002a015c58e4015962a041c26c842b028206f412e81850562132c41782951626054c260803d005e0054039841703ae161c024402d96322b845438a9f04e62a8c14b8a850bda00b458a8057163900b6215815f06ae013c0cd8e8b1b5234c406d800b162a11e41dd8d7708962c64570862f03aa1b340d38e390b26073c35b8e411cba116416386210d3e0b442368e9f1d5605047b18579005a00ec64f842b02be0d5c027819b05a23b046bf8e9f06463c6c7458d6905ca36a471c84df1c9a395c019803d1a363ce4658841b03e61a842208189041a084c162821503c900ce26f8e4d0076327c6d48e39050232c4349822707fe1a8479c8032805b0bdc24a8b131a36034c1c0831305e6398c18e8f39044e0e24364802c83b7050458984c1007a010c0ed824d02c72c4c260818d02c5079679084810581078e16d831a8093100c02441cf87761a0432b81cf1afd076e0eb801503be07741d841d783c607941d841d59a62036c1dd8d77071e07146b981cf8ae61b1a0e4c9090bed071e0f181e50759066609e8624820304042634191936e17b20c7c54b0832066a07ec25901fa04a20b0cb13024a05820bfc35b150d05ee174812882eb01340b58b1282e715c4095415f86ae154a0a3c22d045504ee249817c82732ae42fa8bc5150904de08485b48267027c37341318c920134589410588d6128a078c653009503be132819c81d7111c1d040df85ca151458b40dd88560eda06dc1c91a8605e40bd8d1d1a362da46a240d383aa2c62068c2251639033e2ae8b148027004c1b640cb86aa075a064c73d1629031e0f8820480f701ec0ed40bf9056182205ec13b163102ee4178594817326e422140a181422c7205ac173163102c639a8b18815b1c2458c40a9859e2c72052ca8d17aa2a1a038c46101d501be04a83b080b7006c00b819a80a7008400e819a809f0b6c1f4853e8083247429240378c5e132a018c24d07c1009655d837c802b057c5894003804a0b5400180c3018a) (ReplayFast.packedGroup 6 0x73e24781ce845702040ec421d89660e1a106c4e5055e11320b3c167024507ee424885d165107de2bc823c81673acc0598eb483c70c142008407164d059e2b38166814b02742b380a483bb02040ec41919e1e06420ebcebd041907461628480833b16dc24041918b6e3c8a0c7ceab08dd05d6224844e82ab112422541539ec60e0a0a3cf63086902067b18426806f14c401b401381022c62006c00d002502d630f80b48043008458e4135845a2c62098c361095504861178b16821b051c58b40ef82422c62075c0d9043903760a181fa80ff12fc0eb407b80fe01ea056c0ad163903660918152814b04d4365406d858e11b2020c015163a01b4020847108e60d8c0868b1c80db067406d83730aad01060208175163901062c78015162620a435680dd01d61e1455084db033a01ac4db8919122e0dcc05289e301d213b40d9832d15ba2b5c5078a1101b201b415c85590bd2010433540eb88660d8c5508b1301ba1ab4075860705c20962075c3630866025c13740dd898612da033c9bd094500f6317884f09e9005600a803d01de2c7201ec78501ba26f45508ae102fe019c58b803d002a2c5c15480eb026203744de813d163a137c0c481d1015212a450b801b025206d40c7406780ce03aa098c015027a189458e40ef807604c2075cb1300be2c72033cae11052019c37680ee81bb00542898b1c816b1bb40aa4037856203aa011c6350045005600a86051639005658e862303ba064400a8ae10c461e14156401595c21e140ee804d06b608ac58b81f709be188c41580b5006e04fc16b8a35097a01cc00a89b707be078c25d82e101b906465708015032108ae0ee8623051507de26f862315c21e1415682d283bb2c4c02f41878a96186c0c341d5888a18b20e8c09f07da0f72010c2e7004105fe1b3817e833b26dc0ee41878c22066a077c53b01dd039607281de82631114164410d885e141438940ef84ca2a842d140078552001c13e40db8f0a2b841ec40bd821a1aaa057c6c9045502b637d8260805b2b8401640ab9ae207da053c0af01560ef2034c4df0261010602086051639010603480a70c461994020815b00b2213c13b8b13015a201c4b780a704822c5c3118ae11056067426681d1163a137c06840ad8c462b8458b824110560c4418180ef163a003c26f85bd01520cd4359406980d22b8413b8b1310aa211c33380ad00d209dc58980db017a2c72056c0ad03220dcc21581d51639036e5708623002a2a84385406995c209dc5898667108e215431182ad051201a440380ad8c4626dc00a8979030e26244be8501056a28a42544069909e2c5c31182ad0a562a84056815b00b20f3458e84df0b6a017403480da851b0cf4377428b954200542d1428988ba179a140c9b70b21085e15e8f39042d09de32484df163909ce4dd84e884df0b7c28583ae84db16a4192836884cf2c5c6bf82e507f90986368833c84bf0b942e4425d9ad2088212cc097086d095e20b8ec884a32c5c10d822f0ad108b6570822c848f04f458c423186ba19120a1c1431629010e58981250982010a117c09f0a42091c11840bd89720b64222862d018a030c252408180fe02043cc80bc8247048c34e8d3102e101ce0398b1484431b84323822105ca08ba122ccb10af20e2a039c3ed07d201ca11ec6bd0ace0782090c1210c7d028e0518b1c847713d458941ef86b607ba11bc9a50e4508d601d827c83df14a40dd81ee845f35f435e422d963218bc17f41f79b0e1c0a04ec09d0d3a34c437841af82a61b040fb8d1a834f11240d7400b8016087c22581c5034d04d61098134845739cc37442279ce610fa0bec5fb02f908962fd8e5c8443367c35b417982f235d210fc1791aed002e0bc800a843b0c041fb41e186020fe20a9c3011ae5048e23c839081fb11e40f0409d813a0e42065c1530245031e07e8b148027005c0094039818e032a00ec01d0071057e0af8b1680f32a7c03c407b8f2601ea00dc2e7003508664db8424835f112c0d741a78d9a069a0d7c1af034d084e04e81e081170874045413b962e35fc172813a841305e40058d77089500ce1ac8032805326dc01441ab86f20a440d5420583f209441fa420393e6278a100c15b055213d20fec357009d07ee4de84a2827f04fc25341f7832a2c52099c23b07da04ca0f8cae1046d07be28784670a0507ae342805b0c361542045c43b0115079621d858c83c70ab428841df958619520eecab909a9076e04782f883af1464149842d07ad075601d8712809304f402441cf892608aa0e3ce4f163a116c19e41ad963a11140d641af87521b32068cb1d088a034201cc017003e00e2037c24d00de04a20c7cb1508462c5a0c3c9b7084106161b584a082fb11647278e5a82e311e41c041679a721b2a035c9b704e500f655089b70051008658e801f004201aa00dc021003600f20acc34b056d055e0de878f04f1054e448887f0b8504ee6c58da0826f38e41854109953e1a5a07fc37306b61a42071c4ed01c503de30d818e80630d5c01840d786b6143c1d840d58682144a051c445014101ae22280d680a335a4172837e804717bc011825c807f0c2429f403b962a00ec5898b1d09be192201dc0c50076030c1a089bd04de099c58e84450b5a014401f860480a3001c58a835709be1114137826d04ce2c5c0288187098e019412683e105ce)) (q (ReplayFast.packedGroup 6 0xa0c097823502d9007608b801c80472c5c083848f004500761c2820b0526050a00dc0a7008d00564de84ac80172c5400d8b1d0322013400582d903b61c5c312400b9c9e006c58e8191162a013474585791962327c07e80a5043e00c468d80d9003a36a4366801501be02b41518033105e185426782ff0016071c37d810d067a34c458b82e503ee1ae4105815d042a3a7c7538d7f1ad20c8c7858021031d007600d803b0389006e01989b7163a2c643028b150036090400e81a109722c7426f81c503b60314158401d963a00cc302824105b2146c26f80a9136e2c5c14482a9036a01fc0a780570b7a0cd419b833904360da4037801d024214c42f1407f963a137c054803306ee1114050826c803715e46588c9f01fa029410f80311a3603641048dab0d9a081c0e38e4f16322c74302803300fe086406f86fb021a3c2c00d8e8b015a0a8c0fa8b15027a137c0548323067a111401083570856041411f8255043a3c6c23f815303b20204113868b02ba082c2a686b91c7204dc342830f04c6078429f83c31afa0f9c1f583970b2d006e019807f15762c6458a813d163a137c05486050c2e26dc0c88a9f13020684111824309ce2b6c56a867d037a15b413f84a709fa1ac407382951072026449681570b5627741578a17057615d400d814d049e0d1203fcb19162a01fc58e84df01520a241268b17036a0aa4010842b038a0cac0c181010bc101fe58b81b5051204f458e84df01520644010812901760a440c481490d6215b2018c32303222c7458a81d10c2a20bc02684cf0062074401d81c480630bfc58b8031163a01fc0b74031963a06440268033099e20bc30a82ff162e3a2c19e8e4f002a15e46d4825d1ad20654698814504ce1ae41058c9f01fa32c4052821f07521b3405682a302ba069c22d86fb021a0854785819d00623c6c345814702a2089c040414f80e2146c0a7834e83a32c7458a8b1909be130411f41c5963a07520c8cb1d16262c5426f864882871a2c0ce8142831f0b440ce815302a20204113868b03223c6c0eb83e5044105be26f803703b60b7c28d82d900e21c5c24d818b00ae156a037c26d00de0dcc31d416b8c2e2a7c4c084e701c202ec358414f846209da047c191011d050e11381470455023e19181d1011d035e1918226811f054c11381dc806700cc2698b148067023c0e58b15163a13fc01940d5962604940b586f302c500ce019871a811f053c0a1816f011e2c644178134811f063c58a813d163a137c06a821d0a26129c25e803f07ce0fac04985e308ea08d413f403f963a137c1ad80d7011e0d0402b85bd060e00fa0c7cb15163a091c26f816f0ac6050c4c0861709ce15b458a8b1d00d2091c26f8b19094611c4008816f0286185c35885e104e105be58a8b1300be2c720a7cb170a560b946bf83231e163a7c64f80fd196215e4052821f038a05bc58c8da900161b3458a8015002e35a4296864702fa08a474581ef05a23c6c1af8d31047a1a141128b1d067a1b4415181f508fe393c35c820b1d4e0574345805f044e346c0a781d9042e3cb42a481d7088200840c7422982de2c6458a8229009a2c72114cb151626017c58e42218882063e0cd81ae82df2c5c58e820f08e211cc32840e1827a0624070851282bf1a2c113411f8b0a047a0a1c6051639047e33c8652821b3a7c1688b1d067a0b0207dc485051e047a048cb1703760882014cb1701f6057c08681bd0051020e041809081cf185c073411b857e0c5c0c7411785a20afa088c143027a08ba01cc0390356390c0b7410f8222046c11440bd822e043c05e422f96322b84117416781fa059c58a41479e62051a0a7cf31029d089e7988728844b390c11241539e72054a0c7c227031d0b061c98464857f089c23640d981b20e3a0d7c41f163900f601e8b18801b007c00640eb814a34c41c581af162a1b842b380ea848f01a412342bd84220b440eb41f7993e346c0b881f6857307f40374229845225f44bc41e385b6078a12ecd69162a327c07e8d3102ce35c4658814504b90a5e16a8296856f015415040a5814a2c52082c4d705de041432842b586ae033a159c58502b10ac61cc873e855b26dc2f542a39d3e0b442a0423d9a622c542bc823c84bb09740ca80de85330a64542411f85a21bf2023c6790af900c603f8b1509b204940238357088a2c54178810707c200c41e08499023d0a665ed8a8a852f0d84176421995420862116c5d10459035615785228187031406180d482bb3a7c168815c85270a3c2f242918c321854134428f85a2118a08fc0ed023d0a2e4d2851c817b02f444a894b128103864de80e083c3346c6b48cb103c1005e00b828a83d735a468d8d7d03c22c5c58981eb08a50a2e58b801f09d62d6c359423d993e32c40a2823c806f137401b427f84fe2c62144cb17055206d42794277811e033a0edc2df03b509be3cc8919150907de6b48b171afe0b940fb868484b304f40a180b084a72c5c29984ea816f02541298409016d091658e84e300ae06b20f4cb190ae6122c3c7884f024e05a2091c42b0d29037e6b48d1b024635c458980eb03d2037a120cae1048e1892110c52b01a1037e32385811ad2088432380df030d08be3c783188093117402441db8856076a0f9cc9f196207ca0a2cc9f048904160a2810483e715e40f9422d8cee1a3a0edc36503b5) (ReplayFast.packedGroup 6 0x17c4337800d162a2c7400584f11632244c01a806100be090406a8b12806b003458a8617163a002c2f8823701b2137c2788b19027a00d40068b1d162a002c2788b19055e00c458980d701a900d6069807b00220254551867f163a185c00585f1046e036419b8035001a01ec54f8095154619fc58e8617001617c411b80d9066e0ce42788b190bc6102405b83d1076100d601a81ff016e092c124834508720f5a069c21b02960d2c06984a681b32c7458a84df0b79035e58a813d0c4903560068b150c2e2c7400585f1046e137c2788b19027a035406984a681ab003403d800b09e22c6421586790cee134458a812b0d7e052c58e84df027a26dc0058ab90a2619f439382e101aa06a42488a0481ab2a7c5518b1d09be0ca415084130c79034e03d8a9f163a2c5426f800b134a244c44a83c90b7a077c183830907de14fa03dc00d0cf219dc2688b1d162a137c00584f1163204f44d28913136e2ae4547805f048219f458989e500f605ca062ccb10189033e09e8a9f163a189407040c5802235a464f857901d5030e2778da8818310c400540bf823601b204ccd69162e35fc172809881772c7472780ba80d31b6c24180d700d102ee71c828c808b2c4c092800b012e01140b18043019d02ae0fa80939e363c2c191809280db3a2c168806c81532c5c6bf825e813314b432383e31b52007c35e408b8e2a022a00bc24d0252064c00b409388fe057c034403d807a2c72048c1150232043a034c069001a054a046c01103ed008e0118b1480c7025c0314007836a001a007c1b5001d02061b380808113004412e4087938e06da041c0991639020617089290a7d01fe0d381c680d301a40ec4075802235a407e817880d30034040403f84e61a8c101400d801a01a458b807f109e1e3c0418ae1007e01d2041c56b163901fe01f8b1880f722540724079803e36a203ac61700ca08ea034c00d085e143c58e800d06de021438981030539019e0de81bb00d5011e570804680cb2c7402f8b14801b00fc006405b963a137c054402f8a62083200fc06900ca2c4c0c38067162a04f400f8b1d031226dc30d805300b602542158605049a0d5c12081930ada00bc1da4069962a0524010819a80cf01945898b15163a284c07b84df014501960ca8b14803f007c58a4063832601d403c4061838606f40da829915762c5a025c04f01fe0eca023c9130055007e02d804b00a609340238097032a2c4c21d843100c6007c07b83570b5e0ed4170806080c7012c023843b03fa066a030c9b70d05011e030800b008d0186005804b007e00ac55180418856014c02d8040809701840ca8b1300962c72030c00b007e14ba025c03f09de2c5c55d80c1009a144c0b289bd064e2a12023c3731a8a350c0cf81a500a6016c48989050856006409182b9088e1454214404186ae0ae200bca8f150e06f42d48abb002d00760578f1b06460072003c13d000e15ba01fcb15163a030c0ea403d856e04a201dc087011100de58b82e51afe35a41098179027600da016c78f1576242457082988037006c58a40258bde011a009c0130021006e267801b136e18543c78abb04d600942b98b1301da06340f44025807606ca00dc01b0022002c2f884df0c2a213c3c78abb15c200b403583c5046e013c01281cd03960352012c0bf036204d401d802504b60172012c699027e1c7413e82af043a12f41528093007d006e3c78013012e01244278ae10c5e010455d804f003601840128b1301da049c0b440258f1e213c570862f0082012c0318abb007a07342fc81c1037e18341ce891b123a13b4012807b0d8a0192012c025025a04740f2406581ea0812030c4df0222019a027c9b708d1012e11c81ff03f206d40768015162501261ab855680830a5414283d48037018400d4037813a02aa019c43b05b6013c084817e803701940fc401596322b8401e401380fe010458c400d962a2c6400680691639003658c8015001a2c7402f8b13099e15ca006c00d00be2c72006cb13163a181458b820f163200544178ae10622002c48989a5163a137c58b81bb09a626dc215847109ee003425984bd163a137c58b8091006e00fc1538092801b129c09f802d0e2e09642588739002629a40c2800d10aa0c940f382e1067e1694341804b142a14040ac40158c32188c1bd4011963a2c5402f80150022186430b837a8023181458a84df002a023458c813d00922c4c2b186ad1076002c4d2801102921744145822d0cee1424019815b01e210f44c4897d00b206e402e829f0346086c06e85b905c20b540cb810b141e07ec58b839b0105004600589a5162a137c00a808d163204f458985630d5a20ec2898011094e26f423880bb0f6a141c268801b01062c5a05dcb15002a023458c84df027a012458985630d5a20ec08f85c0811b181406d800a811302241594083827a09ea019c00b011a020a00ac00b157200542678280802b18140198015162900ce10c8b16802b002c302891309be005458c82a909be04f40da800b0c0a244c30b8033043226dc550802b0f521e8c3d3828915b62b5402f81f104fe19f416b8b13050e094434489e313ba03a415582e101a6039a00ac2410972005409c40a796320664077816b1625029672780ac814302bc19e40998d720cf4105407f89922c72037ce8b041603ea023c4d7094500ce55082ac8063))) (q (q (ReplayFast.packedGroup 6 0x2a8c2b280850239006e1f28003122610cc094817b0826018c015401980ca346a00bcb1d009a019458940158006004c6b484ef1b52393c05480ac8023000c0098d6909de36a40548e4f0159003e6b4805304ce1bc4698400b8006393c19e84331ad238e42a6806f0daa099c0fe80f68013000c08384d900b600043c781bd010a06b4129853301a22c7412280a302ee0bc422285ef025204c407c865c800f000c0798071163a000c026808a8003002c5708b1d0c5e004410080170002001c02d81288003000c00b8ae1163a18bc008820109be015421d8097136e002400581b5001e0054518801900020bac23e82d5021200d4012891d007e0c0c276826506e2167401e83bf005100660018b1d0e2a0d2200bc00300c22c7457080550876025c1f6809f009616a41ab83dc8023000c0308b1d15c2015421d809700162c4c0b0804301da04a4126809f009616a41ab83dc8017000c5708055136e00ca004c9b700ba01840604007803613ca001cb1d0016001c01d8e8b193e34c40b38b15002235a403a8155003204ec0628b1705ca1c0c1038d7f0af20cf402f8b131a3605c404c817d0006002c003803b162a00240a08017097212dc0ed8398802f3c2c00b4003963236ac00f81b5027a099c1348625044a008c78586d100f601b47648913134a000c6588637007238e410581f3051e01bc0554017962a017c5898009000e185409e839f00322c5c005803b002235a403a8155027603141728703040e34c40b38d1b02e202640be8e8b1c9e02b403689b7157201ac19e8605122626940f38e390a9a082c14781f50016001c01d8e8b067a004400c8c9f1a62059c58a805f1a3605c404c8e4f134a244c4db8ab900d618545898009027a0e7c0f38e390a9a082c0238aa31b522c5c03a813b018a0b9438180ad1afe15e46b48cb1003a1b54242806f002e010415e40098c0a2c543128f0b09be128c253821d0016001c01d80111ad201d40aa80190276031458b82e50e06081c698816700be346c0b8809902fa3a2c72780ad00da26dc55c806b067a244c4d28059008e019c0f38aa31c721534105828f03ea32c400e86b500de005c04981d300322c5458b81070022123c0c08e8b067a327c698816702e202642a6820b090a12f41728d7f0af235a40048027055202cc6d481d700820842013c29700322c5c0e7802701360322013cb1509be006458b8107092200242478489004e060411981e3018d007668d8d31162a004400c8b171afe15e464f808d00f20142003cb1d0062004403a80190276031458b82e50e06001c32f86471ad22f2c58c801f1a622c540de856f0506346c0b88267044a0554103817d027a09a46bf833d09be189405080231e1602fc00e8ec9014e32c4745820b051e07d4049802f00dd007619e8b1500322c5c302801d014e3a2a018c0070cbe00446b4801917962c6400f8c9f1a622c540de8b170ade0a0c68d82e51afe15e403b4007963a133c58a8b1d09be0cf40088d6900ea055400c813b018a2c5c1728703040e327c698816700d2002c00382831a3605c404c817d036a04f400f80311d1635fc2bc8dab04d20294036862500463c2c658803904160a3c0fa8093005e01ba03dc01100ea006409d80c5162e0b943818c9f1a62059c58a800b000e0a0c68d8171013235a400f8dab04ce08940aa820702fa35fc2bc801d00ef32c401c402380322c5c58a82a9027a008c2934069963a2c64267401780ee0d44034400d801a005a023c00d008d00b6006802c803b003400e4077801a023a039c00d053101ae006826e805700340154061801a01aa02ec00d07290166006808680af00342784055801a072201dc00d0a5d00d6006870a806300342aa4025801a2a3200cc0190c0a2c7200cc00d006a056c58e8b1509be002c2788b19027a009400c80d900ba086c0a480311302017c5898279019e0a5401d4031801a002c2788b19163a006406b8f0b1b56393c698803502b632c42bc8089004a00c403a80111ad2327c0b3807f07521b3437d833d015e02fc2da80d9162a137c09e801f1d16082c14781f500be144c2538d1b09260c2c22980930daa01ba00cc00d001613c458c8dab163a393c698803502b632c42bc8089004a00c458a813d003218947854019801a185c00589a500b215f403d8a9f09e236ac03a80111ad234c40b38e4f07521b342bc80891d1602b45518b15163a015433c8551196200d40ad8b19020a0062018c01f0af200446b48c9f0d7206ac0188d1a805f393c00f8579002235a464f81af0c9a346a00cc00d1b5601d40088d69193e34c40b3807f00da2c7419e8e8b04160a3c0fa8b1509be2c6409e8e4f003e0c8c78d814300ca01bc00c823f1a36114c0d786d51afa00bc039830f03150096006800b09e236ac2bc8089196200446b48075193e34c40b383a90d9a01fc58c8b15027a2c7419e8e4f003e269430b8913037a01840da81c10aaa017c1208d7d1d16346c0f58f0b015a020c35c806d051e07d403b805900aa015c2be80250cf2024c2a881af00dd01de006800b09e236ac2bc80891c9e34c46588011193e2c640da8b15163a244c030805f03d61ae41208f0b037a0ab455185551d1604f426f84a7006a056c13a85131ad201d40b383a90d9a1bec03f833d01b20a7c02e8077060e0c2400e82570a8d00d600589a50c2e) (ReplayFast.packedGroup 4 0x2741038005002e3a2c0038003002635a40be80c30151001e008806c800b0b4400c8005002e32c404e80010f1e004c01b8e8b000e244c0328b13000600043c78cb1013a004c6b484ef1b5202a401b843300b62b840108b1d1c9e26dc02686fb1d16098404b8357051e0034041800e800f00541514005800e000c02d8cb100021e3c0de80131ad22b8437e8065086613bc5898d1b1b52027405480091a62000c0098b13163a013404b8e8b067a244c000878f1962346c04e8d6909de36a405480370866016c3cb879915c21bc400d83031c7202ec0058e4f0a9a001403786d504ce0d5c02989b70019006e0018cb11a361bc45898b1d009a3a2c4d2891300021e3c04e80131ad213bc6d480a9006e18bc3cc8ae112f2393c056801b000600043c78cb10026346c01b809d1ad213bc6d480a916262c740268e8b0f321e5c72780ad0de2244c03e89bf019602e4005401b853613b400d8267130a02444c480b50162002c42a8665063e044c08a80bc8037000c14d8e4f009a3a2c26f8083090a1b54222835709f200ac2ce83c70b5d002674f80211d4e2c74727832b136e0cf40268e8b012e0d5c10580830a9a38e40078129049a0ad40068133010207b40668574800f085458e8003000e024c004800100b62b8438a82970036000c4898ae10056)) (q (ReplayFast.packedGroup 1 0x132458e4001962a000458b802d0f1e2aec5708073123624741b98057009e038c0224001802600043c78d691962084c0bc813b05ca35fc0ba8019006e) (ReplayFast.packedGroup 0 0x2c7400080490005000600180011632)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000400000004000a00000000400080008a024000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000400000004000a00000000400080008a024000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000400000004000a00000000400080008a024000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 74, 77, 85, 87, 91, 107, 122, 157, 159, 174, 206, 229, 231, 234, 243] 0x804a00000400000004000a00000000400080008a024000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
