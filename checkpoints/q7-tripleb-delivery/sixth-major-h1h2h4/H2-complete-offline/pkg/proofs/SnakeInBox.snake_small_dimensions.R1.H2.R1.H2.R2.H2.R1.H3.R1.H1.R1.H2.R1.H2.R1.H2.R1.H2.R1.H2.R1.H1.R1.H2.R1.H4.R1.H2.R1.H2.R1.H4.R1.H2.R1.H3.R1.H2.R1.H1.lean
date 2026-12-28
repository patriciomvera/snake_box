import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10e1bd)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x720d419815) (leaf 0x114a27)) (.fork (leaf 0x15224444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2b45288d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233448851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023f460881)) (.fork (leaf 0x1722644a889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a472865)) (.fork (leaf 0xea1cc2a835) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbbd702de)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842e851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13625c49883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61d439853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1da394668c5)) (.fork (leaf 0x1822c4578a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3746a855)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2b44888d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6589b)) (.fork (leaf 0x108a0f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc4782f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1c61ac33863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c63897)) (.fork (leaf 0xf61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd259d338)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635469893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ea39452865)) (.fork (leaf 0x108175) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbfd782ee)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac32863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61b43584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x103145) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f43d83d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xced96242)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10d18f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21a433829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xc758723e)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1d434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x10ea1b)) (.fork (leaf 0x10d197) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb6d66234)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b435865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20230440841)) (.fork (leaf 0x1762b45582b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220430841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xd5da4346)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x1922a444809) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5)) (.fork (leaf 0x1b627c4d893) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1d432835) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbdd742e6)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae31c61847)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x10e1dd)) (.fork (leaf 0xee1cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b235c6a8d3)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61bc3686b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10817b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x121892)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742681d) (leaf 0x12789e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2444788b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021c436851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da394568a5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11620c05803)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a869) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0x11f80e)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x112a23)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb4d62234)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x104147) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239464869)) (.fork (leaf 0x2022043e861) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1742d81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc5382f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10813f) (leaf 0x7506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11e80c)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0xe619431823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10e195) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec39853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb0d5a2b2)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3d877) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd0d9a244)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x10aa13) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224447889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d21c434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d436865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422644b889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14624c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4778d1)) (.fork (leaf 0x15226444809) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b899)) (.fork (leaf 0xda1942682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2f45682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023c460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21d432855) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbcd722e2)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842c821) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10a169) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x10317b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19631461883)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11218d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c437831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69853)) (.fork (leaf 0xd219c32829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43b869) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xc4581300)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xe619c31823) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce39471863)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11a804)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1622b41882d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x123816)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742d84d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19626c45883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21dc39837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xd619431823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728e3)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0x109145) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43683d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122814)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x11318f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1d439853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235462855)) (.fork (leaf 0x1d21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1a432845) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x114197) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239471865)) (.fork (leaf 0xf21d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19426845)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da394668ad)) (.fork (leaf 0x14622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x124818)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21742d84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13623445883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee1cc33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea394628a5)) (.fork (leaf 0xea1942a835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d88a)) (leaf 0x1722d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xe619c32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc29833) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61b435863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43d86d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcdd94242)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x108153) (leaf 0xc658523e)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1a432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10c147) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1e23b4728cd)) (.fork (leaf 0x20220438861) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742a81d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2444688b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2c45782f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc2d7e23c)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61cc31853) (leaf 0x138840))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c244)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f851) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc31853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba35462895)) (.fork (leaf 0xf21a432829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1b22644b889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ca38c52865)) (.fork (leaf 0xea1cc32855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb9d6c236)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc738af)) (.fork (leaf 0x18628c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd8daa248)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b616c2984b) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023c4778ed)) (.fork (leaf 0x19224444809) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2b45282d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1a433847) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e460881)) (.fork (leaf 0x1b22644a889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ea1d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbc5712e0)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16625c49883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x104169) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x102a03) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xba1542681d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219c32849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc3d802fe)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0xe619c31843) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd2d9e33a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba16c2a81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19623c45883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ca31452865)) (.fork (leaf 0xf21dc39867) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc05792f0)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xd619431843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2644a815) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c728e3)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf61b43582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x107145) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc53827) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021f43a86d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcf597242)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x11018f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235462895)) (.fork (leaf 0x1d21e434867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xd219422825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x110a1f)) (.fork (leaf 0x110197) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11b806)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x12622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x104159) (leaf 0xd65a5348)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4748b1)) (.fork (leaf 0x11e23445883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x85)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d80a)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c63847)) (.fork (leaf 0xd619c32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1b43582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d875) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcd593242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1c62cc51883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e434859) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x101153) (leaf 0x11f88e)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346584d)) (.fork (leaf 0x1c61cc35863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x139842))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb5563234)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x109147) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1d239454869)) (.fork (leaf 0x2022043c861) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd4da2246)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a84d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15a2444688b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2c45788f) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10a13f) (leaf 0x79072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11e88c)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x111195) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61ec39833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb155b2b4)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61bc3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd159b244)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14224446889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc56891) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a432849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1b432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722644b889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb956b236)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x133836))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2c45688d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd85a9248)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b616c2981b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023c4768e9)) (.fork (leaf 0x19226444809) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x20238460881)) (.fork (leaf 0x17627c4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf21d42a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbd5732e4)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10218428821) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16626c49883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c668cb)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1b435863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x121812)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19631c61883)) (.fork (leaf 0xfa1742a81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c436869) (leaf 0x13583a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43b859) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xc4d82302)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x10f1cb)) (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb4561234)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x101147) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043f861) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123896)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1962ac45883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10413f) (leaf 0x73066)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc157b2f4)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232462889)) (.fork (leaf 0xe619431843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc29833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc738e3)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10c145) (leaf 0x15a29416825)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c72869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122894)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2781f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12223c46889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1a432825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8569236)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x18622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x124898)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19623445883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x87)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea39462865)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbf57723a)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0xce19431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa25449815) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x13783e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3182b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x102145) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43d85d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xce595242)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21a433849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0x109153) (leaf 0xc6d8623e)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0xea1a432845) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb6565234)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x20220438841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd5da4246)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045e8b1)) (.fork (leaf 0xc21742681d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2c45788f) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xe21a433865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4781f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f23c)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd619c31823) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde1ac2582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842e859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12e25449883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622bc56831) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba35462855)) (.fork (leaf 0x1d21e434865) (leaf 0x130830))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b452825) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de39c63867)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1ca19422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644a889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xea1cc32835) (leaf 0x125643274))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba56d236)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2c45682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1de39c5786f)) (.fork (leaf 0x13224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd95ab248)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c52175c2b51e250b964e889cf154d0b6e2b68aeb0ac50b5e289836a85ab1ae40d042cd8a320daa158ca6105610b1e39c873d154d0ae60d782b885773ae42538eba857313c424f850b0a5d0ad678781b11e210ace3bd877903390ac636887b2855f228c450819c83c7078c156c84b152d0aae5488709165e1c1a154ca9b03e60aa20c9c19315290aa62bf856a854b203c3f242a38ee2295c3d942a186da2bdc1b4429f8ee22a6a147c1b10b610a1e2b38a9a812719b4049428586160c140cd4259862a09620c3c8e5030e23aa141c165092109f63a8875704b509ee42388e484f323b45a288ea84ef25ac4b6819c84e7252c4a78aa684b723d412d4261927e24e4553425f873e0e840cd425d952e293442289db1385064e0c988c904b723e40d04259861e066a12bc733165a1cb212ac115022e067a129c885111206720c9ca95118a064c4644245873a0e6c0cd4243886210dc441893084830dcc1bc819e847f3cc47a041bb837635da11ec1bb1ae908ee0dd8d72846f06ec6b84231837635ba09fc13f191108be09f8c86845b04fc6424227827e320a112c13f190106d60da8c7a842f06d463c4213836a31da108c1b518e9083e0da8c72836f06dc62e420d836e316a105c1b718b108260db8c56840f06dc62a420383ba2ffa0ffc1dd17f907ee0ee8bfa83eb07745fc41ed83862f720e6c1cd179907ae0e68bca83ab07545df41df83aa2ef20decbaf03be06f45d041e983be2e720f3ca8b0cad0796545862283c72a3417241e195120b32049ca8d0125075e18484ec8397010c06941c98d8e1cc20e0cd8b109636320ddcd6b000235b20dcc07b00e106de62881a718a506d66378c710da504fe63e81ab18fd03ce0708c288017002c61c8c29027e002c0ed81dd187203cc5f78bff1822002c61d8c19184504fe6018ad1180903ce6148be5159a2f9a005c1e101e6077460081db17e6075c5f181cd17a604fc0db81b9037607040da800b1e7e3cf45b1400b80162dc20dac1b516fd07060e48b88837707045cb41b983762e9a0dbc1b7176d04fe0e58bc481e707740ed81c3039a075460a8c17180630145ff8bef17e22f945ef8bcd177e03cc0de81b9173e2e845cd8b8f027e2e32079cbaf01e62ea20f0cc19184d077e0ef8b8b03462e320efc1b9171d07765fa81a917ed076e0e181d717c1070e0ed81dd038606f40dc8bb117662eac5cf8ba117362e3c09e8b8c83bb07545e041db839a2f3a0ebc1d703aa072c5e141d7839a2f420eacbb900062eea0e6cbc7034a2f220e5c1b703862ed20dbc1bb036e2e920ddc1c103762e520e0c1c903822e1a0e4c1c903963cf479d8b608397002c5b741c9836a2df20e1c1b7037a2e8a0dbc1bb036e2e4a0ddc1c103762e120e0c1c103863cec79c8b5e8387002c5b641c1836a2dea0dec1b703722e420dbc1bb036e2e0a0ddc1bb037a3ce479b8b5c837b002c5b541bb836a2de20dcc1b7170206e40dd8f351e662d620ddc00b16cd06e60da8b74836f06dc0dc8f371e6a2d6a0dcc00b16d106de5bb81b5951a2dca005ca8916c900260048b17001506ce0048b15001506c60048b13001506be0048b11001506b60048b070015001e0048af1001500160028ab7000d06ae0028ab5000d06a60028ab3000d000e0028ab1000d00060008aaf0005069e0008aad000506960008aab0005068e0008aa9000506865478a8b1545067e5468a89154106765458a8f153d066e5448a8d15390666536800a832f282c0054195940a002a0c9c857000d06364298006830f214400341859056000a0c1c82900050606413800282ff2074005417d8dc2001a0bdc6df000d05e636e800682ef1b6c00341758dae001a0b9c6a9000505c6342800682df1a0c003416d8d02001a0b5c67d000d05a633d800682cf19e400341638cee001a0aac6470005054631e8006829f18ec003414d8c72001a0a5c637000d052630b8002828b184c00141418c1e000a09fc60d000504f630580028277001c3048004826f001c30380048267001c30280048263001c3018004825f001c3008004825b001c2ff80048253000c2fe8000824f000c2fd80008247000c2fc80008243000c2fb8000823f000c2fa80008207000c2f980008203178400440fd8bbe002207bc5dd001103d62ea800881df174400440eb8b5a0022074c5ab0011039e2d3800881c714ac00440cf8a460022064c4410011030621e8008817f10ec00440a986020012053c2ff0009029617d800481470be400240a185ee001204fc2f500090276179800481370bc4002409985de001204bc2b500010246159800081170ac4000407d855e000203bc2ad000101ce154800080df05ec002406d82f20012035c175000901a60b9800480cb05bc002406382da0012030c1310001017e097800080bb02a4002405b814a001202cc0a30009015e05080048097027c0024047813a0012022c09b0009010604b8004807f01bc000403b80da000201cc06b000100d603480008067016c002402f80b20012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x110e615843f980e306a0efcb9b03bd08fe5cc81de840708fc101843f1e4d080e1018f2e847f08fc221843f1e49110e1018f2c86070c0c77384431db90c0e1818ef088bb117477284431db511761818eee887b10f477184431db110f61818eec885f10bc2228e74885f0bd4741423d847a1114739423d85ea3a0211dc23b088a39ba11dc2f51cf908de11b823b0382365a11dc4531b4908de2238db2845b08b411b81c11b2908de2298da2845b111c6d84227844e08b40e08d92845b114c6d04227888e36ba109c213044e07046c8422788a6367a109c4471b5906ee0dd821308fa356a109c4551ad1084611e821108fa3562108c4551acd082611d820908fa355a104c4551ac907d611b81f508fa35520fac4551ac507ae0f5822d03aa319c10941eb8876324a0f4c1e9044e08441048c6483d310ec64841df83ea10bc21e81eb03be07a422e446188c2259454b45479dbe146c77045439cb639642a18e59084a396a2a1c94115290ece47b88f30766096a09ac1a70312057c09a4541834a193c32444278e6e109a038c1a500f201c2047c1a5015a023c038430d834e0c3214ac81305290fa61f48a988a7f2a6c2b58b050acd0be617c810e815706a4055453d8ad62a6a29bc563153514c62b68a9a8923124454b452f8e222a421eac3d5152914b6000882c8a5706bc506452993862a5a293c9c5152d14960d88a6e8a47001442f451d93822a5a287c9c9152d14260d985d68a0f232c54a4505918e2a5215bc001056d14064648a94835b06b44ae44ff834e04d21e9c3d315290f5e1eb8a9487b30f6454a4449835a112227dc1ab0dc913d60d2807089db068c018449389262a5a24dc49b152d126624c8a96892f125c54b44eb835e14ba033c00300cd13a62758a9889cb139454c44e789d22a62271c4e715310a9e0d386ac800f001c15344e189da2a6226fc70d1521136e3838a9089b31c3c54844d78e122a4226ac1b314ed00260048a7a89a3288c54d44cf94522a6a266ca25153512be2b28a9a89530694324420b801217920fdc4a9095e2a920eac20b03aa311c61f811d187907560fd8c19183a075460180b31809132e69e83f31a750c7e71783911c6102ee18c831f033502e605d80b9033513264958b471261131e65f873f19811316058811b01a9072639b81c88823095c20884c38e760682260c90b12222a9a22ec45d175911062208f048973110478141fb83f630ca21ec43d17b110be2178be8871b0934125819f058a0e341a844ad843e2b6411144a79bba0dec6ef44959a221f24689448d9c5e23ec7184489901e18ac399447d9aa2204c6a744799a3e34446898aee88eb034c56780d088e7250449e8309069111c634787e088df059424c446d86a22aec1a6446b9532117c28a83e989d62bec271438b860e10c420142db91ee23cc55341ff81b62aec06b41ed85b62a6a0eec6d10e51076e09f83b083870fa447d8a94836f125454b41b58346186209fc6bf152103ce448888d0339037e6ee838b1bbd02f64978b4b1255002e235846d027e06d40e68c6d036e07fc0f6800b0386076c0ee8c4d187a313c6018c1901be300c61e80bd17a9037e5ee8bf101e6300c61e80df17c903ce5ff8bed17fa304c61180f3186907b60f68c0d183230820ffcc1903fe308c61b800b189d11b621d8c9688d732a464c420d887632520e6c20d08d607ec61b81cd03fe3092235cc4b03f630c46148c49187e2b4c61e41fb839a306461041d5837a30220e6c1bd03da303a0dec1fb08d611b40e681d508ba06f2236c43d17b511ae2178bea88bb2ea402a8baa88ab35740038d5e88a736640028d9a888f369c1908da8888b39ac4a98e6888872a4476a89f71dad1106780838f1dfd10fe79081b31e45080e79480091e5507fe0f68c13040610bc0ed8bee83db07fc21f843d03d910fe2178bec887b2f540438bd688772a4464586f1191907066c68d8b03820b8c54b44339a2209c4689442f97ca19b45f342a38da22024151442b90762332213c6c70e5d108675c84b91d75107675c84ad1d75106e4cd8b43133910564618a9488231ca40ba872c881b0104022821c8813017402c821c83af2a6428981d6880b15a454d44038482067c02482a088031c2c54843fd809e0d921c7ca3b0b062a6a1c6c2490496093c0cf838d071e2a921fcc1ef03e2066a1f9c7fb15210fc627984fd15490fb612a819f007a03721f0c28101ad0e3e279838f06a10f7612581ef0272088a1edc4a3094a067a1e8c46908ce066a1e6c36b15820dba1e5c87b11020682190c32115310f1e54a88c91686232a031ca9700c601bc24b43c584820d2a1e1c8c515290f06126819e877f1fec211808501a50eee14087e2876b3ae44eb8eba87671d1c55343b1843a2b1411043a99c0a22c470343a58ede1db41ccc86103390e56453886112590e4e40587710fcd0e46484890303410e066628cda84a334441288d1286cf20dc0d04363908e0d864778b1f11d10d7637487ea86b32a6422d851306150d564668a948553114415443239532116c28a830a862723bc59088ec861f1bb4186c6b30d590c2e2718a9886073ba40d78eea8603211c4e042ff851a044217ec1a1106e233217dc95104f10be6565810a85ef380470b42f59cee06b473c42eb9e160baa179cb030ad50bc6228856485df14641b442b5856a)) (q (ReplayFast.packedGroup 6 0x1abe0ef8547087634aa18cc54703be0c62112c54703be0892107c54703be083a0dec54703be06f21d7c54703be0ebc683422f801608ba2bbc23f0aed0c0e11f83028b0708fc2c1445d847e1172222c23f088916ee32985ba8b6f194c2db423d8a8608f2217c5431cae10ba356c6531d1d1aae3298e908d5319d42248aa48a03141459f85008d4f2a442978b2908011a9654c851903160c2a34ec417006e034a34dcd1104de344a34bc2e311dd1a361bc803d069d1a2654a80850b1a0f4a342ca9b0ee2296426846838cc623a2340c13f0d7a088a1c9c7710726202c59887e08cff3b0476183b51d523ab233eceb90c863aea33dceb91d76278c4f382728cf3077c2a38225098e0e0233bc425082e24ca1a5c34b0ceb0dd41bb8aa48ce7093412584030ce3090416e836e8cdf021404383c28ccf218c49e892c8ccb035456280d88c4f189c30d81b48cbf129c6f5465d894e379a31bc23f1d6618dc2e68583088a196e15a86598af20bac32746578f6a2cd43d9465593ae12dc54b400b8a8e3264326800a8ca72a6474284611d0d151e62f813f18c108fe2a38a9883bf077c021823e8c9f3c7c101464d83aa0732325c68d0c5a17aa1e5c3cb054119262638c9a8c8f144c24846459b923742321c9eb13d2068231ecc3f023a30f2287c63d0a1d190652c8a670a610b06160863f85be0ada31ec18d0a3918ee39b86c50e6513c62788aa48c731cdc0d046379d823b0c15d8ea71d5918d668887cb1a2518ce2638cc88c63056c24c41bd983206f21d9cdbd1ba100ce06b803301a506b61d981ad154d18be12d836104f2211433081a0836f2a5c0db8af70931188e47c866111d5187674d8eac82570774368812a8c33339c67746179a221f3c689431d82d6058c280416f86aa05bc1e14317863a0c5c0cd4615811a02aa2ffca971d520aec2e08eb11d821802250c4a10bfd184e477816b11c904ae0a68730824b30fc61e81250256067a308c2a70339183e3788a908c1b389c71e460b9af20b2c6bd46098a261382170c2e1056d054626b815109b1181e74f86059d623b02301c1c3033d18062bb8445056a15e40f582eb042d17fe24f8aa48bfb1f140d045fb99de34122fcc651119d17de30e81b48beb072454842fd952a064c12d865105f902de2c084ae816b02d405b819a859720fc1658a948be706742f781b48be31f8459887e68bdf1bd4379819c8bdb1bbc376819c8bd7187c0da45e982c213fa2f3c34b15ea0d3a2f2c6ed0619178e4b0896303391786419852c8bbf2a443f986f10fd517760cd83f90269176e4e989d50341176618880b70ba5175e54d858103f21012232c46508c6066a2eac08507a9174e01b818b09d917464b38969033910964a084251529173e54a893d0785171e37487f30fd1170e37a86930fc1112e27c8a990896075a2b9c4f90612139a2b6ce971d5d08ee7458e5f047515ae71a8e488ad3382c71245679c16387a2b2cde31bf1157e0e08dcc8abb36e46e644479b72374a0fac1f5088d115622a84468aab345c69545519a2e34c22a5cceb1a0115266758d0686330c6466d4207840e32da290cc9f196d110e64f8cb0888311042b98e36888310fc2b68e20887f10fc2b58e0c887f08c42b48dfa8463084c2b38de4842707042b28dce838307040fa8213046236020e0c1c11b7507d621f81f50abe350a21fc43b0aba34b221dc4390aaa346221cc3af0aa2340a1d7c3af0a9633b21d7c3190a92337218cc2250876331a142c0af01f202b407f819b06320da2112c207044a32ca0dcc1a5002609140dc4207841e081c6504031801e00340d1804f050a00c2187c1a712d21de418741b38ffa06cc4a289f9148a29da14eca690cb5025614e809485d310e41d742d38a420b4a0c8c52103210b3e2e382e8852f171c14b41e98b860b3a0dec1bd185a07a42218c44841f06f4107843f185d0c0e18184408b070c0c2c145778aee160a2e6ceb71d8d172e75a8ec68b933adc76245c19d6a3b122ddce931d4916de7498ea28b6b395421745b19c5a390a2d7ce2b1c8516b67168e408b5738ac72045a99c0238622d3ce031c3116967018e168b4737646f745a19bb637ba2cfcddb1be1165e11b8dc488a7114c6e341bb9a6e06ea2c8cd390375158e69c85628b1f343c691458b9a1a348a2c4cd0f1a4908be6718cf68017002c66941bd845e06f4605422f980e307a101cf190405085e78b8202841b3c6478e41eb9e2e3c720e6c1cd1975002e0e6800b197907560f58ca2839b1624106822f042e07540e68c6a8b1307ac653458583d63292101cf1b04050ad678682b488833bf422045839df6110225ccef9097115e677b84b886073b4c18145779da20c0a22ececf08b91116766845c887b3b2c21e442f9cce10ba11ece6504790bd673182f5088a39c217ac2f51cfd15ce70e856d9c1215ae6fb85699bc2159e6e58565838236da11bcd87046d114e6c48236845b361411642279b06089a223cd7f04250706118844708a635f40e08d8e88a7114c6ce4447888e36aa0ddcd4b0375158e6a681ba84233524108447d9a8e0842104cd45041111566a081f48463157c11884551a7e11f46a9445588aa35822afcd290abb34542aaccff0aa333a42a5ccd90a93330c21dccaf044b081c64e420f988607a2103c443087608941078c631882081a21dc43b191d) (q (ReplayFast.packedGroup 6 0x130c14dc5e3105e14b207ec29b0a160b8c42380fc8537211c54b40fd8922237c47086d30f6903de07e80f70219084e6ef83851bb9063e582889f1bea132c693824d19f6339c2ab8cd5180630a40de864919c233cc6848c991522016c61e81d5040e18cc66f8cef08f234cc23e822d0d36341468d8d2f0412089c6e186790a96155422a8dbf1bae14e42048057126a1efc2238ded1bfe08bc2c581bb08a6167c10d83f301de09941368e2f081a15147838e450ab23bd42a98a991d9216e43d1818f1c36084c54c8265113e381c1d488c1117e1e1c0c18847006e0a6c132826d108e2a5c49e83bd07722a6418484f908961e241a8429b8e2e2a5c122845b0612144c14d845b0612144c2a285990b261e2c270429b8e0a1b8403084b306b2139c2dc83330891084e17b85ab1c26150c7138e3d1ca208f435585bb0ad5063e44f89351a4e33ec66a8c03185230f46fa8f071c8a2a54702893d1b6a084c548889f126a00dc0008a99084a1ba41848053158219d408686a908920a5428682990536139c0c882e9031e004c1d34213821e084c088456b9b9215746f48dfd1c1e388c71c8e4d05ea1ab4750856d047615ac2b385651bba377c1c2838915491efe2128db5127a0d041e942139c5e06f43248ce119e6342464c8a9103aa081c3198cdf19de11e4699847d045a341468d8d2f0412089c6e1822f0b1606ec22986790a96155422a8dbf1bae167c17b84471bda37fc70985ad0a863b2454c8309094e19d42168de708922a9470d8dfd0a1a389c70784e71c7a388c7288e39047a393435582f50b761ab4750856d047615ac2b3856519322a4426381c5195a084a3d2c56b04751e8e548819d0eda18da32cc68f0d2a1a4c3488a91153216e43d18e051c0e0ef41dc80d90cb20c84430867508920d4232cc19d0bda069c3b682450fd2009432c47a39c5e349c2ab8cd5160a1a54601868f185206f43248ce119e6342464c8a91183230f40ea82070c66337c67784791a6611f41168d051a3634bc10482271b8608bc2c581bb08a619e42a5855508aa36fc6eb859f113e37d417b85451e0e39142ac8ef51d9218dc6df876d0e9e21846e4865f1b6a129c2ae8dd11bfe37a42b28e131bfa16b470785431c5215a471e8e391ca2393411e82f50d561ab42dd8ea10ada08ec2b58e1b0acd196640981108c6f1ba440487e88adb3a7475986370b9a3a542bb856d056a3b0c32c479d913e24aa3cdca61152d1e664368db48cb3111432c47978fca1f8c59d439990c60e623cac21b00ae08823c9ccfb092a341468d46b798321ada3c8c5971a66168c23e82f7045a16ac6e085431baa16dc6f585c11bfe15dc70982b51c4e193c71e82eb1ca215e411e84450c0f1aac30346019d6218023c6c6ab047a394471e8e271c26197c6ff461584aa18521e0c24b07811e2e33a84488f1316e42d986748f0f23bc4768b208f0b0e5c2c0856e813f124404f84988f071cdc36287308f032a6c2ce81f30a7d1dfe44c889d033912a644e866909510c161cd82bd060a18fa3bec03706911dee0ce82b30d221f820fdc119023607ec12a44f780c200ac0c744f189ee13c223ccd2108f233ec6824395927a223c3338395033918d631a861703411de62598aa4854b0a0415242ad85c60ab23bbc43706d11b5e13b86d68ed723ec147476989f20f121c6c4f907191d9e05680af03351d8e20f8aa48ec31aac74f444989e60fc435d841f085a11223accaf307b11d5e28c85728eab2a5c28a84988ea312d44eb8a968e9f1a4c348819c8b9f021404385ce8213041c56781088bd306242f4471b8d261c6a3a6c13f13291d263b8874594b228ba38dc12102061c6a395c80b0f651c9e02982ee8ce710dc339472580920be238ec6430006067a1c6c5e7007a0e3238dc7f30bda1f8a38bc9991652267a38ac77114ae28ba1e2c30907891c4e09c824b07611c46024810e8e1f00f4332470d908e14b2383c695022e1c1a382c8470e091c2e40487e90ee11c26165883507a9178643085e08e0f00f421180d88e0b212424846c388461b0a381c6f109cd1bfe1c38aa48dfb0a0410d46f38d7e0952372c7fb007a0342371c6e905491b86423884909351b7e01e819e8dbb0dac560836e8db720242e146d992be1b5e52a8a2e8b8f20242e346d58272054c27f46c781060f62324c585039a333c66686490a411b0e16484f906911afe10d8069043d1aee08c811b1549055e09c815709fd0bc654d857d05e1175e54d86bb08d2175c1e846bb9536160429e853103ee09122ebc2450bad1ade31e820e868f0d1c57d834e8ca716041ea43f5884a10dc1fa893483eb075465a8cc919be33bc6828d1b1a5e082411381f50abe36fc2b28dd11bce37f470a8e110b5a38a42a18e3d0b6e39442e0823d0aee1aac15a8e9f0c9e3ac417586019d8211142bc42a58d1e0a9211fc23f1d66173433f86008c9b151c32645ff847e17fa2dac23f0c01150e2a185b48477194c2a1823a887b08fc21e42f58a860bd22c2c5470b09115630584548383151c30581df0382374a113c60b044d10ee2a381df087634c2116c60b0459165e305859683ab151c0ea420783be151c10341cd8a8e073221fc1df0c16151c21f8e1e8427151c30581df042507d60ef860b0a8e07d22afc1df0a8e182c2af44398a8e077c21c423183be151c30582311bf1) (ReplayFast.packedGroup 6 0x2afc08741258a8616da012c025152103be1da8a9681c7084c2468a9480b73a547088e291c7a39441744045821a2b0408840418082011410f405980fe07fa012c025180a049434d84cb0aae3354673822f160a227c6fa85451e0e39142ac8ef50a72349c37480591c5e32640ea864d04b23384679858f03760e243fd8c19052a083c67d85211a1218cc68f8cdf1a6633bc23e8d05045a346c2298d2f0412089c6e188090fc2016c37488090fc2132c693869b19ce155c66a8c990c9a09646708cf30a7215141c487fb052a33ec6848d1f1a6611f41168c05024a306410781d50a4218cc66f8cef1a0a346c6978209044e370c117858f0376114c03f821f04ca09b414b80591c5e0094582889f1bea3c1c72285591dea109423a83e10f7e36f46eb859f01de14e42ab86e900b2038c03f83890ff6109414b83e1015e00fc10f826504da154c54c85b90b662a6421b86750d520c24224850d079a139c045841e81df1e7407783211c0a0bdc6e4865f1ba237fc1c284550aaa152c33c8c2901f203fc23d8a9880b724b44988dc900b637546da859f0cbe36f46ff8dd10b4e0e1422a85550a9619e44a88c2888f716e42d986750d5214341b4441f80be066a1f9ce3907df1ab472682f487131f943f18b3a852b008400c83c100fe087a02cc05905290e1674a889f1bea0e2474a889f1bea218c1c24389853221841c2cec91b6a129c2ae8de70aca37f47088e151c5216b471e85431ca216dc174c23d0d563a7c0c886ad05ea1244726429b85321f82012c0250dd203f2012c5390aae0c942ab8539160a227c01280e30286154c54c85b90b6601fc54c804b126210dc10f826d04ca19d40ff82e9007e24b419084dd079a00b414d42e985d215ca192c05900ba087a174c50d0ec61aa214dc08b0335016e43188610535012e025805b043d0b8e39d863885370a6440485f084b3131c666402595321ba40124027895222bc13c402580fe10942ab8539052e009c2ab853900fe0a5c2d985b901c6050c12c80fd043e011413682650049096607e8b05113e132427c879d064214e42ab807f052e16cc2dc842501c6050c10f826d04ca07fc01b803f03360afc33a8350804f034407e4025886e25440128425127a035c056876709f2096433a829a804b2a541228027004a043a14dc2bf06a10a663b7876d033903be76484cb183203ba14ac05d05290a5e02d8295843e0fcc3cb421182fa06820fac021003e006414b40ef960a227c2648db519ce155c66a8c05024a083c3248ce119e634240ea85210c66337c67784791a661a6c6828d1b1a5e08441168dc1045e162c2b185970426386c1cd839d0f3a0c8403f842501c6008400f8df50a8a3c1c72285591dea08240fa82271c0e0ea46de83bd1bae167c12a878703020ab46e4865f1ba237fc2d385ab0a860a5422a85550a9619e4614866b04f22a5c077429787821852077c321084a202c07783e101f203fc1b2851315310a566da8dc9094e15746f385651bfa384470a8e291c4638f471c8e511c9a08f417a86ab0d5a16ec75081910286066c01b847b0691084e71783ef1c610496010801f024907d670d8b05113e13246da81d5180a1a6c6738df50aae3354722820f0c9214843198ce119be33cc6778d0908f234146998d1b08fa34bc11682091b82089c6de8dd70f1a37245828e45113e13242ab839b073a1e7419080e30a8a156477a84a71b6a1a6c6738cd503aa301410785210c66337c6778d051a3634bc10482271b7a374470d8df50c9233846798d0908f234cc23e822d1b8208bc2c581bb0b2e375c2cf82f70b56150c2dd84251e0e379c6fe8e0f1c4638e472682f50d5a3a840c881430592066c23d80370691064674a8e9b1d6617342bb82b50c9e0bac2bc867f0889038e2ab853901c62a443ca86e901f9063e52084d481fb0fcc07bc7e516761f8a077c7e70fca1dbc2f640e38a72155c1d885570a72015c10d80ef19aa339c34d824d19f6016c61e826504da09bc5488409081a06a458285451c8a156477a8d270d22132c34786930d2a0fcc6148c191806196407b818f086e0434087881300aa2afc14a86e90c6e0a6414b863b0eda06442e2874f0b7e038c44f841f04262a442638cad1806306461e8c990712068433e884105c63b2475481f481c7349c67d855719aa06f43248ce119e6342464c8a9103aa081c3198cdf19de11e4699847d045a341468d8d2f0412089c6e186790a96155422a8dbf1bae32b426381c11bda08bc2c581bb08a6167c582889f1bea37fc2d386e90c7638bc2a28e450ab23bd429c8553154a3b2407e829b083a142c1718ea901c61cfc1c281f51d2a13c424f82b90932120427b832509cd038e754841d195a3c1c39986d3093212840718e951bba0ba214dc63b152e095c39d829b0341063e29c8557081a016c582868f0d2a339c34d840900ae09b4132824d19f6086c07784cb07e6196460c86930d22227c49a8425031e0362248ce391c36388a20fc3890342210474a882f0a5a25dc4be84d70086107c06c438995221cec3538043083e03620fac1bd0c9233846798d0903aa081c3198cdf19de11e4699847d045a341468d8d2f0412089c6e186790a96155422a8dbf1bae07046f6822f0b1606ec229859f113e37d46ff85a71c5e3c1c6e481f4870b37741c48dde85d337240fa42e384ae)))) (q (q (ReplayFast.packedGroup 6 0x1fde2ff80050c691e4e6788cfb0f2634143fb48199c460fca40acd0508fa36f2408cd2f0411201e1c08cf11a0901d603a84f48cc30e142e087611d623b04222865a8c0b17043b086050b69190e75c86431d750c5639b86b909bd0a563678294809b013405783148a130a2c08544298cc209e2018c037006109fe13f84290a11157e2af84a70ac920162ca87e78aea14f23ebc55d0ac91f56096825b0cc20bea004c81100111f263b886368f1b050c27f46eb8d960a9a341c66d0b7510460e481a10c5610421b0c84506c10f2647c868287730ee41e4853082ef06842ed817708351a2e443868a8cbb37246df8dd10cb91aae4ab80088ac7388c1c28e390ec20fbc7588e9b1d823ab42b1865a8c1720ec3e445ff9a2209ac68940b795360e5c05b45a58d9e0c322bcc55f0ac915c64ec89dd154d15b67088e22869b19ac53085ba819f15e417540c986920d3406480ce8a8f2a6c2b885950a7913de3eb87e70b4911063eb87e70dd508fe3f382f5047e17fc355423b8fce15b202dc7e700b5077e3eb878d0faa13dc11d860b03be151c2208e4883771f5c3f381ba83231f9c0c846798faa1e3433c45b58fce16d22b2c7d70ac907063ea878d09ee070221dc78d0faa10ea2d4c7d70b510bde3eb82f6840f1e34103443f8fae1e343ea84f7087d157e3c687d50abd10e63c687d508711abe3c687d50d5d0c663c687d5063108963c68224837b1e340de43818faa0e021d7c7d50f1a0eba117c7d5045d002e3ea800b19c633e215ac7e705690bae3f382ea90031f5c6fe47ff8faa33823fec7d519bd1f0e3eb8dfe8a632a6c2988aed095d17f63e185fc84631f543eb878d1b9208c232dc7e70b06196a3fdc25119f5190e35a81a90c851fde68e8ce70a951fd651b808515291fbe1338aa48aa31544104458d828616323f6c83d0ec91fae31687328fcf3c1c5338f088faf37cc44f8df484df342c23c426b84de09ac0cf47d599aa1dcc66b42f1953616f41cb82f08fa737741bd8dde8fa31d84758477d88461df23e4c9d3133d1f1e2ae87c58aaa11523b4c19f007a1da23e0c2c906a11efe3c68c290c7a08923d1c8e9169e239a3cac19d0efe14b23c8c51906120d9209ac14302691ade35b878d980602cc60247898afa11441788aed0a611e1e35d82f88a0b09041328674882b2a5420a8b4b0a091de60a3821c8ecb2a5449e8354889f218c2274763810e0214282416d82da0f1a3adc1890316097a2c7ca9b08b61e0223ec2091a3634ba06dc66501b61094337420989ee08220ddc4f70a72342c0dd8d1f0b2e34cc2d1847d05ee132c2d58dd5024a37ac2e08dff0b1e16d222ac4f708a91d5e27b847c8b2313dc2c8474589ee06ea2afc4f70abd08c627b82308e3b2a6422d84e6874b218c1d246eb89ee33d429c8d09037618643c8460791361d122d2cdbd1bae1b9c2cf8dff0b4a384c2d58e27024a38f42e083850c0e16d2373cdd70cbd186668f8479092a18622c6c58d04351ad63a88655033d11862308a988d63298433485ba8d5b32fc3ad8cc08d573a5474d46a98dd22a4233fc50309f22652294c6550cfd08460a8821109b114262bd85088a3b2a5c28e8b530a51171e3ae85c68d2b23e40b188ea8d1728dc36c46878e661cc402a851b06c9196658c84d88a9f1fc43fc8aa68283050435340cd8e721cf41394097800a0682048c0cd0ab22a5c04b808b0a9e2a6432386d301220d645488001061e1d3c32c467f8ea21c7206ec07f01b903361cd8a95146e257c44f871480cb2a5c323851300ca126a065c0cb019a0d22328c651032519f612d856b0cc609e232cc7710bd107d603f81f48c8f191c54b4609823e048c37386b30d961822327c333065e045403f80d08c9b0904166424f849e0924552464b83560902324c08d008918fe1b78ac106d5147e28f805306c918e608a80588c671b2c1534283952e147c14144f79a7a0a0469d41cd89ee073430a8cb4839b07346664615997e33045738cac8c1317443084419932a103e5a989968817102c20c840f154917a640486f70fc10a0e54b859d0505175654d8245016d174e22d860883731d9c0dc42a985522a6a2e2c6870d1606722dfc05308620d922ddc8e51692239a2dbc19f0782020c2d3c04b064a0104055458f9c263b047138eb11c7a0e143b040f3906203cc2964589891a38e22b9ca910e6e1ae426c456b84b6068442288ee8ac73af422e45539a2209ac689454390161f8229cc58f0b1234446898d0915de33ea290c38f146e1e02280c0b30fc50d2e1f8834a89bb150c26e442f885e1372113c42f0b6d0826104822689ef073466744dd8d5616ea17ac6ab1d4108de17a8e351c9d08b6116860b046e371a26ac22d1b85132e1168dc085eb0bd4356423d9ca608f214bc015052d130e0108614893f1d5c54c4491952a16342ea444f8dd6192a160c44f058111be2b98a98862b0c542e94463952e167423741b9801a06e2182c463060911ee75c8ebb083a1de222fc45f0bd111962808a9488b31d9435886ed054d112e2258a9883cf021c0f341e18596078222bc5850a41114e52c84ce819f033c552444985c61a9a20fc14103390f8654d83d1095d0e2627c84e4870b394411e425384a606740c088ee85d300dc06c429788ca18fa14ac6b5054d096652284d48427115c22c819a841f10c4205410d821a) (q (ReplayFast.packedGroup 6 0xad441b8dbd0b46135442749159b92391454b86cf1106123467d8e95037a16140e6800b1d92326447f867919ea33c43c985391a1211e44088837045a13542d18dd51bd616a42d581250c0a0e1471e8e2710be21246de8db5065a0e6442889348173105c05c491186122442489c7b50f6e2cea488c0530a32244c056891106521382489c04d11a207b453380530a32244c19484e09227146442882cd00e6243400986a492230b3403986a4921f164c27b8a96921b0ab403985bb033619b4485c1f900e120e619583771071227619e84f3107113de44186cf1139037e6de8ea91baa167c74a808500fe381427b823f01be1ad2483c6930d221782173c1e303c207a4173484f8dce212442745438532150a322c3571bba19122d3c07f0b4d0f3e4838469079e01f405a85bd082e014412f8890920f14641e7831b0b7a105c185875b041d238e2ec819e879f220c1e7485b810a38121e7c3090a320f3c4a8845b152e1a3c4988425101619ac53085f100a616ec13d876f053224142f681a3065603f41e8807908e90f3e18486e900a625441e740d38502034a23fc28108e90f3e4058e450d1e234477a87e512621324693847101fa13f43f984251b6a339c35b84a71b9208bc2c28ec9039a326467988ff0a7233bc15a8d0b08f2168c41b84cb1baa37ac2d483cf08e214643d687ab11ca0ab43c8836b0656241a1e7ccfb1a0a386c246866b079e15fc15f849f031606240cd847f10b50f3e1e78821109236f44088d1b1a26154c34d87a111c619321e7ce0507520f3c1de88eb14ce0a1a483c0f101fe1992482c2ad06d524061e783bd095d029614086a68133029404c849c89fb1dcc40585f084ff13f413f48ff88ae131c41741cf839e001a47ec28101a123c613b870c91df24f41cc83fe8d5f238435748d18dd22342473c18903ee05843c648e3855a2392470c09901420dc2324c1150c9123764fb84e091a32344349869111ad236e54b815b094a06da46bc7710ba2181a46ac24b0bb1234e04c80a10c7d23463b888090fc100d63b3819b00e200d435f825503fd1bce379810a919b1bc418546a58a321a9418588cb8312066a2ecc1470761014602885d89193114427047cb8fc62c8c3f442159a361d5a04bc7cb012e09aa102c215040a0a1a463c4cb111105e64ea8179083522ee35b88ba918b0c940cf451b8a362a623dfcc190f7d230e6f585a8917b1f1424a84549177115c417482390462122410ce950ffe389c2d78125104122ce6de88499b92129c424463584b61d2c16d420d8c6a000c2ff4203841a080a412c79310491e160f987849153154424a48a79c7208f2107c0b1041d228e26a8dd4914307cc23483d104be21620fec05504ad023e0fe808e8bf323e42fc416d82da1ed2308c5ef0c2121e62bd88788f7b2c843de45e18bc617840ce40b98172083a38aca370e29213e42f85a9109d227634986910e9e178c3a1c8350e19143e0598638842f1b4428741eb83d6085a303ca370c0d1d063a08743154d225e58684ae91230c1c107488d837a110a444cdd5110337ac3ff487d9c36159a11fcdd51bd616a42d5823e90f71604042821e90f315d435d47e78b261f9a11fcdd10ffe20ac713823e8e2b257c38a40678092019a421cce719de152442148779c5238f2438ca4f0a491916322882a8d57297c3554867834e1d3a3b2c44d0afe1e0222acce708721f143fd84548a0b24f43b28b1d0a0d098e28282630ce91fbe6888d1308661fba432c28f096207ea416ceb90a523aea410ce0f10591f0e12288208eeb18ac396460985b60c4a0dcc013002a06e2079c861025203ca2c8c1290eea1822116c59104591d163a2822c8b2f16442cb42b58e8a165a106c2b5041907ae15a81ea8b531f0c2d4485f8f8638523ffc7c31c2507360e687fe8eaf34d43ab47fd99961ff2220c00b08811e2e27e878a90bb0a0406b4315862a2a42402c80515351e263c48a9a90a310dc02983688ba7174c54c429780220a5a261c01f09850a564b18294806302bc01846cf8eda258c36785e48427084c42845098d76142455242b18ede19a440482b0904b34cc697875710491c9608b872490b707e403c821a8bef18a42fb485980f2023a2b8c5711d751cae335872a90af15fc25748559c7a386c71346af84aa042a03ac08900e911563578454905b38f4711882c9043386c4104661824a38f4330468394ce1a0a004ca5d0011214e70d8e228a4710bc1f782f5047510ee12d85db0a460682104c43b041121462be82450a6115b62bf8213095d15562aa83ef08aa38e4425856c909f16ac71381251c7a0e14302cea7152e3a541da86048fab0e042a4460182661f52291c8451076148a175c2eb1d521802400cde91001171624a8d1a86a709041a945438b8a150a3afc75f08a911c64058470909b0bd4758475f8f8e155214ac75f0529212e6da8dc9094e1f5a424cdd11055210e3c982511a3520fe05987e090731aec332423f9c7a383c1c28e23085e0fcc11f48379a661d5a35aceb90d6a3aea418c2f5032120be66487fc905b0e1471c876107de0642415cde7100120a603f8240904f07dc0fc819a87ff10dc1ff8934904b132c10484f6904734bc1048dbc9043381427b481f870233c23e3c3810a9512e625c82ea8acb1f1c2b2481d9b7e374240dcde71002383a32ec65d1001) (ReplayFast.packedGroup 6 0x33ea0acc3bd00ee14641d383ad05a6234c0f040a182b2091a04cc06d0672155c2a285b3161e0f3c2168435086210dc69384a7077a224c02988d11dea14640508ec90daa24f46da8893077a013404c803b007e069460c8c290c7a326433c8e45037a161405c8d27091a386c7028e95039a372446982cd067e0ab43ce831309ee23e4754847b0882118c67d46d5985206f431e8c190172326433c85570a8a10c4253848d077a224c02983ff048602cc348833e813301dc1d3819b075a0584169809903c10cfe61481bd0b0a073467a8cf11a1611e40058539106e08b47228e1b1c0a01dc6e488d30b46078417b81e907560e9c01c803b0daa0cfc19d834113ea21b41cc870301a61ab236acdb5099637546f58821109236f44088793051a059420fc2ff083e091a356c6b309ad028621a843100ee0284193832b06ae07840f483ab074e00fc41c8665040a095219cc06d077a01dc02985190d5a0b9c21a806d11a2116c03b86a5007e116c13f81d70d4a0ce444e81f90b290b9e46982e705991ab613f83cf0862391421a8c29037a16140e6800b0c7a306405c8cf50a72349c253848d1c3601b41de8e05112601dc74a88d11dea0284193832d03c236d46e481e9056a168c1d582f7074e16ac0fc803f024a20e464c867919e2342c23c8837099637546f587ff1c4e38f41c285951d9218122cac45b0fcd118e146816505fe118c123806f04a912762588508883f045c1e0406d861201b207dc1d109d502e647f8c9880fb02cc3a786cf122901b6026807d161e014c28c86ed11a601b421b885106ca0c9c195832900e61c0c07e847500f2021403f819b03c209040c481f705a2055c05c406d8a320b2c03e85bd161e1bb403688d31106014c498849d0b2a0f3c24e8acf00fa16f444186ed099236d449884250a32234477a8c29161e306431e806d14c20ed46e481bd0b0a081c253848d1c36349c72285b30b723a540e6805300e60af43c8836b1c0a03ec19583290e0603f423a807f048206ac33e86ad105e073c2ba841e8b2b1d9c0c481f70b2a0b344828313116222b40f084e705a2140c16781e308be04fc207874c8b2b0ca427341cf84c6073c33a449d80fa16f437688831262109428c8b0f00da2984469804d00a61654530833d0656127416645958cca165403e85bd11061bb42648db51262109428c88d11dea0f3c6148b0f183218f40368a61076a234c6e481bd0b0a081c253848d1c36349c72285b30b723a540e6805300e60af41b58e05065620e4332857504aa06ac33e86ad105e107a2cac0e50e4e0d94194849d921a062427340e581ca0954485819b031207dc36a441f840a3a9c24e83b5091a349c74a81f319f6107a24ec2870b2a33ec7648440883f3b2422042058b26056c258849c80db2a5c376807d161e014c28c820500da10dc4288365064e2472036ca970b7a220c58780530a3224c421289410b7a220c4988425159e24dc54b8b0f0596146407d806d055a01cc189876711f223d445681a7031207dc404845f0be21ba4171813f0ede139c281899709be061420f406d952e16cc58785b900a614641b5832b06521c0c07e847500fe0904032806302b6164c24b867500da001a4a0c727123a0d92102c07d0dda14641e788d31b922a5c026863d1832129c2de8883091a386c6938e45161e30a40de8585039a002c02988d11dea245417782cd10a2090c156807309920c4c6da8c99075223fc33c8cf519e2081429c8d0b08f2204415a88371b7a168c26588490dce0bdc7648820923b0cac194891c926f14644698a970b7a220c5878053017a24b421b8851084a0d941958329122a24760398703159e1d9c07e80d1031207dc0ab88288ddb013403e8883161e146405986ed0d9e298427b874f1242000413d88d30cda242c0cd818903ee139c19c833d0cca1b5412a46ed80fa16f448e89211d522a5c05983cf009a129c441848d1c36349c72285b3161e16e40298c2911a21464469891505de0b3421682ad00e60c4c47c88f511ee23cc4a081a70dda1db44a2890d13e624da4a0cdc90d22013431e8c191d2a06f42c281cd00163bd41cc8db51d92326447f867919ea33c410285391a1611e440882b5106e36f42d184cb10921b9c42f85a91c4e16ac4108e3d024a38141c280850e0e1d8475885cd1281251603982cb034e1bb4359890d0336299c0fc807900e20a1c072838f03fe26541408210926f27bc52f8aa70a9e200c3f4447b9d723aec23d89370a5125062bb8203019e1114760847b0d6a24de13a850e92673b24222492b84aa1994021803d09ae067c03f885c923b2a5c03e85bd01660f3c026863d1832129c441848d1c36349c7228b0f185206f42c281cd0016014c4688ef50a32372446989111b6a245417782cd10a20ffc156807306260ea464c88ff0cf233d467885391a1611e415a88370b46132c17b8dd51bd608144088dbd10923b2441042058f26210c0f988590b3a08142ee4915952e16cc58785b9064e0cac41c86650b2609540ad84b10ea92446196893d07fe0bba427c6cf0d220e6427b407d861201f205cc2cf03c501f625383cf122201f4234845b1852234477a8519183218f402683d1034a07e442c8e1b017239142468cfb1a4e3a540de8585039a002c6e48915127a36d47648c9911fe19e467a8cf10f2614e468484791022))) (q (ReplayFast.packedGroup 6 0x381415a8cef0b46342c23c82f71d92138441b85ab099604946ea8deb0ffe389c71e83850ec23ac42e685b51d821ad403f863906520a12207c51907d101462de841700a2103c234825f041d103e28c85bd082e0c2c3ad820e881b0b741b9837087eb38f42b143f188d21a9213ecd111a2610cc2ff826707061bfa048c091052d05e6441809282ef1dbc2f841338d72275420d412f825e04cc09d86b913aa1b240bc817709f5050613c827b11ee23cc16d819d0a9e09f40a043cf875206ea1e6c883152e01e469383611c0a09142c081b9084619b41ef88fb04f1098e04c8262877b0ab41e641bf85162a5c28c81150236045c1ed84f109d212040df8147092e0eb616e82548757220c51f88f70fd90e9e2cd843504150e3616e864c86c307540e6800b037a23fc67a8539056a3a542468e1b1c8a339c6778d0b08f220dc26585a105ee16ac0928605070a38f47138dc911110d061718734867f1ec414187af03c50cee4b08742867320f42e78343068a11d2194c32f066611d2193cebb0c8625cc0a842ff8e76137a177c54f0a5d0bb60f6868312150bae53083c885cf0dec1b442d584b60d840d042d385321caa168c157059f0b740cf4295855a126a136c5db133a182c16a42698cea0fc41a8424f8782169c0cf424d87e2139a123c07f015508ee54d877108a5078e15685ba82cb092c0b241e1909220820b2c24d0ed1056e6de86e71bae1ffc2cf8e270b5216c43304135954a093c13a821e807300e454d8a590ee2221c51b84ce81db204c02240e589ce140c207867e812b237452386bd0831024e4a8868f099101ce347807280fb140c27040738eba202c2ef406d8316232a01cc3090072114415f806d0ece062424f406d879e01b40728039057e0134413851908a22bd438182c50b6616e42bf805311a202540728039057e0f3c02688270a32114457a8703058a01b42d985b900a615145338073002601e4038866d01da0c9c1958915012611d45338039058a220c07e890f00fa248413d40ed86e221444864095850e025403c803b020e043c409811704aa051c39383270656024c06980990fd21d741d84095857e0134228819b00e6239c3cd4093864e20e2039c2bf009a209c162845100a614640cd8189026a1e340a180ed00e615fc22880530a32239c3c681e30da6054c17686af04aa0254409810d0cda024c32b840c81db054c1b8825502b5039601c82bf08a203943b38189093d039601c8451093e01b41e7803908a215fc2de82bf009a209c28c8af50e06039407688d1050e10dc1648e05058a3bd40c4819b034a01e401d816503c20c9c195826901a61a4c3cb41e180a63b2464c84370b7a39142bf851906d60ab40f080531d92326421685bd1c8a16cc2dc8451048e123c11d828d083d091e46d825503fe011413a81bf04d9078654b8a61047616ec17f87ab0f5e09543f48147052905961e7803900da16e42d9845111a203942bf82bf009a209c1438189033600ec2468e1b059238146938c29037a16140e6800b183218f405c8cf50a7216f40768db5056a129c64c867919e2342c23c88370996168417b85ab1d9210dc4418e451dea0fd405e81e1091a386c6e48dd51bd61ffc7138e3d070a10bc1678db5091a386c15d81e907de38e47118e0f109236f44088793051a0e340b28246859f13dc54b42958fe61bf211dc48d1c36129c6da8d27185206f42c281cd183218f405c8cf50cf233c46858479106e132c6e48dd51bd61ffc7138e3d001614e415a85a105ee16ac1c2842f19f61e4c4088dbd0c8a383c7118e3907de0bd411d87a50ace212c0e281170bfe1f142a585c719cd07160e2804484db12843aa4269857e013441382c50b6616e42bf832706f224540ad883914c2095404c8147097a0ec414a876b04a507e675c8ebb084212fc01f41e985ea17242bb820309ee0baa0f0c039058a13dc48a40ed886e0b144418053099203b4488869104aa0e6436788da81cb0afc228854514ce03943b38189093d039622880e50312127a072c451057e0b1402680e502b610dc029890d0599056e193832b0cc903b619d83410cc902661368269033d01de3a982da80db00e4228851915ea138201fc6bb154a0a2c0224039861201b41de807700a6146404c88e103c20b4416781f90a320f3c029809911c201b444983bd00ee07840f483ab11a23a5424682d1059e03b42de83a7007e00ec0878255023615142ab8039034a16cc58785b9094e3bd40ad80fb0eaa3b2460c8c290c7a326433c81bd0172349c24683bd05de0cfc193832b065213dc0ac41f983c61e420acc4750e0603f207dc4ab093903b628c805311c230a40de8585039a002c31e8c19017233d429c8d27009a386c70280771dea03ec13f80530a32116c37488dd01420e9c0fc803f00761654084810f05260a2c08d82550a1219d41f880ec81f72a5c75381e3076a0dc419683291d9236d427084e319320ad41e8875b0cf200ec7228cf10212342c23c828d104903b625580fa8143116c026875b080e0fdc12f81f702ae117c09f892a81330f3c61481bd0172349c246806d077a224c03b88d11dea10c419c85b30a8a155c04c8ec902b200fc01d8a97076a3a9c2188e45086a129c70d8e051d2a30a40de8585039a014c28c8dc911a60b9c193832b065a20e43328db504aa03b422082690142) (q (ReplayFast.packedGroup 6 0x10c0ab80a109ae056c24d80651c0a07ec042885c83071d3c0c1831301f6060640888430eba07d207dc93d1b6a123407d41618dd2036c2d985b900a230a40de8585039a002c31e8c19017233d429c8d27008a24f46da82b5094e00e464c867919e2342c23c883709961684212868d12361a4434988d71dea2a5c0398e4508b63aa4029848d1c363a540b086b30eda18ca0b0c74f106a1e546e482ad1baa0a0c16b8deb0f260dd42d488110b5636f4092884910be389c71e83850ec23ac42e681571d82196c764844482af190c096847a81f70ea40c040db80a2011449e8db51a4e30a40de8585039a18f460c80b919ea00e464c867919e2342c23c88370996002c29c82b5084a1a3448b86910d26235c54b80731c8a116c754804d091a386c74a851911ba233406d82ed1d920c2c0c480fb1022210c3ae81f481b7146454b845b119a237413f8045127a00e4212868d122e246c348869311ae0134029815701662a5c44186b30eda036c20d85e506261b4c1568497096a12dc49541578e9e000441a88270f2a165415682d70f220ddc1ba8373086a2a9435d82750516073c287819e81f73bd43e1815b052e381404fc8270ba9011602886910d2602cc54b845b009a014c28c88d7008a10dc49088510f220ddc1ba837906e60b7c41383270b7216cc284890f01f6067c12a810f011201b438e832f0725011654b8073110624d4374823f0b6616e402886910d26235c77a8a9700e6391461481bd0b0a0734005863d183202e467a85391a4e220c026848d1c3600e402288f911ea23ec04f81a70d661db40a08e051d92326433c8cf11a1611e441b822d03ea20441428db50f3227d417184de813f123402888830d221a4c46b8ef5047e16e42d9804511f62a5c0398e45185206f42c281cd001618f460c80b919ea14e4059845b1a4e013470d84a7007214641cc874f1b6a37247648001056a168c64c88270cf233c46858479106e132c6ea8deb0b520cfc54b845b009a1604042842307be05042a2818902c2117c0ab809f0e3a04fc281892a867f381441088491b7a20443c98843067e1fcc3ae87e887270ccc33240fb952e03ec318432784fe1654284859904170a4c10542858996060625385a11b7a1b9c2d48849104105062c080850281011654b80731c8a30a40de8585039a002c31e8c19017233d429c86910d2602cc22d8ea91a4e01340298e1b1d2a0c4c156818105060b5c0ce829919f60ddc1ba837304fa069c3598d090142347c03288370482095411681a90a1e3b2423d828119321fa433c88130f260114408808909aa066c1828e0502b636d43cc89f509ad08fe02886910d26235c77a8a9700e6391461481bd0b0a0734005863d183202e467a85390166116c6938883009a123470d84a70072146446e88cd193219e46788d0b08f220dc116832711f608fc0d386b30eda3b2427081f5102213547228a971b9205dc6da8799068a0cd41a184d70dba034c16f8284847f146454b845b119a3bd4348848d1c360e643a78db51b923b2418580010996168c0c488270baa381411f8dbd10221e4c421833f0fe61d743f44327952e116c28c88cd11ba09fc34886930166014c18982ad0302067416b87910d660ddc1ba8373086a0284032892b065e1382176c6b5064e0a04287428580f2066a0faca9708b61e4c421833f0fe61fa20bbc4a70b4636f406f823f1c0a16040a0c423048a0f7a06dc8f511f21a4434988d701662a5c0d386b30eda106c2f282110da61b0414087f304b6143c0018529092e126415682dd05be067c413819b00f20bb429a86be8143299c2c988eb0cda00fa039c45b00a614642de84170862083c46e88cd081a0282028c07300a2069402683d080a30144347888312a224c405e807308c2116c54b893f12a2220c40586cf0cd629841a682fb04f622ac45685ed0e2e273c4d186ab028101ce347817700a200e4347888312a224c403981f502f2109434680da820b230445f871681b716cc2dc84250d1e13f44a8888300721464405866b14c20d3402985f105f609ec15689050eba22ac45685ed0f220dcc07e810501fe03c431c80db01ae19341998079039e139c2ba809900da0ec4170806b0a8a1daa0fac68f02ee01440bc8db50d6e16140e6800b0d1e220c4a88931193223fc67a85391a4e0ad405e8e45091a386c253880b0cd60e4c2f88ef50eba339c6e48ec919de168c6858479106e132c6ea8deb0b5207d42f68181062616ec1d487ad0f42208467d8d13102a21220face9500a239142468e1b02f236d435b8585039a002c01c868f110625444988c9911fe33d429c8d27056a129c40585f11b92168c3ae8ce719de342c23c8837099637546f585a90b56049476483931dea3aa4212868d01fa0a1447d83a90ffe208471388491c7a36f41c288110ec23ac42e685770406033c2228ec10d6a1a6c68d81f51a090a163358053152e23b447582ad14ce1e4416b8065048203fc31c4177901605da0fac1f519f501ce028868f1106254449880730a3223344a888830cd60d3402982fb055a241445588ad0f221a3c270833301fa03fc07880da80e7014444189510d1e3aa428c88cd0d6e00e44988c9911fe05e4212868d1b6a13f4722848d1c36129c207839303123bd46e486b70b0a07340058cf50a721a3c74a818b00e6175469380fd19ce) (ReplayFast.packedGroup 6 0x29841da8d27091a386c74a8dc91baa37ac2d485ab024a02440138d2702ae208c44187151dea123470d80951d920ea441040958d9e3b2444187151dea2984693848d1c360c4c12989af137204147028821025e2122048cea70b8215dc10180cf088a3b047588761070a38f471387ff10be0ea4424812f04a501ce0398ea70132014444180450e2a3bd453086cf076a30a40de8585039a002c693863d009a123470d84a71d2a00e46e4809108ce11a41e88827034a037c1cc8db51d92326447f8cf501b6391449883cd183212543ae871b0cf2094c67883ce812301cc04c80511106011438a8ef50d9e349c0268c29094e00e428c8c9902b60ab4358831311f602441cc8db51d920fa40c481411c0a02e44988361115602520adc051185206f42c281cd0016326447f8cf50a72026428c88cd01fa3724039827f1106011438a8ef51a4e18f4029848d1c36129c74a85bf0f220b3472284c9086a36d460c8183056a19e42d18cf11a1611e441b84cb1baa37ac2d485ab024a056c3b9875d10f63814764836082b7220c38a8ef51a4e123470d87e30fe6210c4088dbd1092217c7138e3d070a3b243024027910619a43b7802682af171c421412f9b7a2044421875d0e35036e20b80da81bf02f433b80db84be083a05cc4170eb6083a048c519017a19dc107875b061501ce028809901b624f46da8d27185206f42c281cd0016116c64c88ff19ea14e415a84a70c7a306433c8cf11a1611e441b84cb0b4201cc7228883008a1c5477a8a61009a123470d8dc91baa37ac2d480b9055a0b7c34b85bb104e22ac33680908173014404c80db127a36d46938c29037a16140e6800b193223fc67a8539056a129c31e8c190cf233c46858479106e132c2d08dc91baa37ac2d480731c8a1ba407e827f1106011438a8ef500a6123470d82d70f2210d40c180b90ee61d7443d88431c0a055a05cc6e901fa220c38a8ef51a4e123470d87e30fe6210c4088dbd10923b242e9882110b60ca204cc0511106011438a8ef514c21b3c1da8c29037a16140e6800b1a4e18f4026848d1c36129c74a80390a3202cc3498691109e13dc3a78c190bc636d44948253106a09ec6e48e451d9223ec33680b919ea14e415a85a301be16e458785b3193219e46788d0b08f220dc2658dd51bd616a42d5812502b623ec530888300a614640c082dd090a122c07d846d06d2140c279842d025e00fc33e8575000602643b5418180a6146416b837706ea0dcc0c1803f040a193412a824682b73a9c2e085770406033c2228ec11d621d841c28e3d1c4e1ffc42f8e05109222e40a08dbd0312204407286bd1085037e02286cf00a213dc3488dc9094e213c6da8d27185206f42c281cd001618f460c80b919ea14e415a85a3110629843a7827b0cda013400088270d26094c47d8ec91252391441a87151dea0ed42468e1b1d2a00e464c867919e2342c23c8837099637546f585a90122116c23483d11d4e05041e68e0501bd03ee1bb8375030600fc2ba876a81bf12540dd40919d92146404a86a5108606e44088e0501f501160228a971d5201440298e1b0a32024421b88510f220b7c0bb85b90b66060c37485bd1c8a01344138c29037a16140e6800b1a4e220c31e848d1d2a03f40c087710ede1db43ae8b3b1dea339c3f28cf30ff21fc429c8c190cf602e46778d0b08f220dc116887b1c0a3b2464c86791086204426a815b1b6a24f40c840918dd2011404885bd1d92014444184c91b6a30a40de8585039a002c4988c9911fe33d429c863d183219e46788d0b08f2165c2538d27106e132c2d08e45091a386c06f831307520bdc0e787710eba3bd44218dc902c1073e02288090fc106461cc892c83070dcc1bc8262830320243f0417788b6146446681770a32116c46680fd009a0b7c413837906ea0ddc0298771064e02b43b3806d05a2193c277417790121f820b0c8111baa36f46f581e081bf36d42de8e450b6616e454b845b1a4e014c2538e95055a0a0c16b8dc919f61e4c1b9827d1baa20446f58dbd0b5221242d5885f024a389c71e83850ec2037c40487e082af3b2440880fb9166208206fc7710eba3bd467381910a961552048c045152e116c0288c29037a16140e6800b1a4e220c31e804d091a386c01c8519119a03f464c88ff19ea14e406d893d1b6a306403982b50cf239146788d0b08f220dc2658ec9061603ec28c8a9708b613847648d2700a60ab414182d71b921e4c194881100f2037c04886a481f70c4c47d8181031236d42f487711dea37240bb409181223bd206dc883009a24c420b820f0eb611ac12f40458dd20144349869102c23b24022893d1b6a349c61481bd0b0a073431e8c19017233d464c867919e2342c23c88370996002c29c82b5122e235c77a8a9700e639144418e1b0306014434986911d92036c2d985b9008a24f46da8d27185206f42c281cd0c7a306405c8cf50072326433c8cf11a1611e441b84cb001614e415a8425122e235c77a8a9700e63914441848d1c36069c359876d03ea204407d8313055a36d46938c29037a16140e6863d183202e467a8c990cf233c46858479106e132c0058539056a1a3477a8a9700e63914059845b1d5201340298e1b1d2a14640e78ef50166386c74a837706ea055c050815b1c0a16041828245104e0a1a0e7c37108da0d1c216850309e6))))) (q (q (q (ReplayFast.packedGroup 6 0x226156836480a309040c185d8806b041c2d985b908e2014c013857f08a200e40c584d3025e14043f487e31026055c028810708e204bc3f188830d221fa4409850100a6146449e803504ea05dc0dd4051812211b40b0818306ea09d406583b1154a042c0888477028e011e1ab8241008e0224147805100d906ee01c802708a2062c0ab857f050e064454b884e8323299c2d985b90a320a5c2c9806d0cea242c42886dd030319b40f1403588e2041c09787e3110624f434887e910261404029851902ee041c09787e30072009c0c581570afe00d454b884e82ef04141ff88ef10da1ab20abc557104e000414b874f0d9e2a5a097c10709a616cc2dc80270afe00e4140815702c2041c23885bd110624f40ab82810b6616e4013812f02ee056c42741778a8a16f42288519152e236c0bb80530166143c326808b05ba01b412a803b038905de264802504822142097c281004e15fc01c8519006a2a5c49e87f10ff20a0402986cf109e17c4121880d06ca0ab4097416188da060c1d884ad028e20a20adc18900a614642f88243102605660ac8364806b06240c58053052e00d4011802107190566082808b0ecd055e0c580390aae209c0008297152e1b3c3a785e8825f2a5c5308883107a1324333894b10a217841728669095215043d188b7134204fc0c18218820f009c228851909f21382082c10706ca00ec045806c815f02bc27640e591aa13e4236837906e6093a06fc0450211009e0138a9b146e221c11d40db85ee16aa05ec7710d150256753848b1d510246279837708d901e62d9827e80a3151415b4045886e10c405e4027808a220c28c86cf004e21440398079012a2c3c0288db507320e9419a8337066219a42a0815880a302542d985b90122009c028807912463914022807300a610dc3c882ad1b921464428894b129e298476480db0cda1e8c47b86e910121b443f280b90a39036e61481bd193223fc0c18ea711061c5477a83b50b0a07346938053091a386c2538e950212204c14685f119f61dcc3ae84411c0a21ec37480fc817327ec2a7409580f214640138851008a1b3c02680951b6a0e6419a81a507a2138204ac04514c201440298027086e1e4415680950f4623ec04880791246220c38a8ef51852349c02684a700723b2464c8099028238142e383608133004c00b83f0812b09fc048802700a201e4491804500e61464428843711061c5477a8d27009a014c61484a70cda042440982931d9217c40c18c990ee61d741b08e0510f606e407e83d11199024603c8045004e01cc04883a51b6a01446938c29037a16140e6851900a60134013843710a20114039879105be05dc2dc80910eba339c679845b00f2326447f8cef1a1611e441b800b0a723b242d98183104e122c24289231c8a0ab46e488830e2a3bd4530863d091a386c2538039012a060c1bc83730bfe372477a8c29037a16140e6800b1a4e014c24684a70cda0424409828d05163b242f88cfb0cea32643ae858b0aea23fc67382b5051e0a1c67a8cef0b460edc68484791a0a381441b8d1b05ee132c0b040958f4623ec15a85a3099637546f585a9012a160445a88b90282076c0c480e4812b381441088491b7a20444218c190cf1024640485f080f30144022802700e61464428837906e617fc02984370f220ab46e488830e2a3bd453083b5185206f42c281cd0016349c31e848d1c36129c74a80911d4e01e42de8e45125a24f46da8c19193219e447f8cf119ea342c23c8539106e165c26585a31baa37ac2d485ab024a170404a8db51a4e204c14685f119f61e4c3ae881119ce36f42a588490f8a217c4258e271c220fd204ac1090cda1e8c1d487ff1c4e38f41c287611d623b0432d8ec9088901e6022802700e6014c21b8791055a29844418095125a01e4334876f095222bc3d14079910601140138073086e146442880530f220ab40488095125a109472282eb06f60ddc367804d01321184233846907a21d0c413876700f217b40ce80fd0c72072c0ff8241036a06ac21d814d0d4e1fcc35f8533041621e204cc051185206f42c281cd193223fc67a863d183219e4678893d1b6a3a9c022802700e61464428837906e617fc02984370f220ab46e488830e2a3bd453083b50016349c2468e1b094e3a5404c8519119a03f413f80530cda0424409828b052617c433a81830ee61d742ba821f095e01e404586a481331e8c1d48ec9037502560268417041e036c1cf83a108d21a92048c051008a009c0398053086e1e441568dc90a32214444187151dea298461481bd0b0a07340058d270c7a123470d84a702ee16f4722892d127a36d460c8c990cf223fc6788cf502ae342c23c85390eae20442cb84cb1b7a168c37388490b52024433687a307523b24410409180a2009c21b804500e6014c3c8851910a205dc2de8e45091a386c441892d127a36d461481bd0b0a073464c88ff19ea18f460c867919e2342c23c81570eae132c69388111b7a1b9c4248dc9094e002c29c85970b4616a42d985b90306013416f88270916121422d87151dea042414586750aea0a3c14383b71c0a3b244104073924213da013c04500a230a40de8585039a002c69388830c7a129c04c80730b7a391405e84c9126236d460c8c990cf223fc6788cf51a1611e429c88370b2e132c2d086cf004e3b2444187151dea) (q (ReplayFast.packedGroup 6 0x5ca08dc0850142156429d815080d31ba4034870b05021fcc10f40f392a209ea050c77102ee2a442ac853b0ab616cc2dc86e902fa0a043f980850d7e02842de8121024e04a444d893d073203cc49a8a3711be28ba050c0a1107e2022050c309084618e40ff83ed0236046416180a104d105f654887c882ef2a440bb85f1101105de54886910e9e17b415386ca82eb108c01b847482e71bac36d88090ef501760cf824105ba18fa02bc05700b9058651c815b91361b620acc6cd0c21054654a875907ad017654a805d0eb205420abccef1a1618620a8c05d00ae0f5a0a0c6b70b0a32d44178cf1075e1714062412f8826083a088c6f7061504360b1816b08c9041e21c88a8820b15c475c40fb95220b1c37480fb0a9e196207dca910dd20b1c17740eb898e2a42074cc19185218f422a40e5927e063a065c7730c6d031635b8585196a20bc22183811086339c21c82090ff61542057c019003600741c5409b8ee617c2045c6210d4d009e184802680ef0f6c16e849a806b2a6c51b803480a323541274047855a0dc2013c0271536011c51b823a807f00fc3f74047804e221c54d403f86fa09f201ac5d10999009e01384510a3200d4237403b82860ec201cc143033500d601a875d00ee00e4023802709f211b401a87730afe00ec14680e511aa090432480c3018a0d2201dc189031601442468e1b048a38140238db51a4e32640ea81cd001601dc61481bd11fe33d429c82b5094e339c6778d0b08f220dc26585a105ee16ac01c802709f211b41b983790bfe01e42bf863d0eb63914449837501221bc401a84510a3233ec3b8876d1a0a3bd468d88111b7a1b9c3ff8e271c7a0e14217808b01ee02cc3a78c19000219e4036854b00761f14223882b1c1e388c71c83ef015e16e42a2803f03f23b2404d81e901f61b844908312815f009c27c84510a321382045c05309f206243b9851905020584149843502b101de0238039004e1bc401a85190eba01e42bf868f09f21dcc22880fd02c216e42704051808e00e401386f1006a1d7427c846d00a20a0403c857f06e60de43b984510ee21db407b84af0e9e16e4000818300ee238a028c0790afe13e43b9845102c216e43b884ae808f011c028875b112624f401a87db125a0e92023c0510eb606240bc805311261bc401a802708a200e428c857f015e011c1b2808b0ece01b4082803b10260a4c08687e5109e095454b88db0b2615140df40af927a10dc49a83a480a300d43ae8027006a032c02884510afe02bc441893d086e24d41d240518e4e11440c4818b0de215fc3b987710eda03dc257874f0b7216cc000807500a1032e013857f006a1f6c49e8451110602bc49683a4815f1dcc2de84af0ee101d603a819a808f011c39340a187ce0f7a04dc4bd01d603a425d8255048e067a03bc189031601b403ac8270ece01d2039c0af04bd01c61b4804781360d9201ac02708a200d4378849e806b009c228851908de011c01a87f30fc61a443f4871b0f9614042d985b9148e1af401384510072062c269807312ee25ec4ba85d10bc6054426b84d91106010c2398259014200e401a87f3008e1f2c0c5802708a21f8c348871b00e6178c0c487e91026220c4bb84d30d7a135c021847304b213640bf8a9702a217444bd80530a02291c2bf8157101a01dc12282c1050e01b4533859d00e219b4083843711de05cc0654107821604640c840a1812211b41a4837508460d5412d857f02ae1d4c05040cb8f6e061c2fe40778a0a01dc17e4073819600e402384d3006a11b41ba809103161fcc3e587e90e361f8c28085b30b72291c01384510afe041c0ab811113e627bc4c0898b01421a4440688030d9e13dc0398a6105b6094a050c1890316220c54b880d10060b6c0ad8053048a050414380e7025e02820adc355082a09843c78870825f10dc28441119106291c35e87f302a2135c26c804308e60d242118111106a20ec3a7845902ea19440d04111948e26842fc835511ea0842065c0350fe61fa452386bd107a27d40d989a109b205fc26c819702fa054449e883d148e220c2fc825b042206344f282730625011e28c802708a213e42704035804e114428c846f008e16f42d985b9006a009c2bf803909a6032c2ad855912be259c4b48a970e9e0a5c1dd806d02c206941ca40cb808e00e4013818b1106134c2d985b9006a25f44bd897912ee04bc023802708e2220c029803512fa25dc28c893d02ee009c2288189031616f4441897912f6173c49e80530afe146414080cb050200e4013818b110625e44bd85cf00a615fc05986910d26055c2f186bf152e143c0ff83ad0c99032e2f889310cce090c0ad881310a20d94084809b01960b7c54b85e3056207cc08884ac82ef14043f487e309ae204c43683ff020a042c08c81ba825f04bc2bf828102c2055c2f4412f8fc6054426b86910d26010c1a481e508e6108c31283c302de0a740f3411184660a1a065c8270ece1bca023c02708a2146427c84e0806b009c2bf84510072146401a850313ea27cc4f788dd09ce16e42d9818b08da060c2388053025e14043f487e31026055c0b083b104ea032c23b81470cea042c0238110825f11b42bf82810fe205842ab8157104e17c415b82e1052e204c4068357152e0b6c0848a610cda1e8a01ac107004e114428c803508dd041e4478a370e91) (ReplayFast.packedGroup 6 0x33d20e6c1cd19e5002e0e6800a8487090c2a4430f8486152a160c24319e10ade35b8456837b06f422b42b58a06146c270425386922a6a0a0cb0504a5041e0a0810682b304a40ac41538312054a107c307041d0ace19b8a9a828f0a040a34035824e00d2153c11f054d0a1e1438a9a8547221419d427791ea2104189420b8efe024a0b9c861113205ca103c539069e1d120f5c1bd0b09061669382b5030a002c29c8cf319ce171c5484185839a1adc2c2417d99f612541914161858a11b20adc2c1152104be0138a9080d310e445e400d95320c241058e95153201a43b8868b152a1a3c0978e451c0e09dc6da816119ce1adc2c281cd19e630a460c863d040e05f40ab8c990486210c3ab822f0a72165c70d8a910846056c3fa870705460e3c44d83b5001a0adc263874f00023b2410d8cad020e06140f58a91050218da0f5c50f0d7e07140cf81eb057a3a9a0c2c95f0ac20614384870c84ef226c13b86cf15210a8e3b8868b152a2a6400683d1152202cc01b83bf0c6d09de3a78847120d08663748a908417003454c82a30432295410586910d26226c13b830f033a0acc0ac89910dad0c3e423870d1242184a15bc6cd061d085e34a850684172a441058a9900d2112a105ca9900d2082c28d82b684170a8c52a86910d2609dc10b800d15320864349827708a201a41c686cf0d261d3c19f832104161d3a10cc693064202ec10c8866871b1b4437482e310121cc428d8a9900d20ada1c4c1f311a90a8e44d86930d221dc44c786d6817b0b243be400d801a02f454a400d80f6003400982450166242c33682a280df01bc1d843638ad21622157c88506c5054e09c815308d213fa10cc129055e0862174c04309ad02063b3825501020ba21c0c66b12a2239213fce070ad209fa1bec8a515350dde2c0828700d2116c2b74375900237242ae4371810a1afa107c417041d082e000821a830b0dd454883710b221d3c0c2820a86eb1dcc54888090be10dc654a808506e2209c54887c9050205d21b8c80903e6156c3b9832100020dc4000874f0b222a421b8c5e90fc20d642f782b1152d06ce0d98a94837f2a5421181be86cf2a540d9882685830b0426f43619b92129c2d1435d8d3e1a8439441b3884606ca089c1170092044a16fc43105bd037608a80dc86af32b42638326869f055c41b41d793ee075a1a4c883113e2a542c08286868f16f44984287880a2c3c14343418a161444552433f908e1e520efc1df03890cde2bf844d0a790cc62cf8dc91ba90cbe36582d286531adc221423994ce08e2193ccb5105d0c9654a888306a90c8e6848d1e86330cd46da43038dd20d02180c93f12720b1a170c25b085206820f5cdc909aa37542cf865f05ee1ffc71385b1024a170471e83850ec23ac47608445060607ac25c843d1d7a3ab474d83ef1c720b8471142df85be147a11cc6d304721caa179ca990a260bca17eca9906360d62179c31b06150a2e0ce8399051502ae12082dd06d5020e54a83250106015c05542c386e60b0a0d9ca95010a16040d942e19b7a0b82177c92f169e24b2176c5db0a4d0b864248e0e828f1fcc042858c8277051c2404137826e04c409d8a6105a90b66443888b02e10b5e1c48a9885a3203c163873083f707ec25584b10d750b36307830a842f085c54b42c385860d3a160cb3109b50a6e404829a857b0084011830904820b74289863e82d31eec0b487b285732a6418882b7953213e446442a782060e64134429d8e7618a439742978c561cec12b41e190fe1d2c0f0429383e60ec2079c66b14c203ca147c2b90d750a2e3bf8172806b2a6c44a8034850b2a6c4478034850719c40cf427f90fa38ea13dc5bd063604ba134c6ef0bd5098e54d889708090986404835c84b3009c548410d952a0d54086836684a71d6c191412f872e04ba123c28d00a6071a121c679152108fe3b3863882e3215c54d416b82e205ac3da423d839a075464c4107820e03120acc11f02b1050618c8140847715b454d421b8d4a2a6210cc12711e1082e3b8860682e725840b9411b8fe6046a04cc0991531024618480908413165454d400993fa0022102c7ed152907fe54d82f30a6d01ee1ce807a83f31ef43dd41f587562a52044c4370111025e3e7809683e307c442c41e98eca2a6a0e2c1c51c5d079e1b7802f06c9079611e8e391c761234703856683c70b8c12b41e193f614aa0d9c1b31529077e0d5831e816f2a6c41380b6839f00cc02841cb952e126c56e8496838b38c40718602837f2a54164849083770c941f641b3857a0f520d2ca950b0e0fac36340b5816a1a740cd419795221ba42b941919536226c11d8b550d09023e54c818908d20fa203dc07b011d063e27c87c0831b214c71f417f9532140c272417d905e131c5484177877a23a20b9c8330e1901a603487708243109406a406995221ba436d80690246049c3bd880881b310fc3d281df091a381a034c5d100d22a5446b4077952e01dc0cf40d5807a045c06a406980d204fc06c8a5882370a04042821a80d3296403480d9810a14ec44d8a910ab61dc45178a390dfa1f22050c63f06d20124027819f05b2066a034ca910a76156c050808500d1028608d808501422a442ac853b161e1dc4090830908460f540518255101217c405980d910ba0cf438187e8824329643b8851b0a262a5c37486d10602))) (q (ReplayFast.packedGroup 6 0x94a0a0c1411531048e091815882a707dc0a942438582090a153c693054d0b0608482c0877704fc17443ad868a19921d5c2f70b590ea64fb84e6872b171c548438d99f61d7a1b3ca9503ee09141b3414d829a052c3534387927a0c921bac3751c1d037e183837901bd0dde703888086d720ac1ca428591460a120b0cdbd02c10d8e40f87d482c30d3c0b0433f894e231a16fca95059215f41ea42dd910e28ba166c73b09110ade2bf8050853b055c2e38ce6850b129c4404273898e207c139427f93f61cc2139c4c71a4e09cc2e3425184a211f2139cce7018107760ee83ee806b2a6c01a8a910f91022e54889f50ae60b8c04581a0806b2a6c3b88a91005a00a437b81a3077e2a5401a82850d220a6a138c0850ca5093e010801f00320a043f9824e82fb05f4673815684cf36f419f424b9a4e2a442638c9901d2171a11fc123023e178c0ac42358e6e2a42115cdbf088d07761b1827e83972a5c2498b0d092d037e20b80de8373131c44687c6835f092c3bc418d995a0eaa0b0c3a91b9237420a4c4310e49051e1b98160828b203c374841082571dcc40987e082130adc41787fd0c2a0ca206fc03d0bcd03063ea847d066e02de12883ae811f32640de405b99320c3a022ca970a26072a00aca990a2a023a009c01306122a62009c015152a004c54c8513018226ec4db89b308c20b34548802710121e0c394812b00aa198c441843b0ad60dec3bb4015802a257c0098a9b0b02118406086690bc6068c2ea8a991522144c4b1896106120fa4166805f02361d3c07b40158182257c54d86690bc6068c18288268027004c0d785e301821ebc2e187aa802706bc2f1895f15360304336805b016e202454c80c112c2258c3a7830900b6005400981af0bc6144c4dd89b3046a1bd43f2812b0e520a0402a8145008a0da4331837b087608fc32540b7952a20242e187730371016e06f88130456099c11580df102606bc2f1896112c602dc4af8a9b15321d3c2dc85b3021239140608ec9137626cc02d8149028a1f843f287290f3e344c0ee405b8456037c40981af0bc625844b180b712be2a6c3a78109185239140608ef508c20bbc13887730eba1e7c6898e1b04e607ac67381cd19f60c8c005858b1532349c41b822d0b02109440985131d9218f40428a91193217b40de87e501fa3064677811b028e11d41878d05027e017c74a8043066e1f1427381b5066236fc281834f09be05340c684c70e42372432e8cad0fa615e4461838d0b56049402d42739536068c182819a84e317c45484267952a06bc2f1896112c62a643a78513018226ec4d98663046a1bd4095872900aa0514022836906f617d421d423595320962115c3091531063639b831e81bf2a641848cfb035e178c4b08963016e257c3a78d27021230a40f5800b1c8a03043368ec91dea26ec4d988090db61bd43ae879f19ce344c0e6858b064620dc11680df0182257c54d8a99035e178c05b896112c6042440486db0f3e344c3a786f50fca16e42d98e451d92077206fccad07561ca40958cef1b920d8402a81451a0a11f470d88a301be381c17b8a911932131c0e480e918320c7c3e9865d0c7a157c2d588811c1e159c713818d04fe1e941c2852283bb30a40f586db0eba339c0e68cfb0646002c2c58d27106e08b414087730e9e3bd454d8a911932009c26381bd152a381c3df8cef0b0221ec04287c71a0a046c35f83370f8a04fc1988dbf05ee0d3c0ee8a910dea27d4153861f0e42137a0eecdb5094e108c0c18447031e11d4415803d1c1e37240e283c2835f0304334419991ee1d0431a4109818219aa05bca99063603043348a990a262a644af8a9b0b7a118408485e3034602dc54c8109004e2a4205bca9505be02da084c5e302122a644af8a9b0b7a118416689bb136610c4404872903da015409ec48b06c904265488a9912be2a6c2de846111ba0b344dc89bb136e26cc44f839702820fec54a829d02122a542308a9912be2a6c2de82cd018226ec4d988d912320f1c0b1880903921ca421d805506f60da2084c6130ad60c5409e842681832a440848a99137226ec4db89b3046a2a54060877307590306115896112c61d3c2e3810907762a644dc89bb136e26cc4af880912261e8c0cc8a9b0b021ecc14c81a30dde030402a805303b9030606082dd0916175c12985b30b721f9407e88e50ff21fc4042821f086e09cc133827104d60da40d783831549030654d8365086e239412985990b262a6c2c0836506d610dc06088e5113e098c2d980fd010a087c1338aa506fe0e1c1354235804e2024374812b0f060f32115c3091531042640483d712be2a644b089630e9e26e44dd89b713662a442f8875d05321bbc07e83e715360ddc43d889f11ca08ac11a8381086e042402a805303b90f9e54a80270f060a741e643df848a0dda1ebc95f03e62a6a1e7c4c105c50f3612d87a2817702ec1fe819a87873a5470388810fae16b413f81251c5206341f7838510610dde2ce81f306ed0ef619487c68777144c54c43af99f61f1a1d6c8090f6506f60de882f0ffa185444643ab83d632d43fe835719362232117ca911932131c45d4207845e081a1d4cded0ffd0e566f6885e872737b42d4438d9bd6217a198c4d506610d3e26a8dd68693132c198433f8996375a19dcd1d0ead0cde68e8810847b08f46794321847a) (q (ReplayFast.packedGroup 6 0x1efc5488c191852075467381cd0c7a09bc12180b71a4e06f410380c10662386c34986910b7a0c440318a67124e247c1108a951c0a123406d80611432178c0f68a971d520504656824b08c61834040838f0afe3a541bf86910d26178c7548a971c0a2a54059850f02421134711822b1b6a0ce42e94081862216f40f68141098e32b41cf8a95091a381420b80d51c3618f460c80791a4e14fc3c08827019633ec01b828101a6199406e84c5010e080435a83c71a2223ec034808105723a542268e23094e206a040c1190a2221941a04061952216f41888123152e1ba449480630d221a4c14e82db082e299c49380b3062e0fec03080370cca04540408a97106a14b415e8403055a0192030c5bd124e24a412f81a70e9e144c17988350a5a0184382431781662242091ca9112521a44349812305390b6e22d8123152d0a7613d8a94844316041cb864080c7018c54a827b124e10ca06ac1170e1d018e4938929152210cc1ca86910d261ba41f48063124e10cc34886930bc63aa454b868f091a386c236839519ce349c1fa8a91193207541ab8cad06420a7441b824b069e081c19882db0b7a105c059837f0a1e035435a845280c7048c54b845b01020dfc41a852d0a1e0af415682cf0862144c1c5806500c60c5c29a854d00be08821f4c92708661a443498a910b7a24a424284610bc60fa42898a9688a7372413d844b094e117422c881d1c0a3a543068452890b16f4188812306b22a5a091c2a3033a1acc091446d804e2a421faca91098e32640ea8357195a0ca412843cf876611b216dca3707e909fe47a83cf04fe0b6a197c6d109021cc434389fb065d120639d87370cf911ee08b8710846f2a54702848d046d096613d8259152911e612a80d706fd04e654b851308b6019409c80630a6a0ec206ec28101b902e605c8144842f096c10b81a088ef0c2434641b3952a09140d940a38146094a239c07104a911c64a8862b0cd61a8a237cdc911450cbe1568608825304a4197446d894e206a14ac279052a23b211ac257046905b63b1838f0fea14f20b5c16b1106198c0b6446b86c602da233ca6714c229641598a96862f0e8412f831700560d9211cc239092d0dfe140846684fb36d425381850b4500fe01f837f04f90bfe0de8cad098e0bfa233c637152103ae0e6815701d60c9a05bcce701d602da083cce703d607340c68157195a2a4464c84c7111a041a22ac1090bf6339c1ca400b80160f5c24a8ce70399076603f811501ad0746354829a81a303f4068406f80d601ba080c1d903a102fe0738101017d0d462bf835085af1f4416b41c19102206c0e04453903611520e0c1c1083e114a232c74f0fc9117640e845c88c73724142444d844e113222ec4a706d51166253843e874f18341c287d10882027c10181990b82049425383ea861b16e428b83a6837332b40dc42d78332187418682d6889305841d9860d10360e14711844888af229c70d8e2288930fcc2244455844e388c226c5c1114e1132224c42f109a0bd42244453824a0e142e0844d8fa211261c3844105af027c10142cf8b7a083a0dbc81d094e206a0aec2d7153102fe05f8aa4808b2a5c0db804502ba0b3a21cc0430891048635a8121087106e65488c99037110a6441860080cf045c01e837900cd0ff640b878308510b9615e840283c30b940f043e79c0a05841d98e0507fa0f9a17fc88d04a108ce548862105fd044e1198112888f123443b444390e621b449a41d183a2067a16bc45105ad0ffe2208445084218721f6ce2307da0e1421783f305ea21341ff43af81d6094219bc7d10881023e047832084a30d8c12883af066d0dd6306841f091a110a0f2c2c5083e388c0f242e78a360b9a004c94f001108ae1158374858312341604427884e2c6c0e443ff888206641ff404b84b61d1c02544439c0e206a1c9c61d08890c3675e84428383386c1c9410786c602da040c299061901a608380691b7e0702007c01f001e0202222cec31265110e761845c87873b041e141999d820662220cec112650d3e6df834e870f3b241c343cd9d920f321f5c8c307d50e4e1c983ea85ef0bdc1f5443f918616aa160c3930b5909be160826e858b20ac7084165858a0592109c213153510f6162876886a30d4454d44399d7620b44b8816e861b0c340ce43cf8e721cf41e7430d8d960c32219ca9b0866134221ac6b5094e1a6c2b2443396aa133a214c77504b510860778e94883f214c1f6441b804e326a1a8c5bd08a214c2112c19d05321b2c0fc40ab8156067a060cce719320424677822519ce030407542c589f20c24162837306a110563e682c6877b1dcc0f9872a827b121c09e4215995a0ef205bc215016e0cea1deca911932131c1de43f58ba20b7215dce9d07e903be15d80ee848730a431e8242881f046433a40598cca016436f417b82f618ba079c89901e508de2b38236881b1ebc3d888e4829302c40a44405872e1e721ffc09f04050ff671184a710350fbe74d83ee846f38e411b42f585ea17221fac2f51d650fc63b085c887df1d8475943ed9c5238fa1f5ce270b5d0f9e7138e3e8017002c2c543d7801614e21e6cef30aed0f0e7798582819f3bcc06743879dea15da0cccef50b05027e77a80ce810300440404083813e2a6a025c8f303310106020804b010509c61c38a9484a709c454a41599136) (ReplayFast.packedGroup 6 0x1b4c0b5401b803e006c54884c71932349c1ed84b71d2a3aec2e08c1904c608c411b4051872a05a42de811d0ee62544028411d82d20fdc05880bb0a26116c00380010702098415681d9023a0e2a0b4c5bd041d028613d8a94813b02740138a90813b09ec54a407199ce349c15b40239d4e07a474a4021852e0b82003ca910552009c00382bd152d001e54886e9069e0aa44418001000a001c1588a610da2202418d843100e2015412b82e309020f240b48923108e1db42f986fb01ed001e16783fb073e0e840118021003a09041888a910dd20d3c15480050b7a0a0c1b4836f00aa02740f180a1047211a410184e10f1609d4124811905120d0c0038b2d0e7e202439941e38dd2203c21481e2869f146c289834395220aa40138a9706361ba4441800514c21b4440487290e6201541718481079210dc156837306d90d06711824e8677339c12883ce84c30a041308a90867316041b8433784f202243d140b9886e02e2199c131152208cc04582810d010c862468854862f05841d5430d9c360afa183c36b058108261c7808c83db097c0f6417b93a228fc47b8a4d02f6149209ec13d04110bce24683aa85e30d0c1d6413b84820cac199813a85bb02cc33242db8a1e0092125ccad0495037620680dd0fc106667538a971d2a0ed40cc423b8766206c71183f309ba213411d85cb08420e4c10b42d786d60dd215fc43f07d612341bb42b99c0e386c17b42b79932042419483ae807300e434442b599ce17fc1e0838c856716dc140880b0fc90aa654a80850b020e5c20980a28547349c23e429f8852104214ec1f3056d0a46058819f04aa01fc20b885c836b0c1c313861b036a10c4058805505f2103c15040b58162105c140885d016a0f7412a41cf8502073a02bca950b02009402b41b39c0e07020ccc5c1066e085a00bc3f107de110410b40118022005c0d9409f813e06641e14217813e085c1e6428794ce16743dc416b82d62a52094c81708e102e600d80b8823f047c094426f92c61692007c021001d08e6148830c840707cc0068804823b019408e85350a9a01ba0fbcce708d504e61038360823b08e424d409f813e080a067c1f704bd02ee1d1837c80a302c4067826f0cd616ec15683a3030e2a44013862305c61ba4404831100a21b14218868680a309bc54b845b062219ac1d188eb019e2a4401386e9030e188c17183fd056a16ec156851300020a1c3ae83a1073e202420b81a108620af423880bb023a053c09c805108010a1e0008a91101217c213bce95049d09be14f8a91101200042f840cf952a0e5c0c8409f819e003404f405b801a016a131c00d05ad09660068350849f00342264243801a0e9a11dc00d0891070600681c0844300341f64217801a0e1a0ccc00d0331020e0068082842300341434209801a0aca100c00d04c507fe00681fe83e3003410441ef801a24020f6c00d047507a600681e883cf00341dc41d7801a151a0ddc00d0f110606006858e82e300341544155801a17520a6c00d07c103b600681ec811b003429f4081801a12ba030c0f30535016675c8ebb0ea212dc06a808100a30a0402c4035872a2a6454882bf0dee01440f9803507f1014646a84f9000202c4188814701be018412a8051049e023415280ed0fc900360068a988297386c246881882831afc46241338d7e06ea091c1750b1a066a01cc021001e00e4204410f88620d940c0810e8243105c02c40d780ba02e600c801d0805028e05183d8801b2a44090800d152e1dc437480b906fe2a541ca8085084602cc06b858102ea0d9c35f82bd04a900363b88809001a17c2090c6e90b2204844b3874f017104863b88a3714b20b72053c3a103e102863b380a101760d6c05340b98ee220243f040a788e60be2031c8f511ee02e2030c4170879004e009813280b720143c3400180c21dc454d825901662494493806100c6016c3ed87df072a1dc43b982f10d260a640008a9b0b7a11440b88a9504ee0fdc1fd83a10afe14fc53387dd014e24a448f8a9504ee20d40908a9114ce2a5454d845102d6075c171857308021ccc0a5821682430a8c54b40a7952a2a6c3b986d30f4e1b4436288eb11ca2a5c12d82ad0a26000c05d81cb0272128c040405b9b923a540318cfb00c205544938929124a32640ea8a910d1e1a4c3ed87df072a1dc43b68299185230646938ce7153618f40de805b0486073413d80c102fa081c19d8a951c0a228c1988835004e0a14656824b103a06dc16084471c3609dc24682a31c463aa405382ad0f2a0c4c22688f902423aea053c9290d1e018c0308771153609ec54a869305322a4449381551d2a0c6c3ef8431004e38146e4839518523064693863d018232b412581b719ce326412181d5039a06f40be8cfb00b60cec1038331050a228c40e82c1088e048c1518ea91c36388c49282770a261f6c059836f03ce050475c8ebb014e195420b808082832a54246844c824720d454b85e30e1904864b789730421018e548806304f62a5401385bd00c21f7c3ed87dd124e24a448f8121106a0a8c54b845b03ae14842b980b706aa05bc12d82e3029a1ea4399412180c21a4c14c40dd8f561eb447240b7952a23d421540639536018a040ca91033e09540d484390cc9018e0308770807707bc01d406180c6018454d8a5880c302042308060810302cc1ca868f1932)))) (q (q (ReplayFast.packedGroup 6 0x6a418e83c1008a067c032806b10120ab411188ed050200ba00bc27b002e0e3c005839503e6004c00380b1014e10c400c801b1522004c37b81a3003d00664508019011a017c14983c10452044a00fc0f30d9e150a00dc3950016005c1c781811d4e349c6738c9903aa07345488013152a04bc1ab8157106e081c2468e0503e6386c0038c29029202c4053843105fe0f04198829301b6017c00c802b076a0be400d8c991852349c548839519ce0bfc7028dc9049606da00dc46304aa388c306838904ed00662de825f0299005e693839519ce32640ea81cd1522004c54a812f06ae055c41b8207091a381400580011c361bdc00c8db5094e0d2406d801b1d2a007c61482ff02c218341138dc90766206c7118457002e08dc125884a803f2a544a8880f11062a443688a6100c212043f5401b872a01e420b800b03e60c6c00980070b7a11442bf817104b2075c0b280df09f2166c01d829d09c2097c13a80350052032200cca95107a0e5400580130dee2a5400c825907ee101c2bf893d110607cc00382710b9e05bc47a81cf0115006654a893d0012220c548883d13ea07d410280b702de1064479808b0d721fe43f8854f03c2096a009c013152e16f417e40138026002c01888a0802f0ed417a821708820fbc011884c80270c6c2de830b0a32349c0098c290032005c1ca8a911932339c17f4017802e0e546734017863616f418585170026143400580b1076a01e410186bb094e0e5428c8e1b04f6381454a848d09ca30a4047818d1a4e081c0ab88370662036c23788810c1a005c1788db4803307cc00540178016052400383c10b7a080c21880b106360c2c28b850d06b23a9c272827b152a12347028e1b002e002c05385bd06be013c6ee8dc90766206c711824f1d2a15fc01d81ec802f0be402d8255023221e407a87130d7e102c063807280270c6c2de830b02fe09ec0098a91152a146c28c8017152a1ba440781c9052e096c4a88009110610a414f862f1076299c526808d071e0c94136893f127226d41684017901e16f410c8a6105b22a4414b81c90c020b52009c1f30017349c04e8cad000e33ec1ca8ce70016298454b8c9903aa03ac41b823d15220d5c10385fb002e1e84689847d0662386c13d8e0514ce116c289801305ee16f43b984671d2a0284246860d0636174c07680b11d52372425380191b6a105c6938a91193207541ab85fb08fa381424683450cca08543e281b71c46093c75c8ebb096e095200ccdc9044e381467d8d270766206c7118457049e1f4475c8ebb0b9612dc10b83fb088a035c30e8019042a10d411b40178016298418d8a9708b616f42898111101200043f040139c0a118a005ca910026028404e800b152e1b4437482cd002e0abc423896111f20bb200bc6d10dd20b34335880905a618b431d825b002d002e000800a802f220c17d400b9932004c37488090fca0284246827b1c0a386c693809d195a30a4047818d02fa20dc67d81eb001608b444682730662036c1ca8ce7152e002418d8431110618f437484c70da23a9c40487f90fe23064074832f04fe17c44a584631b92041430681b708ae388c21785c1002e1e7c689855f046e2134220809e802f1ba43688809122623a415688450d0e10541714013859e16f422d831b0a262a4403e801b0da20444050809d101202ec00b8137077a0b34218801f046a004c02a813c803f008416a835d137e0baa00bc0b10b7a116c18d8513152201f400d81110142027440480070862000400b81ab046a004c12a8055021604ac09e40178142005c2188a9100360ac413d8173000216f418d893d0176144c22d8111003e0c6c28985bd08b604440d1819d053209ba00fc25f019e069c1cc819d04d217dc02a825b06ca0cdc086848b0411005e548801b0636144c2de845b0222028404e8809002e05a405d813712a200841a689bf084d005e1ca8ce71b6a061420b801b0636144c2de845b022209ec70280a1091a027470d880919f6001c6938c290162220c64c8107037202bc17f83490bfe0c5c0b087c50c1a08ac7118457085e014470d85bd003e1ad4425844b046e3a5400b405184aa067c03f885d005e043c24081fc803709ec70280a1091a027470d8cfb000e349c7548051185207ac0c6808f001605f441b822d00b2027418d85bd0862144c22d811110122a44270801b0c76015419a83688037001c18d80a10a26014405884310b7a220c04e8cad04f630a431e818d127a116c2708a91072a349c64c8ce705fe006c08e8069022a0bc2034c5bd000e0c6c04e8cad014209ec2898051185218f40c6893d08b6138454883951a4e326467382ff003620b470d8ea90bfe12347028d2719322a4417f8cad011e06340be883719f6118c30684a703d6002c116833101b6131c60c806908963a5440d834080b336d41ca834919ce2a4464c80af01b606e417f85ff0f8a0584115860d1c46115c2178059003e1ad442585c1046e2134220809e80b3105c0588ea90636144c2de845b0222001c12a844b1d2a093c75c8ebb13d2016208ec003009211ec12d81a10cda061c04488e8805f24943f2401b891a381470d8d27011e05f441b8cfb03d6002c116833101b6339c64c888d1522131c4418ea9101206a430b88f90cc60f244758177055a02246e4802f06320cec1f3819f1c46229c217801b0396) (q (ReplayFast.packedGroup 6 0x2e433985ff19f60a8c70d88a308b2003c754863d1a4e092c60c804908ba157c16b82c503ca01ca014ca910dd206ac18a819704aa010c47e4021952227d437481310466022c00bc13f0235003e54c800d0a260c24003804b0ce60af405c826b152227d421b883d127a01a401a86d114c2218c153861f0e6e244c02a88750cc60f2a006ca9715220112003ca91001a2a440228a990a262a444fa8007011a16cc2dc8017072a0214374804b086e1604184800f009e00c4016803706d20efc065821f03b609d426c867503620332007c01708463aa4000804b15320c2405c83051b92254461483951522009c0838023193232b4446800704e6228c4fa808d0b6616e42538ce703d607341eb8157045a168c04286e90b0224f42468e45104e386c10f81db050209d411982ab09b20ba4125864310da1cfc066845d05de06c412182dd0cea0a3c74a400d952e0112003c001002e2a440428a99009610dc1848883000e0e542c0830908b60c142e98359066a0a84027882700be020a003ca97000e057401082c909f211441ca8581061207cc0dd81af03ce08741ce8143001a00a40078352801b0034109402180d21a4c33340079d2a3724253839519ce012c4a88c2903d607341eb8a990046055c5488027020e08b42d18017010a27d43748581107a123454b8ea700d60ed4000895118520e540838cad1c8a07cc0388d2719f6001c125802080bf017c10e406b843e0874140813f083213645208a3f0199008670d80208097000449e8883126a21ac025808d1521012e0258001127a220c49a886b10da218400088831522056c359874f1261012e0008883127a24d4430886d10c621ac00b806b010a108c03e807f00d60004441893d126a21a441e8009009609e4548873d0e761ce421d816302ce233c51f81ac80ff2a5c1828a9105561ba439d828104b601fc0008883127a005c1408423072a02142c08a9903e61afc49880b30fb60af423c407f90120e9403f8827010e202454c8a9708b60e5443d8313012e0ab411281f90cd21b4c1438646810f045c372407f806e20fc069407d8002220c49e893510c200044418a910d661d3c498406b8e6e2a4201ac9f50dd22a640138309107a24f403488090da2218c153861f0e6201541738874802f000454889f50dd207d449e8883011a023c0008a9113ea1ba4702893d11061a4431e8091000207d454889f5011a03340bc8e05072a30a42638dc918322a64013863d006a3264083807d19ce07540e683d7195a0c9c0ab822d06c20bcc035830901721a4434986e9002e00040bc8e05072a30a454884c71b92306454c80270c7a00d464c810700fa339c0ea81cd07ae32b41938157045a0d84179806b061202e44a5894f13ea1ba40fa807f000205e4702839518522a442638dc918322a64013863d006a3264083807d19ce07540e683d7195a0c9c0ab822d06c20bcc0358309017224844a5894f0d221a4c4fa86e903ea20f449e80870a9e1c040ca887480ff08cc07d864313f601fa00bc09d1296253c21b863d152227d40468a99004e07d470283090fe21f642a7867b0e5a0154150837b1c3614ac00b89cf1d51027604384d8812324d422183990d660aac26f82810fb61cfc287823f00ce1ad403f408f85de24c4333886d10c2033426f86b3033a00ba046c7f901c901fe754807e810f2a44359828b1d5207d406689f51c0a1004310864300ff386c00b407d9c0a18f4077807d1522011203ecea91c36005a022c00102e61ba444186cf0e9e0112039c42f02960142035c0011c8a3a54092819906420e12034c2b100b1019622d819880c320240008a990d1e024c227820b01360564533811e80b7349c64c8c29037a2a44263839519ce1efc12840598d9e0a2a028c84d0b960ffc10b40499b922072022c667053500ee6da833e806b32b464c8107018a0a12003c8a3000d00be08181270d220a6a015c39519ce08f469381388047063420d81bc80431174121401f872a339c0ea81cd0212055a00dc0011c8a0ecc25381c080330e0c024842d0541005e6938001072a339c64c81d5039a30640848157106e123454c8a911c8a05e46e481391852009c06d80c104960a14009c1b7044100060008a98801726fc4de85ba800f32640848a910652001c24a847d098e201a003cce7056d000600585bd002e2a5c22d859d000202ec0764001872a002c003801b0032000c1e08013002e2a5c2ce85bd08b603b4548873b0636144c46e839f074206041c78785152a15ec10181f30dee02c411c801f082e000401080130dee002c00b8a9708b6167400d8019000e000c000891900460a4403282ad01b9008e00986f7000203da010c021059620d404886bb0cca010c353829100ca0ab40e880dd124606d2010c41701620f0454a8a9706aa19bc47d80b509861a9c022804303f6199200fc12d107a24f433783328037005c54b845b063616f428980131522237437b8007035615cc14080b104aa048200cc5bd0016005c54b859d08b61e1454a825b03e600640b6800b0b7a005c54b859d072a004c22d80ed073e0e8437b8007000202d407b40198b7a001c00580130dee005c54b845b0b3a0e540f9878503020e3c00c8a9504b6105c1658b3f107611dc0d081a9033e019415689190625006654a825b082e0d540c980b7059620f404381a108ee) (ReplayFast.packedGroup 6 0xcc07881c50d6a0b94753824e80271a3c40787e4801700dc1df86e280132a4437484c700163aa454c800911060034347880f12a20e546738cad047a129c117815700260d1c04d82a51a4e109441b82bd000e36d40018267030a0d246e483b3060e0dac2468001072a391470d8321070a10bc028823b02963814162808510f6212c64c8475065200f415a4013872a339c11e8009045e055c548800b1a4e20dc0038db50006099c0c28349094e3aa424680011c8a37241d98e1b061a0dac3068385047638140428305001e004a005c00d0cd62a44441800d00122544214800b05f623d40a240098002220c006868f12a22a5c54886e3126224e440786e9052e002444189510852018c13c869904ae05ec180400d9a4e001c6568db500060e54673823d185206340ab883704ce129c6e483b306d606141a4800d0006001c6da8dc90766129c6148001072a39145488c99098e03a442582c5083e0e142178c19003a000c0038db51b920ecc25382c50002391424680151c0a007c003842300020e540428581098e2a6418484a71b9218f403c8db519ce3914182800f0026386c0a585b900a23aa41da82f5042e11041f782bb1d2a13e405e818f030600fc1d880d90286006200fcea70296014200ec003000e36d46e483b3094e0b1454c83090002391454a8e070b02108c0ee801500a2038c7538ea908b60ed417a821708820fbc74a86c3031e10f4252813a80330f7c67d40158006001c6da8dc90766129c16280011c8a07740288ea9076a0bd410b844105761e9470d85668027001c21183950b022a64289845b061207fc10084e103e207bc2cc83b708ee1e2c13a833910f6099402e400d85820ae2001c05b152200640018013000e36d400e8349001a3aa41178a610da20ef44078ea70d1e09cc37480150fca0a9400f8a990a260c241ca802700a62a54042842310f60ce402b80870155007e65683291931005653086d1077a2a64184845b06b232641948cad004e062c00a8155152900760038db5030900665488c9903aa00645488e07004e2a6200cccad06ae0ca41394003872a00640f98e2f1c6224244818a9105c61ba42468a95010a16040e1868f003a000c0948141029e029200eca91000e123454a8423010a038c54c831f03be06ac01e81170dca065c28183c4803332646938e311c5e070c481839519ce33ec106847d021217ea009c39519ce349c41b8c9903aa07340848156801b004c74a800d1d763ae41da8a97096610744f486550ea2349c54c8309072a01e43478a91193208bc374827306520834656847d004e013422a8a9506ce33ec2c08085047204d400c82b280272a642288a91193208bc1398329195a009c24f8a95002206fc1ce806c801b001c0008e451b9200ec1d581250b820004722821708821f441c28e1b0c19001e0038a95153216040148021152227d4374801f10e60c5418f800d152e3a9c703801300021a3c4a88023001a2a5c5488029003e250c0038a950b0227d43748873002e002449d82c713a221bc5a386e30416101437c8963037e266a009c01d009a004a00ec007152a2a6400e8a910b0200a44fa86e9003e21cc00b873f00420c5418f8011001a2a5c7538e0700f6066c009806d02be14641234023800e2a542c0802900422a444fa86e9003e21cc18a831f002e003454b8ea71c0e113c1538721002500760068a97152200a400f8943000e2a542c089f50dd221cc00b800912760b1c5268023062a0084034801d04ba068433187cd122500a6548800d152e001c0f9806903460d9a011c00d152e1b4200fc0011522003454b81730dd2007c17788630535004e70d84a71b9200041ca8ce7193207540e68a91098e0ed4722822f02ae1efc0fb827311460a14015824b061a004a00fca91001a2a5c349869100b1007654889f50dd2001c54a8581054e187c38f8016801b001c54a8a91010a0034008800e801b001c54a8001072a16040108a9113ea021454c802d057a108c014831f0c7a381c22d8c9903fe007c69388371b92008c02d82851146339c0ea81cd185206f409c8513094e08441ce839b02b2386c3748e45005e0034349870700b2190c7548243003a3a5467d82c9035e00e403b401d80020e546738c9903aa07341eb81bd02ae08b41988c19061e386c72288a3050a0c34018801d03be1fdc3218035002500c6693842315221ba40008e4500520c7c3068385085e01441f98e23036e1f142a985ff04aa1c1c01e80d0805b00041ca8ce7193207540e6859d006230a40de8157000e2a542c080211532386c548808513ea381c7228dc9057a0c24289802d0a8a349c02d81bf106e04e4451828508463a541ea8029065a0c7c31f809509063ae4121402d800e2a542ce80310b0208041ce8007152a0c140008a990612129c6e48c99185206f41ca8ce703aa073422d8e45005a112c10d809509063a540838d2700b63ae409c88a3049620740d94035872a339c1878d270f890086096802080630184548402d8612144c2e983350c7d008e0008a9902b2024a00bca9102b6005c353400f8dd21dcc41388090fd20a040ba400d861200041ca84c9004a03f421b833905c9001e0008a99072a339c722848d1b92129c184804b12a230a40f58023039a0f5c0ab8a911932009c2638cad020e223411683630b46001c0068513057a))) (q (ReplayFast.packedGroup 4 0x54427a81330cda0a0413a801514ce2a6428c8309072a160403c8043007a0cac19e86a7033e1cec39b81d300de0e4427587a3017e011a00ac01506f2019c08080bf0e4d005640487e90eda039c5338e951532001c184839519ce32640ea81cd1a4e000c6da86b50bfe0c8c41b834904ce00541f2834b0b323a9c6e4801a802b2a6428c83090f460224475889908c9004e21180850b022a6400486e9009a0a3403d83d100da066c2ee83a902be04fc0e3873f002e1364021847e801f1144032400d9532114424f400b8692099c1864009801a00041ca8ce7047a000c54c80071b6a39140048a95002202146e484a706120ecc13e8a911932003c0ea83571c36055c0058d2701f202b407080ff106e099c15f82d7070a10bc00986c30186048a009c39500222a540428a91001e1ba454c83090846160400982810dca11d40cc82bd0542050419583d280170e546738cad047a00245488c9903aa0d5c0ab800d152a2a440038001072a0044042800f0016386c2638c991b9209f40018db507662a6418484a7084616047228d27106e099c15f82d7070a10bc00a84f905be051c12280d5003a050c194884b056a0ec200ace07000e129c0018db51b920ecc40d839500222a540428a91001e386c71186e915320c242118e9500260a0442e83390c72) (q (ReplayFast.packedGroup 3 0x4c67d800501c61a6c08a8323106e0584005860d070a10bc0078015073a0914036821b001a0ea401282db03320b7414083bb08bd005654a8423072a02142c08a99001201341b3801100ea01040a881a50102062413a83e30b720932002ca95000e0e540088a99001201341b383090a32014c0098cfb084602142c08e070dd201e46da8185002a2a640048a95000e01341b383090a32202421180850b021ba42348153031202641d4824109ce214400c8043007a0cf400b819f04a60f4c38c87230e42001444f85450152070c1818663052900662118085058611d40cf870701f900563b38245033606fc12980a30422) (ReplayFast.packedGroup 1 0xc88a91153200240138a9900121ba46938007009a36d40c28e1b000600041ca8ce71c8a2a54703801106ce108c64c81d5039a129c184851900a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000420088040000880800010000000000000000040a00004201000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000420088040000880800010000000000000000040a00004201000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000420088040000880800010000000000000000040a00004201000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 44, 53, 58, 77, 79, 86, 156, 175, 183, 187, 206, 215, 219, 229, 234, 250] 0x4000420088040000880800010000000000000000040a00004201000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
