import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c631461883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635469893)) (.fork (leaf 0x2022043c841) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62d4598a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6585b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1a232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x72064)) (.fork (leaf 0x1ee2dc59837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1ee35c5b897)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a432849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3646a855)) (.fork (leaf 0x13623445883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc78881)) (.fork (leaf 0x1722d44a835) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc71873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762cc5583b) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e22c457891) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e26c4781f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1ea3946a8c5)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433829) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1c629451883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e636c698c3)) (.fork (leaf 0x110a1f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc59893) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2944682d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62f45d83b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23a472869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e2bc4780f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc56891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4d81f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x17a2ec568ab)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x20238460881)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21d432855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22844c889) (leaf 0x110619430))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e2b45582b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a899)) (.fork (leaf 0x16625c49883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc4c839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b448831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3a472865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1be36c6b8d3)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3a4738e3)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762dc59893) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61dc39853) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622b45282d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x111195) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15e27c4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x610a212422843084)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce394718c3)) (.fork (leaf 0x11219b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1da394568a5)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0x19623c45883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e478881)) (.fork (leaf 0x16a2944a835) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1622bc5382f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422644a889) (leaf 0x134838))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3345686d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x12e25449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822e45b839) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234466891)) (.fork (leaf 0x1021f43a86d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea39471865)) (.fork (leaf 0x17e27c4781f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1a233c668cb)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c63867)) (.fork (leaf 0x1662ac51883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa34c62855)) (.fork (leaf 0x15226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2e45a835) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3446784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda19426845)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1942682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722a453889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1a224447889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43b869) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1181e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c72869)) (.fork (leaf 0x10e1a5) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x87)) (.fork (leaf 0x16e2cc53897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1d432835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e29c4782f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1be33c4f88f)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x16a2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x15a29416825)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f861) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3cc728e3)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1822844f821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62d459893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1da2b45582d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0xe21b43584d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x101153) (leaf 0x79072)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc33837) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1f636c5d89b)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235462895)) (.fork (leaf 0x13623c45883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f478881)) (.fork (leaf 0x17a2d452895) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1d439835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc5388f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3945686d)) (.fork (leaf 0x1d22c454889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a22c448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234466891)) (.fork (leaf 0x102a03) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c457831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394718a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1de39c678c7)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16629c51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be3446784f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133836))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239454869)) (.fork (leaf 0x15229c52889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12620c09803)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c234467891)) (.fork (leaf 0x104177) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc56831) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x14227c4b81f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1722dc5a8b3)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b452825) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x85)) (.fork (leaf 0x1722dc53837) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21d42a835) (leaf 0x12689c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c6789f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1da3345688d)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c678af)) (.fork (leaf 0x1762b45588b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235464859)) (.fork (leaf 0x1a626c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x7a0d416825)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae35469893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239462865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1f63cc6d8d3)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c71867)) (.fork (leaf 0x14e29451883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc59833) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61cc29833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63d479873)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62f45d89b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba15429845) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x14227c4d88f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1b43584b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23544a855)) (.fork (leaf 0x19626c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x2023c470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762bc568ab) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235c4c859)) (.fork (leaf 0x16625449883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc54839) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233448851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ba36c6a8d3)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c718c7)) (.fork (leaf 0x1c62cc51883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1922a444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c658c7)) (.fork (leaf 0xf21d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c6288d)) (.fork (leaf 0x10316d) (leaf 0x120810))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1322240c809)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822c457891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba354668c5)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232463889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1171a5) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13e2444788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x4f01e)) (.fork (leaf 0x16e2cc53837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1942a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1ea3545a895)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c436869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e2ac4582b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde19c17827)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469893)) (.fork (leaf 0x2022043c871) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14227c4c821) (leaf 0x11f637270))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb0d5a2b2)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c48821) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x20220430841) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2cc51833) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc29833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xe21b435865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x7506a)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x17e2ec4f89b)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a432829) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c71867)) (.fork (leaf 0x16a2a4528a3) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19623445883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de37c678cb)) (.fork (leaf 0xfa1d439855) (leaf 0x12581a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644b889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1722c454889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc5a839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233464851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc48831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239471865)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1be35c678c7)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3a473867)) (.fork (leaf 0x15629c51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2b44682d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239464869)) (.fork (leaf 0x16e2bc53827) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x12223c46889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11620c05803)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c64851)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e639c718a3)) (.fork (leaf 0x14227c4b88f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x17e2ec578ab)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac2582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea35462855)) (.fork (leaf 0x15a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d432835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45782f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1762b4558a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16626c49883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x14227c1081f)) (.fork (leaf 0x1f22e45b839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3a472865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1ee3cc6b8d3)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0xb4561234))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c718a7)) (.fork (leaf 0x1101a1) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61dc39833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x17a2c45688d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2644b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a472869)) (.fork (leaf 0x16e2bc538a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63897)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x114621440))) (.fork (.fork (leaf 0xda19422825) (leaf 0x17e2dc578a7)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x104169) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3646a855)) (.fork (leaf 0x15626c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e460881)) (.fork (leaf 0x1ea2d452835) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644a889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x20238440861)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13625449883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234466851)) (.fork (leaf 0x1021f43685d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622b454831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1be27c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c53867)) (.fork (leaf 0x1c62ac51883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19226444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722d452895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a453889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14224446889) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e234467851)) (.fork (leaf 0x1021e43b859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc54831) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1be27c4d897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10f1a5) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4e01c)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17627c4d88b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1de33c5788f)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762bc5582b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea1941a825)) (.fork (leaf 0x1f22e45a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043e879) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f899) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc738e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1c22844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0x14622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762dc598a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de344678cb)) (.fork (leaf 0xee1cc29833) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c6985b)) (.fork (leaf 0x10f195) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5989b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b897)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x108153) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc39867) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e639c728e3)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x17a2d4568a5)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ce38c63867)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235462855)) (.fork (leaf 0x15623c45883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f460881)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1cc32855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b235c6a859)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234466851)) (.fork (leaf 0x104a07) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da39471865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a433829) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3a473867)) (.fork (leaf 0x1c629c51883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba35469895)) (.fork (leaf 0x19224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d459895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x20230440841)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622a453889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16224447889) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x14620c11803)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0x106a0b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x10d1e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c63847)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c728a9)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7)) (.fork (leaf 0x17e2dc59897) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d432855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2bc558a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x17627c4d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646a899)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xda19416825)) (.fork (leaf 0x1822e45a899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f879) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x112a23)) (.fork (leaf 0x16e2d459893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d239452865)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1d239c728e3)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16629451883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e635c69853)) (.fork (leaf 0x18628c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x17a2b45288d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ae2644b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1da1b435865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1be35c69897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2844f89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1622bc568ab)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1b43582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1962ac45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x107151) (leaf 0x2023c460881)) (.fork (leaf 0x1722dc598a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722844c889) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e2b45588b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13625c49883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45b899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ca38c52865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1ea3cc6a8d3)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c718a7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x11e23445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d452835) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762cc5589b) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3346588d)) (.fork (leaf 0x10616d) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722a452889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1722dc5a899) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c457831) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d2394718c5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1da394668c5)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1d232463889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15e2444788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5d03a)) (.fork (leaf 0x16e2cc4b837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1be35c4f897)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622b45588d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1101b9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043c861) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1822844f891) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb155b2b4)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44431a8b4086b70754192882711850d565a083d507ba014c20481d286a714e436886a086a325440bc8956869f2ba43a6434d83ba1c04313861e86972cec12c807101550d2637386ed061d0d1e12c81a904910d1632686be868720c44a8433b92b22f9c4ab433995ca23cc4a843058cd60c1219bcb011582299c58c432f8f961f345a8432d917e2f94461432b968a2acc5fa8aae86532cec03d825901550c9e4e889d303990c9646788c903a90c8e29c88cf10fd0c7e265848e861f2584187431d932e264c5a84313872e0dfc188c33d067e071a179c2f3127a0c3e4b281d486131b0c236843e860b19344e9861e86071b245e686c28603132c266875285ff036c06e81d285f72b5c564849485f323c447a81cc85ef0e5c59d42f5876225844ad42f3927205fc49e42f1866a0cc40e342ef86760ce40e342ed9f463eca143c2871c190bae1438e0a85d30a1c70442e7850e381a172c2871c09081e1038d2485c7081c69142e1840e348216fc2071a3d0b761038d1c8443088468b42db8442345216cc2211a250b5e1108d1085ab08846874233846633e2169c23319ed0b461198cf4859f08cc67942cd846633c213ac275193d0b2613a8c9c857b09d464d42b784ea3262111c223190109361268c70856b0934637426184c2318a10ac26118c1083e629820f042a3112151c20f18810a7e59a8584853b2cdc164429b87220dfa14cc6c917761b1a01ecb3b007a029a14ac6470d8d0a4e366862d0d3d0a3e2ff860116a10a360688b3c850f38040008e0284f31d6c3ae875f0ec2075447288e916a1099e14586510e9d08de039806a846733b40ee8cee8443342c3298d0c842333ec5bc8cfc8417349c3388d28840f34640fa8d1a8017328c005826b04ea33541038c91193e32bc0058cd7196a32fa103ccc7198a321c5b88c88801709e41438275194209ac6498267190a093463b8237041608441108233040e002c7d88faf180d002e0058c14840f081c6114233846630b2110c221187508461088c4a8417082c62d4237846e31a2143cca3196509e665a8cc2841f083c61781d71861083e1078c3284eb32540f58c9684d7088c1338c82844709ac13a8223042a083c62a8c57189e310c6228c3f1866024c618427584c23192135c24d18e5099e1338261046e319a133c24d18e9098662e800318bd093663581db18d908de105822318b1082e108820b189108461108211187108861198221185508ce11982371f5e3eb460242378016304a119c2071841088e1058215188d082e108820b186d084611082111851088611082231f5a3eac601422380163042110c207183d0856105820f1869082e108820b184d084610882151f563ea460042158016303a108c2071839083e1058c25041e08447d38fa517f908460058c0a841f081c60c420b8416083c7d48fa717fd083e0058c0c8417306c103cb37182d002e5998c08801300245d9800a83ff00245d8800a83f700245d7800a83f300245d6800a83ef00245d5800a800f00245cb800a800b00145b0800683eb00145af800683d700145ae8006800700145ad8006800300045ac800283bb00045ab800283b700045aa800283af00045a9800283ab2ce459a8b4c83a72cdc5998b4a839b2cd459c8b48838f2ccc59b8b46838b002c59880088387002c5978008837f002c59580088373002c5918008836f2c7400541a39636002a0cfcb1700150656589800a83272bf400541919502002a0c6c9c30015062e4e0800a831326fc00541879092001a0c2c847000d0606422800682ff210c003417b907e001a0bcc83d000d05de41d800682eb20e400341739012000a0b8c807000505be402800282db2004001416b8ffe000a0b3c7fb001505963fb800a82c31fd4005415f8fe6002a0aec667000d056e332800682b3198c00341578cc2001a0aac65f000d054e32e800682a3196c00341498cb2001a0a0c657000d04ee32a8006826f187400141338c32000a098c617000504be30a80028257184400141298c1e000a093c60d000504962d98006824716c400341218b5e001a08dc5ad000d045e2d480068227169c00341078b4a001a081c5a3000d03fe2d0800681f715cc00140f98ade000a07bc56b000503d62b4800281e7159400340ef8ac6001a076c561000d039e2af800681cb157400340cb8ab6001a064c559000d030e2ab80068183155400340b78aa6001a05ac52f000502ce2968002814b14ac00140a18a4a000a04bc5230005025629080028127147c0014091800e1474002408f800e146c002408d800e1464002408b800e145c0024089800e14540024087800e144c00240818006143c000407f80061434000406f8006142c000406d8006142400040698006141c000406780061414000406589e60022031c4e900110186270800880bf1364004405d876a002202dc2cd0009016614e800080af0a6c000405585320002029c1290009013e0938004809b025c002404781260012022c091000901060478004807f0234002403581160012015c087000900a602f8004804f016c002402580ae0012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x7d4096443d887a2d0a31ec4371685187e0ee861e852f001c14b463b887e2d0a31cca01168118de5018b408c6b28145a0462583fe2c62311caaf168918760048b1e8c372aac5a2461993f62d0230bcab5168918565588b448c272ab45a240cf819e2cf2248c491168917ce2f98b3c8be3076c2bb45ed8bda2cf22f7c5ef167913d62f88b3c882b002427a440f881e10545a744af83ba1c0c325861e85a31b4c52d869c857b2d0453084af0a05098616882bd19c6339466d8cd9196a2cec0718cc5199632e46518260857b0af465a8cb919460982308c19b0502093a307cb4515ce1c2c290460d873626541c04339906a0ce2305cb0d06f918266ad86d51ab90dbe1b78b408beb002427a40d381a62cf2298c1d710a2153429842958d9a0a522f5c30302821b440ea45e592e225dc5a845df887a2d0a2b8c57118a113ae2758f768bab13ac7ba42bd857a33422b2c56518f915762ae8c8a8ba320744d0893880eb069c03a45cf83ca2dec0f445cd8736171640e8940864339c41908e7280eb076c19a80748b6736a43b18daa8b632d0c226846d087916be75d89671d7916b63ef85430d910666371819903aa00140e945ab9bce0a2c6f245a99b6e36a45ca8daa8b4f39c44688e7285ef0b14200403d85ee00f22d2cb4308d610d2196c8c3065a20dc1fe4557864a155c0ea45a396820acc25e83d48b43258c4af8b508b0b0c7c5a24583967602bc5b280aa8aff23cc55845758b3a0d3a145c28b0fd62cf22b9c25f048906ee0de81bb038d10ae2ce85ec84d710ac5a242338ca21afa111c11103c508860eb8530842319243ae8750840f23f447c81cc801708442b982070442093468482330016328c1118cab196a32f2005ccb504d632fc669800b19d515ce1058d32842335146a18573042234d22b9c24d1a0a0b6c17182d3841634c2126c2d30ae60af4669824d04d633022b9cce9057a333c6628cc719ce336c5b98cd8857b093465a8cbc84c3083c653424d841e088c656420f857a15cc2ba824d04c215c410745758aca31fa2b9c55d191915c66268551189d15be6f980071be915b671680051c5d15ae2b58b3d1dce0ec4774456b9dce26ec77445698ad22d047a38a651e9115a67a3837b1e9113ae2758f7309563dc2275c4eb16890b267c981ff1f2909d67cd80091f3909ae1118cb104ea15741358c9084470b242b48565044515a62ae8c8e8acb31e459d807d18f5158e70f88371c41158632887d90ea9157e6d482311b551576643859f19110dae32887d906d501d603a806a84bb375412e8dd68ab7206c4a045598c8e1b120bdcb4102f605d44fd4557902e220a2aac87d110614e40ba81d48aa7267c4ce8b508a5f12ac54484968a5b2cf42c885ef02421d4a209cf2b08263cb2295c6c3028203cc0ea4529926e2fbc49f4527968228045f08a028a4b2cf408981230bdd050635f81410d85148e3f3864b0d7d14865a28aab17de2aca28fcb4308d210fa255c4ab0a3b12bc5a0449389262d1228dc7df0bd9054e09d81530d8112be56384af1689146656189c71569145e2228451169d14560d8814b0502090a289c4b5043a0792288cb41089a0f52287c3d70a1b102420581d2888f111c2298b4e8a1726ec59e4509903a265447d8ac31271141e59e85f1020617b2282c4a70931140e4fe8b4088cb256c23289508a03086c0e944ff80f6029a27ecf2b14723cb227dc97512f207520c6c1d50af60c3c49f416782ce06345a8444f8dba2d420f1c1e316d6079a1bdc44f1685042e085837a89f32d0c21b44838906090a27bc1d5000a0bfa279c6ef0dda2d421b4c91306d113c642a81cc89df19340e644eb9ee22b2c7b944e98d8e2edc36244e78ede2d42271ca3b147e2d42017c02f1675121e4d8848689c335846bb421f9b52087c6d544df902224fa26ec81703a9136e41884d992b62efc4aa40d581aa2cf226bc0ff03a913565a1846908f9134e53b848089a320d453a8372899b2d0c259c46b08f9128e4ad8bc112b11276325874c891314443bf877c890f1fb42164481886a2d0a23fcb4308d210d223ec435168511ee7ad81f91eb911e65848b1e88ef2e4412240d7967a0a0406b437986f22d0a232c11306e9108e41a8ae50845117e06b8b3c88bb075440b894081a32cf45b780d088b72abc5ed8ab488b30e045d3837c88773a5475344399de607dc77a442f9efa10ba219c81d168110c65d4849487cb0f947c3442f87ca3e121a6c66b0c9a0d32216cb07163d10ae24b8b8f091d10a61238b8d04850fae57283ea88470eec4a84421904e25621b6cb4509960db21e7caf1079d105e572833b06a2046c0ea44118cda1f44201c6cf0d8d0fde36786d316a10fd6795840d1e590fce53d843487db23145dd88c287d720d44a843e990f62fa443c43e59f0207ec7c143e18e2a1c4c0e643df864e2aaa1e8cae7079f19443a643bb921a0eea1e4c905069e2ba41a88753029207521e3c12503a90f16388870f03990f0e41683c18c9607321dfc1b504850eee48581cc876b1afc5e786c08767232c4668b50875b048c0ea439d8d322f3c34b439395b62b845a84385905a22ea1bdc3d917360f6a1bcca69086d0db65a281a106d90dd60c381d486e722f45f488ba86df207456189fc86db12a424a436b8e162b9c3a64369922207321b3c70b16890d960fd84e28223) (ReplayFast.packedGroup 6 0x20743fac87b01ce220a3f9c2f3061e160422e47f1861e075440b893e8fdf2d0c09e87eb9686113427c47e5968a06a43f1c4ad09211f5e40e8ad512711f3e3e78b428fa72d0c0a2847c8f8b1f14221849b169d1f3e0a2847308f91f2623184430c751f165a0881d0c660af2139c25504e6092228ec6510b3a2bc43a644bf897e14723dec8db11ae2d423becb410eea1df23ddcad50ba11ee60e687b304411ede32487548ed71f0c3a1c66d0f7912ce09a84b289570c943b5874289272b0c5a284ab0342124a3daca7504651ece33c8677039919ee33d863c8f6304e40e347a394de1b4c361479784fe093a3cac8bb117e05dc29547898cea19cc0e647878a6e08823c1c03109fd1dfe40e851e8efb2d0431a8637103218c40ea477b8c6e060428147799392272c0e6476f93921dba3bbc2590336093a3baca35146e07523b9c58b0ab11dbe40a86688ed318f45c2863a89ff2cec13484fe85530aa432b42ad855a195a21bc9c7086e1d962258b408ec700cc0a3802c8e8f16dc2f84745939a273c0e6474387661d941924741939a1cfe416865e8a3f265449c43378896147a0ffc99b03fe1f3419b4737967602bc5b680a88e6701e432c47299e1a3c72174cf011dbe0ba2356cebf1d99158e2b18eb08d533a6c75846a59d363ab234ace771d191a4e15b8e608d233934730456f9c9a399a2b6c56f0ad91a3e6d78dc48d1b36bc6e5468b85aa3662344cd851b311a1e6c28d9e846f08dc6bb407380e635422d5cd391aa116260398d4a8ad334e46a545638ac61a9474e456385ca1a5474742e585b21a4c73c42d9856e16ac73142b78ac60adc16c82e51c2d158e2b18e4e856f139415b86911bb91396177868f1b8d0bbe16e868d1b610b7616a868b1b350b5616a86891b0d0b5611b86871af108de10582dd1ac5082e03982d51a9906660ed801305de08da039c2cd041634ea035c1db00e606cc03541978db6065c0cc42ed8f9a07fc4cf8a6715a62c6215dcaf70b110a8e27282ba841f083c66582a30ad23382166c20f059a0bb466644eb8d5213aa23dc47b0d591c9635486ac8e473c9c79c471f9e523cda38ecf271e6d1c6e7838f188e1b3c1c78b47039dae157237eceb71d911bc675c8ec68ddf3adc76346ed9d2a3aa2375ce6d1d051ba67378e828dcf39b474246e59cde3a1236fc2e71cb10a1e6e882868d7b374c14346bb9b4e36ea35ccda51b751ace6d38dbc8d6335fc6c842b5856a35ba171c2b51ad9002e6b6800b1aad083e171820f19510b8e6528cba84eb3e2413a42db9f123e3a126c24d1aa90b4e1268d52856b09340058d5884c30ad469e424d8d620b4c17182db04c2093468346b1856a3502357c2b51a7d09d67c6827487cb3dfc1f244eb9ede13aa356cf6d09d517567b585d48d573da42ea447b9e8a11ea354cf4308f515c67a085708ad73cfc2b845659e7a15922aecee50ab90bae77182ea88733b8421c856b1dd910e621c8ef88d4b3a2c34ace750d27397c2d5c5631c950b9e70e82e685c3386c17042df9c320b7a2b6ce1505b1158e17285ab0ada384c2b18e228adb15b471845ab9c7638fa143cde3050d0b5e6f082d6859f377c167456f9bb60ada172c69105ca15bc6ec85ab1bd115be2b78df68d23370c347cdad0d1b365c345cd830d1335d4343cd5f05bb352416ac20b1a6d0b3666f82a2841715a410582dd05aa33fc66e82cc8417082c695456999920bb66528cb6842b30fc10a42c9987a085213ac2ed04ea0b247cc427584ea3e82176c2ed0ad20b247cb456984ea3e7a23dc47b1eb215a47a7447b88f63d8a2b8c5711eae15a47a6457188f63d822b2c5651eaa15a47a5456588f63d7a2aec55d0ad63bc22aec4391df90bae175856b1ddd0bae21c8efa85d30ba42b58eea85d310e477b42e785ce0ba42b18e2a85d315b471c42e79c76391a170c2e105ce158c71442e78ada38da170ce3b1c890b7e16f82e10ac6389a170c56d1c690b7e71d8e4285b30b6416f85631c490b7e2b68e3285b338ec7204287850e0b642d58df085b315bc6ff42d785d60b5c2d58dee85af15bc6fe42cf85d20b3c2d58dec859f15bc6fd42b785ce0adc2d58dea856f15bc6fc42b5856a0b841308d0305b10ad61058d2e85470a8c16f82d7059e3402151c20b1a59085615b855d0aca0ad410a82a30ae11a167a8846d1ea51a064e7862b0e02187a227c96312be113c187457f895212fc2bf467f84ae043c0f3466980022164417880a8ccf04f42b945cd872a17322bbc395158617322acc1db0af615da28cc6cd0ab1142e0ed807100d50ec628c83b10a1514664bd8382836306c4140814b049d042e5a0840b021511e628c8b448543000415582a08013002423c44878012121a216c0090859099e1408266860b0774182431f863e2d1221ac435168519961228b830491198e3f6800914f226f458f4495892a2d12068c0d101a90d364e9834c813307ac04c4661892a2d12247c48f1689125e24b8b44800f001c3fe465f8002202a0fcc1f9150919764ff8b408cb7001442544ed83fe13b232cc0ab167516d60f585b48caf000415045678006159a1eac3d5168103f60ee80fc876f07dc1db465583ea19a2320c1db00d502be0578b3a814f029c59d40a981522cea056c0ad167500b60eb802c87bb0f745a043d987b22d021ebc3d716810f6e1ed8b40825b))) (q (q (ReplayFast.packedGroup 6 0x9cc4db826b13fa105c5a182450ce2092445a82730a9e0e4a20bc4c5123a0c3c179894100fa205c2e781d503e2164c20b89ba93fb0e5c4d08b4114c220743fa89fc937b2b944de44c5898a2d0a4ebc8cf04b922862ce8758898b1b442a186c90d860c0c329846d0c76101c22189b1098a2d3a1c9c6cd0606275a032cb430016244445a8273136e09ac1bf8397072a0e3c1cc88a1134227f412c8b43116a26dc12282490ce201941408b3d0a9e13443d189d706b60c3c50381170242164c55f89570b6a17ec1c94a0786b6045c1794a0589961262035c08500d5280e366862d05262ed435049ff897e142c03881ef03c90e4e2fc839293af101c1408b3d0a9e2d0c4eb89ff14f61314500863a93ff275c4748a7b13fd28062218b4e93ff194c1ff49fd968215dc5308ac3103a0c3c366862f0c32054412c89fe916b09fc45a4911936e2d0c13589fd06fe0eac1cb8b3d0b3a2444429846904ba18ea4fec26b001627f41bf8ae9136e0e5c450888b0c8a1b3412c89ff853219c412249fd84b21992090c107024217ba4fdc6cd03a922464a8889112b6044c0ea49f595d227ce2ce895093e301ec4bc4117822e03fc2f749eb9e3e3cba4f2cda90eda36aa4ecc4b709d9083e65a820e93af05042a78b3d05022ba44bd49d58c0602a24e2c53b014d270e19288409383394473249bf9e56295479640278cb2009c053418f9ab6063c6ae49bd861e136419d882b0b2607524ddc9a1072a0e641c7830f05e615dc03e8b410b9e101c0f689b187f62e741ff49a392ca164c4ab499b9e1e3c7a4cbc77103a90ae640f8b330571089603b82250b9d24464db83ab12222cf2486c2330ca224324c9cd5b0dc635724c3cd811b11260632286c702b21d5a4bdc6450eaa05643634979821e07824bbc4a9093125d66d487711b5513ee75d84fb1d7925c608980ff127925b63a981490e9925ae4a0811b127125a6408865e92b309dc14484068017002c4ac837f072e2d0c1be89b707562cf42ce885308d2097431d4959801609ac1be89b707562cf40cd8910929f22c453789358b42256a488c91515d21674447400b80160e5c1bf400b801624d4488494d84ee091a4a4c1a5034e071a041c083013124d64db837c922322841bf4861917e2f8c460467d8a8a22fa12ec53914d22102005c19b126a351c1358eff1d122ba433e894f15d23dec6ca8b430d0a3cec49885a71c9239747558d731d96370448887fb128a19142cd8d8100161d5412e81a90d6205543b6815d1eca33f46d4837d06fe0b4c35c89b7072a35a41438e991afa16bc561892d1b1a2d0478586df1b421bac6db843b1b9a1bbc16b870305c21c3472a8e691cfe3a4c7518eb31d863b4c1758f051e26218441a8a7509a228bc2a689488cfb09ac5748935129e2ba47bd8d951a8e2d0c49885a71c9239747558eff1ae63b2c7448dc112221fec4a286450b363604005875504ba06a435881550eda05647b2862319fa36a414c837f05a61ae41ca8d69050e3a646be85af125a363436f8da10dd636dc21d8dcd0dde0b5c38182e11caa39a473f8e931d463acc7618ed305d63c1438d89490a9a19f44a6494f86fa26dc445494d87e61b024a4cb430d0a3cec193874516823c2c7898860926b066c5a1826b15d205144a48935167a0a142144949922a2cf41428428928b356c36d8d5c90c33c6c1fa871d1e463ccc43049358b3a26d41a88957078e1d4a498cedb13423b72496ce0f103e384242ac59512ae04943a94407880e2152493c95b0226254248ec39513421fca48dc26304aa2d3a48bc6210c3d2446488834e922b2ba42ce8575122305243a9490d81861b1a46bc75b11ad24260ea8557102e22065da888091db153c59e48eb8a4a24f2474c6cd0d921b0433883f28f6f1d743db48e78afa0732078c161033e2d42075ccdb19b203ac07881d291cb187c0e648db91b62cf2471c1d5061e209c4ae48db850a033a46bc76116a1234675188c39d663b0a45ac145048522864d08842912f11a431d42c7858e195a44ac0cb016e17ba448c82712b60614462488b9116223e1878956877f0a041df488d864a075441388c491172f042ca880690ef0e541bf4875903221fa135c26b072e0dfa135cb45035212442548b41103a21c43f28b45035209643328245168605340a5867104d521ce34c80e50d3d21c6530832284d72d1424884a91682298440e84bf04d62bd4438859f0a16071c1bf8001134217442e6887b01ea0c3c29b86cd039a192c14c487190e626dc5f1838312aa26844b0896510e2220a439c957061e1b34322829890e32244449852a90d32f1c34d48658b3a2cf2431c3ab06f92186392856b07ca1aac16d842f04e9103e20781d290ab10145a74853819203bc2f745c9862e0df215dc2bb0b91212e3af81d490930a0459e48478cd619bc0e648459b1236723b4c7691685210e467808701120fb42a388bf14f618ec5348554908321f45ee887e907f15f42f8483d968611ac3e9483b8a6e1a7241cc54f09a10eb659e859d12ae0d441d685f2906716044a14821817a1962407c5370399202e41381d490131d7c2ca8752900b2cf44da8804900f0c3c0ea882712b5201659e859d0a9e17b2401c3950705200628181570c691ffe0aa86188ffb14e443e80f30d3514d629a82208ff719143ae87548ff305740a887548fef) (ReplayFast.packedGroup 6 0x10e456042eb9daa0baa137c26f167518c60448630963709644a482488c6f18dc5a0427f84fe2d023cbc259028a1e5a53dca7b0c7520be426882e94d729ac5a1426b84d62d12556caad168912ce2598b428e83242c3a0443f88da10fa47ccb3b072a0ca20ccc00d0331106629b8b1a88273cac796841308311bee37d86270ce6187a3b7c8f90edd0cde19b8b42853f01f414f45ab8ada16aa5c2cb3b01b60ca2399c73316752d5637b8b54970726dc4d4838296fb2b2430a4b7995d218525bac3c515592dce5618b4496e31d143114b6f96862db6225863c96d73b4c1754b698a9e1afa318c63116812d9e47a85990675096e12d8251169d2d963ec879496c3192c5b04b6391e62ba44ab465d91e62d12318c7750c6219725b0c62b0c3d2d7e36886c496bb03b406086c88c7f18fc48b4b5b836a28125acc1a916af09640f24b558afa2c8a5a9c3ab07112d3659e80d316ce03525a5c6850e1900d659e80d316d2117a015c02b006a07925a4cb3b00ee160a5a3cec1008f2b047678438808b011402681e4807f00fc02381e493f71b444fd47078e121c1c0e64b3f82b60752041c01f003a005c28080828d5b39c45d28e7285d31ab417444f190ae13c259ccb3d135e17b259bc5950ee22cd63a98bcb0ea12cce205811913612cc659e828101a502b60568b3a965f1434020c1e10082079a596cd950b662cae6ce8db2859b2cec65a82cc81070bfc0414501843214023c1cb3b072a1e0c59d4b29968218bc2814b278d9a19143634b258be625b41d6434f8b361c441a74b23920e166c2f84b21829a00340198b1c963f2d0425e82b106a928062248a008b5336e42d48d951b3911e65728478963b00b40e349e593ca25d40ea441988322d3a58dc66f0a610f1e4b68753078e2552568c32715a10d964b3836496332af47894b1780f6142258ac5c30b8207320bbc17707d9147e03d807d0a3d2c4e2cf89509623044430c4b0f93522542585c70b160b2ba455b4aff8fb61d3257bcaf716812bf602480d095f72d0456189c715ed25c64b8855880fb01f459d4af99472000c0e94af78cba2f2431a44df932a137a579c10903c12bae2cf836a829305243624adf9062197a56ec26903c12b6613781e095af0a2c3aa4ad3938e2b465728ab6959f170c1b44acd8b4e39ea565c8830fea06140ea404f83c2013c0f244f58a9e13d208ac0df01c22d3a080c101022a03f2498c7df0ed5168e5a0844b0b450f7e5a28ae707bd0b3610782cd14663312381c4a914091abe17888768ceb16ec33a854b0f0d13ae53788cd10c10b2616484ea8d0b24c438142e99dfe24c417445658592159221cc931087115b634286ae856f24b42b642158d0a24b410a82b71ccd0b7e49682de85df1a1410a82ef1b950b8649682e08dbf24b436f42d38d0a0b4a130c68504c101ce10a868500e50936342824c85b31a14496821505b11a4e10a8685125a1a4a345c685042a1a2a16ec685042a0b72172c2150d0a24b41728e8c8b130854342858889cb1a1410a84e4958f085434282ef1b8908de3428215046d082e342821504150b3634282150599083e3428215041d0b56342821505aa367a358c2b50d61158e342892d042a158a392c2c90e4911ee164847a8ae30b242b8456b859215aa38dceff0e351c3677f870c85d724c4175455d92623b642ae4ac19dfe3c0a55eceff1e092ad659d838f0cb10a462678467075e0a4420a411f823e03f2559cb4103a6143415883d69563052c0a681c6815b02b45b18658905f20bc4b4493d92762f7449e4aaf91fe24040e64aad95ce09ae561826a95571a845e4869a95532d0c239814708f92a866d4822f1b552a665a2870b15d2186a54bcae9150b16544aa466584b21992541cae70ca21d52540c1110c6607a231bc9c70eea18da411c1d51046119213fc745148a0732125c14504fe092a53fc81b03a929f67958a391e5929de140824894e30854342820b0c121382535c455027a18f2534c9a91321298e03d807d1271297659d80a916d602b229ec53d0a66088252bc077043607a24f8c4bd13e1294e1908e651c923942528c4a90352078a526c74f17aa1d32525c84d10a20732523c2590cc929165a08ac3102a140a171c9b71352116215ac68505c6291c6a3818f148a0ad2523c2d30569063e0c78d348d0b33ec0888cfc85931a145a14215842a14ec1644a4584c20932521c5b90b2e17c2520c13d08d2110251dc46907f128e652a8a5303a9209659d87831291203640688250cbd28ce66d80e319b128b61ca8388945703dc04a81cc944b16e42de81cc82ff119430c417582fe05d44ad4177830a05dc4ad4a1f806200b2061c0c301da17ba2f9c5f3018217b2508c835145d282e0a282850851281e531837a93fb2984319839c86f70dec5a049bb858a195a48ec1490d8117ee24d84988bf317ec2fc8b5091d7045c475491184be04f41234909968604f4440c44d0c7921d636686450d912066192887503a9131636684178c8a0a621e5c32512110e4e19281d51032220a135c9c70c45002e005837c80cb2204441400b84b201941bf839907520e945a1800b122209cc13582450492052c0a6839315922b0c4ff8b41097e071c5a184690c76110c5a7821d03ce0f2c162865687272d0c00582450ce20924032837f13420e541d58b3d07320ea41d28911116a)) (q (ReplayFast.packedGroup 6 0x1d8e025876284fb09f41464c0f806600b21d1c26d0746303a42bc2590c2100d617f80348df714fc42b46958c9a1bea349c77303990c8634982d90d2a0c8472442e585ca2d0264dc7f1177a1fca64cc39909d9325e24f8660992b1a4434a46f58dea1bdc0e64c9392ca24f2648cbcb0d85323e3f0861c991b164c2f74c8b821203f2644c28104851ef673887bd1ce5187e325861e87b30f645a04c87936e222a5fbc9b517ed32164db89ad06f9320e41584d89903207449b4a8592ca2a12628cd4718a131fe0d5870b048a095a1c6c3a7071a0e02628c58918a131f6477888a8e7f205439f45998b32254a63dc1ad01d92b4e4798ad298a3182427049b99372187248ec81d12711b8e5a0881b18a11b6e36d86e303a905260ac8148823f041408f47e3902a1d022fdcda9045e36aa076c10501f9039607286c28183030407686c2825b2d1419987e28233046409644c382b22472021c4c30bf500be017804298f31a4c34a404593520112630c8370cad317e46981d4929b094c4a64a71906a29c262ec277169d29c64da859d15e2254a355c6ab085d126e5a2849b09861982496cc5d194629c234acc5f0d29085662e8ca3125a0852177cca318ba0bba376cc5f0dd910ee62f843a80e7328c039469399463174349468b9946317434542dd9946317416e458999461622272cca318ba1392563cca318ba2b1a11bcca318ba08da105cca30415083e651820e89c3317427042d598ba328c16a46b198ba1ac215acc5d056a35fc6c9456398be3174651892d0ac50f9663083e4885f31842174c7798be3a4263acc5d1af931ce62e8d7a98e3317c7494b93864a2182021c0430059125e5a2849717261242637c3ab06f9212e3ae884a85cb043c25483d485b3317462f8ca305b21a5435682e498db087c6ca4a39883607ac51c4129825204dc2814c6b9b6a36043444b8f8c562e3a634c227169d1a3634682ce98cf042420e4c65903a30ea631c5490d912df65a288fb16f91ab63568e5c98c33de457a8f7a98bf3a1c47b8e888b53368c2d4422f845e08ac0e94c5d9ae206ac6b94c5b968611543b44b7b872e0dfa1ecc3dd16f60f6262cc5010b9d315e20c83e098ab2c647914c5390b2216c0e6431d863a2502628cb41146a18d23d8c13f0f611a3e34782b6989f15344604c4d968228d457b4c4b850204f412f824e9893061c26c4c4787560e02622cca3167a331c519820a98870d041be42cd99460b32620cac11cd130fe1ca8382987b0e041be89a1121e250261dc995128130e603e807b12751e2e137878b048930de0a18147062130d61d2838f070130ce09f8139062114763f3851c9863154406a4c2f9682074c1588354985b0b3c6d98dc8859f24b416742b7925a0ada16bc92d05ad1af649686bc850f24b414342d9925a0b62349c92d0d250b9649682e498572b2449c46c182a21b02614c04b0059309e4d787948d03192c3404b05920a2c12612cb45159223cc3114c2388e61202610cb45161a241430d4c1f9682043420583da930f36dc2d485b3130d2b5e123847715ad3076001850c98372d143858b0915c6185260cc3250aae14e4420411b8236249448f8aca883b12f40f0441b883610740e94b5f8a8e2d7a60bcb4308aa04f431e4c1593022f044bd4c13904e25842514c118a9e1f7c0a048dd9ce223747394af9883a2be259fc873167e1a7a402c8050fce2cf2607c4a509d9303649489250c31302e42d854d11750f9e1f38f1a981300540088310980f259407f895695a72b0c5694c059686225c5c084d498070a2c1a74c018d422ed65da869e97ff022c04787f097fb1b4414c4bf79346201a5f9c7c10f8e2d42444c5470da21b0a295c8890a552fc600281d492632c3437f893095f3106c57c4bef80ee02c25f6c6d1061d1c36386856897d30c3c5cd8595067517b62cc85ec810701dc0414bd38d9a1a7210ec06900de19ac314864b17a5085e10e8217169d163e2c785588e031c0438281cc97cf0a2c12446558c5a1d74366865497cb0a2c3ec834697c32cec12c8bdd9676036c5a4464f8c9e187a5eccb45121e186a5eac81712de24fa496cdd704de3752126c92d049a2e246a7424d849a35a25c4cd5b1aba2e246a34bd38e8a23925e7c33310ed2f365a08633103a18645fb85029793095c09e8610833b17f430181d4826703ec09981cc823f067408f4bc58b3a2c925dfc28b0fb610a25dcc82d0a9607325d9c59d0be52ec61c48399071e2d3a5d7cb45138e1c6a5d6c2c10cad215e42b8534975716dc2dd81cc92a725445f589528133262c1bf4045936e0df2015c03f008a00ac04c4ba9828a093a5d3c25f08ef11dc1234a7f8a9e29fa1a1c90b0685011e0238ba58b5e3b025d1c6cd0c5e1a7a5d0c9ad173f26dc1c04b9d80f607825cdc30f03aa20ac4ad4b9784b2091253fc7e704651dd65a08ac30eea18dc57d862f14fd1aee47d86ba972b36a41158daa972312ec27646bb95861c6a359c6bb0d6636a46d58da1172a36525c7cb41158a140a5c6c99511f6264255ec2590352093a3e2c1b514ed1c6e5a2861317b2185a386ccc51946083a031c0630f891a16342871a8abb157438d42df8aba1c32167c2cf05bd0b4e1698d68925b09346b5471b957a1c6a21ccabd1e290b9e21c8ebf1da10b86170892d05ce396a5c5c2e11cad2b061708e548873) (ReplayFast.packedGroup 6 0x2b0c6998acb0a6e1d145944d5f97e61a825ebc96317ad35665788a849aaf281c31d4c83861e320c0ea4bcd95aa2f326aac70715fd0dbe530863306dd2f365a08a6117991bfe5a286ff1592184a015c5010056074a6a9cae50a4132665a28ac3193135465a08a610c52273c1b74b79968a1c2c5bc4625933e18925ebc95f061e14e45eb42b99aa22d02151c2a3057111e65a288f308f13546317861902b61a8a312cb03157e1892592c9b707562c925aac5c116a927ae78d83f513d533b6503863a828f1fcc1878cec8287051c0a14ad98f862b62114c22d0452074a1dbc0e1076d15ae79d856a9a9b12fc57b4bd789e61a6a285c74f17ae1d420d7c1af0a150b2e03b80ae85470a8c1654d499a922d026a5c89501861a726a4c62f1a8a1862015c077005514f629e81cc9a8b05440ae874e8c572b543154b2b9656329a1d1c45107452fee3ed842a960b20dc4a84aa994ca18ea48bc70b0e8a2c1210cc21917f5190e321891688e711cc554814308f9350e1d5837c8287050c0e34bfb821a078a46ec145050a2af2469c9d1105d184e30a8bfb0c251b9e72e86eb0dce39c473988dd1cd2234c56089e51a8336cc16b4bf18eda2fc41174503824e140a67dcac119f534fe2ce8752975325245d4446d88da2d0a622cb3b196a311269ec25f0ae606ac56b4d3b9cfe1bb269cc68f0b660ada69bc2b70d1616cc34742e5903a0b92699c81d10f5221640e8884992b39742d38c94832f25d455081969a630e5c1bf4d2f871e0e9c1c14d2d871e101a695c4a903521242694c59d12ad1b8618786e10b41349e145842896731c2c31149ab93562bbc3f4861c91db23b459c4cab9ca232aa64cc7450e3512e625c8c989a4b255c5f1895491830c944604d238a9a0c9a690c7d90de6336a291cb3d0a9e26d468c88050a462eaa41cc9b51071347e56a8c929a3b16cc3464d1b8a9e141a68cc7df0cee1ecc5d585ec8d8318640ad86c0992716046494d178a4a045c49e4d1592d62b2c4a0457b92ca15ec49e44c389861d52689cec105d5344609e8ba691a32e2c73442979cfe234213dc27b052d23062a388c099b719143ae8cda906725944194d0f864a22342a388609a1b04f45ea48e58f66239264bc4a5192d2f065e08756827304e40764d0b8c8a1d52684ca0708aa113431a850302ae2b2a08fc139023d18ae0e687790c56140a683c1bb04be093a119c7b3039a15343ec82329a0b170c2e08b150ef2205456f4d038b7e2f7459e472d8de6212c39642db897e2b0c248427585b609d2177cb0d10b621641774b05961a2b0c58240c18182075266dc75717821fea36cccdb033a336236bc6d70db22d42680cbe3150907a60f4864099ff0fc42474cfd841e15a267dce6919f339fc6394cf78622161267aca25100933ce256807b03c9325e24f8114965b130464b47bb815e02a439b807d0f751a1e6c08d890d0e2cb2678ceb51d8502de43080b7108133be2e08ce2856f360416e868f18da0ada61dc995187633b65de893e98d3130424f84948abf36a46d5855f18d1065e0cb8d5a99d73cac57c8f2c8db7356c36d8d5c99d3150c3614c7183aa0c3c2da4bd583522e5a590c99d17a90876040870f04391af6008800f16410b8635e82e0850f0a1c17046df8d7a1b7a1f2c2870dbd0b6e1f282da8ddb31c43764c7598e23a92639cc711d450b4e1698c74849b093463a42d79b9e0b5a625cd6718e52ad655a8b3a987b116461e494f94f222dc4a74309940e0c22055c26f01551cfe478873e984706d46254bff81222ffa44bc897168510ce22a8a07089a10cc1f449318b7e24c258fcc23168518c604686308d771aec5a24a43803e006c58f479783361e5a47ec8fd14851e2e0d5878a8c7f19ac31f467590a219d214ec837053904ce052813299cf0e543dd4c3f866630fa672c54d0465338e4ca8a6884fb2cf408a827d169d0f3e384859b0fb20f3a57ecb3d01ba2bf2660c53f0a6903ae66d8cd9198203aa55ac231044e045455a4ce186660e541bf4aff8b3a2bfa647c4a909210afe7618eab1d65036615f8656810b021406c4ac78fb617ca41fc59b107d0ade56382b6884b10947954aed95da323a66fcdb30d1933767558eae85df0f8456942cf85de0b3a66bc1b50502093a66ac39505e20dfa4dcc8cf0a8e231a4bcc4a912f11fb63f689b899a713843434c0b9352302a668c44f0605333e0ce8a5c999b2bc42ce87e70ca22932468cc7111a22daa63bce7d18ed332e2d98db296ef2d041ee8b7707ad33262a3856699872b245a24cc1800a067265fc4391e45094e129824e98bf39c473988dd18bd2b365668c76997b39942c64cbb84ee25241274ab5956a2d3a596cb2d043e36ca65ccdcd05ad32de795841b1e590f9e1f383d8996735946394c31932627920cbc1971ab9290e2be8a428b1b39ec63b45598b3e30c20f7c58d0ab106b60d681af038d07a60f781e894871bdc5214425884a3cb2658c4e11b1532be3ef8b688bab1384344442f8baa10ba185c30b1c9132b67298e64995739947578c6b9cf631dc74f491d958624722fdc5fb000a2792596cd8b1b2a2cb46ce8c6a99533abc5a34ca79b920b3a272c4e11b163672213c4e5056d1096212842703a53296187888d03aa0c945f18ca3902e196a650c7d90989327e40e8ac312d528e67958a391e593276366862f0d39)))) (q (q (q (ReplayFast.packedGroup 6 0x1f64123411f940e11b421e410b861e209c4778668815b06c435740798a0a2d143d7893b00f236bc4878877167501e609e88c7168229042d88505168a047c27f87a50f361eac59d839504e205e459d83951682113408588e1003e0ac46178079096202b45ce85de82f32ba459e85230a9e26d42ce8001105a242c361895d0ea6162c0618179109524ee2828b4515d213fc3d287af0b7e24146108b3d16762de425f89f116ee007c1ca88e0823f047c2df8bc91679047e59d8783023e1aba404c031143e02ec39b45058a0a170c59d8bce8a0b14142e08b3b179d141640485050f4a1eac59d893b039a20b44098a4b0cbe1d041a087e49277187c5b08111095920265a0844d027a18f2282cb3b1012308c0da84cb167a10c42dd85b70e8a2d0419985049013301446387a50f361eac09e893b027a20241f9493b968216c460a8bcf1682129c27f844d127607ac09e85b11352213c687480984be231c3d2879b0f562f3c17185c10b86213c3a281a9182a343c043843115ea202459b8cf292d301ec6d144ff967600dc1ca84fe901325ec404888c9277042c5bb48c7827a1332281c1310a05209618880448b172cec412858a8f9f284c78d467d919e19f231bc9951a65029e49d807d014d1506299854104410c665258968862f18dc0ea42a386320c5c06742438356090a052c0a5131e1062052c90513520a8c42d89910142029453a89a9106a231c45d88cf11921f3c28c8b2903a90a8e4bf8418853b1534268405580aa0a8c14e4d018b2a259457488f31a022d8a5bbcb4103a614345bb4d5b8f121a62172c81f05c913764a08d8309b9347661b84cc991f0ccc6c84b998a9e29d41a249f19682113408548e196760bfc47081d28b1709a44f845798af2162c2f8440b9682307c5cc840a880f323c5a2412588ce101a089c12502261d3a33fc4a9035219fa2bfc4a90afe2d125c3c9b7062e0dca424c5510a9e212406742d385a6356c12682611a6a2e1c6ae41e9872e35fa0d9c1b303d134162788d9699df3474167451180d21442665c8ef1a0932ee47a8cee84a3094465d4703875626dc41a8372834306843814237846e332a2fac0690be9357e0a18d5e9a3308dc6b048c181122302239c4731685221e68c8b3c8a57221c2954ce3909e0df21c1c9a907051d9e0dc87668f8f05443e3440b88162d02634c8ef19c52cb65968b4497f72fec59e483f91ea20fa5f8cb2d16892bb65398aec88b731a45a24431968a10c4247445788b62d12138c27108ad2f065e087548bcf0a2c2f3462594ce18923b8c77117e1234e47f88d29bab0e6c1d84dd38a76029a5c0cb4308fa2e0431d4a95835612fc54a84908efb2d044e38ac50ef914be57a852e9b9f373c5a24dd1889618ea6e7c3c507bd0bae17585af1d812a760d58af5153a123a6e6cb5d03a929de53b8b449b9705d40ea49f395e227ca5d2cba505d537264fd82989b8f2ac423e4dc5822204141ce46138c262d126e1cae512b536fe59d8027043110062008b7f07f92e462298b90870726dc1c14b7785622dda31bc62f0c6d146e59e85490b76146a03ccb4100f214341ec4dbd851624425d6c2ad15611cce06d8732854b0a945d64ba984b22ea26ddc861012621026d7cdaf168930865a28c21120a2fe45bc4db98cda2e8a6d9cb410c662b143bd4db1968a2c344828daf96f22fe454c4dad8e8a2d1259ccac50c452ca64d48ae5106a241449342a1968a2b9c59c4185858a0a820bcc179030a22f21bacb2906ea18d2532c62906090dee532837a9b4f281c31e4da58ce218f25cec46108ce0452256c259095a06a45ce4da3835212b40274d9f95ea2ba42474999933200e26b9cd7303a5366e5a081d3055e0d5201ccb3b007203740544d619996329a472c99516822b0c5308c65193e3582334c9a909450e164d4838486d3170c2e08327039a0da433448e180f202b23f0c7d10fc2168218ec5a10639144632688e4821f2d04087851088af0e8422b48df909e306213cc8e111be09e26cccd891b46261a6cbc1cd144a1e1a08cc1d30a020462665c2cd0ada353c6598d8b05aa332c1674135968604d4226863c9b2719b45014d91872a2d4a6c3cb45095212426c2c7db1229285e50b8f1a9b0703fc089893c9aff26841ca8d149afb292c39f4d1d85ba34726bdc9b50b26257256ec07115b9357e0e38c289a532cf46638a330b111d9e3b384aa992b392464a4bb587ee19b46948bf3176934a633683f71abd0e6e1cd8b3a98db26b469445e78b3e179c0674a778e16186a4ecc1a70cc91a360d5866488af115c4ec468784b2066c53b44e1996a2cec59e8cc714660ada167c2cd0ada353c659856909c21a1c6c082dd059e31b43464a41889a29026bccab110ad35de29c8aaa81d72e54075488f92da223a5e6cbcd1681238646b88e104f135d65308d329ae7143416184008817043420583d69ae301c40574ce3909e338a6a9c6750399086610c802a8973112413684b895bb043c56e464f968a0c9c6a945f5864e193a264c3a9099217d26a1c3111a8531365a0881b1899359e79689db1acd35be21d86ee9adb0e5c1888b529ad717cc1d647c782ba2f043fc46258f8e189234fc7c30c661a7a293cb410c5e28dc293472d8b021cb26b4c9fb0d95359e7968a3913c221ca6b2c6d10d3904ee09d869c9ac72b243f94d61903a) (ReplayFast.packedGroup 6 0x73404a8841064a360c0838103157606441d941b992a2249c07c8a4b1372201a0c8c7d1037102ce3b4866d01e6108c46988f3016606444db89a513661894572860d03f2234c033823283f3073407b80f91a4a25941b481f913f60fdc40b89611576250a0fcc8cd14b607e451e8c1889af34041924191906a2b944a880f90f1220f40c8863a88470a8c05980f311e61da431d867b03210da64b087e10a4d0a8e4db898505dd064641a8ae51b86254449389610b3e03e4293828b17861e4c3cc82a3117602840e6832715a2248c56f40b381e623cc0ad80b315ca292c31287690cf603e42118d25136622944b289610bd614643c087e114b62f5a0b8c951014203e40e6415b9686039c226815b02e226dc0c84171906a2b94479895101f2056c07980e716860ce4525817085df0e5c1c0419186fa30cc31e417182e21fac2e48b8082e320d44a880f914ea113445d80a1039a00043d8863c82b703cc58a881106d103ce079883c8193032444840f395ca274c38980e701e6176c040806f1c1e29d43d985110c9a2cf40888a11081a27dc0ab83d7103e10445af815b179e323c1718b291c19056e41a88f30c4a0c3c2328955136e26cc4d2860d09c6135c49f40f39686274c073883515ca2a345818b09161a1ea43cc878d15462f3c0798aa3161a2c2458189d30e2607743b4844d140e190c5eb84d91b86255459e89b70b3e2d343058381013e0c4461b8c2881e729d4326834514221b1c2a3815b0322119422789b712aa0e041cd84dc81cf2d041778aa514ca20d457282ef15461dd44a880f9124e370c38a8b0d0f1a1e643d48b0916062a345a089c706721b8c0b8839706fe302453a8a2b0e7e20544008635104628c455b80e70a5603cc62d8aaa956f151c45e847319a105c65a08171103a292c0e68801012a270a515cbab039a2cf405980a11bea22ea3bac71505de2c345518a8d168226dc61f838107360e5c0b8881d0ba228ac1f4471594c22d022e4cc330b91149e53a8889052a0752177cb4114c22d045a18ae515a61c5438987930f3e0bbc5a08ac311e6271c41a8527156e207452581e9064618d43ba830f08ca360c1998382956f23cc41a839707020dfc4db8dc3061e29d468e888885df0bbc66545db897e2ada19cc5db067e0df44db83390b3e06ba2edc8f315ca1d9c2cf833f035d17662ed85d91175383e5e185b717561ecc5cc4c81864a0192119ca750465133e46981cc882b133c20a4501803e005c12c850100ee066c2e7414f828a053c2fb4ac7967a2eac5634bdf95aa320226dc8f109b52c465a288f315d2115a1eac69b0222281c1ea482f8116021c3ec8651162100ee29d803b0d311df62ce89ad12a118c65a08ac5138e1df40ea8bdf0c6105c64e4873f02e220ba064c0c9117538364278d0e9c17200468a40b7919e02da6c1cd831a49107603d841c9c13243c5a2429b80260034178829a9b8f0734313861e98ef371c5a14aad968a1be44798aac8d23163463b86ad0d21381e1cb8b529c0b2d0c0a684d49c070b1455841c58fce192c2ba41c380022ac20dfcb3d135a10aa0dcc1c5038606fc0dc86cf17e6001a1d8c39b07612c4e58986409033206434e4e01849a0b342b64dff864e2d12289c07b0a2537f657483c50c3537ee4448bcb16bd356e036806714c214dc6ad4df984de1f0c1244df787560ccc1c4403781ba00dc05844e78a9e1f9c2734d3f95d234fa5d4c285175137d61cb8c469be71c543a34bef81b62fba6f8c13d08ed37be6a386091bd536866cc8cb8930f261c6d08ded90ae36526bdc15b02a21b1205ac097016a1a726aac9651af531461cd837e84a709dc129491388c2119c5a74579922615e25c7cc510d112c3e1ac835703c129fe32987d90d7d232e5c78b408ecf20d458742c38586102420046e989521982372c6e50dd21ab473444f589ea2cf2101c64b1aa907f60fe8203019d17de53a8a7e8ad30b342b444e78b3a26d42fb44ab919a232c3b384e7095537ae6a78cb29bd311b45fd47438fb21d0a053c9411342029a58bc07d162d2ade57288f3156d379e09e8c7e9bcb11b4235866d0d8534b61cc8d2c9bc7066c12c82489bc311b45b44ddf91de25026eec9a9105a25426edc7e70b3a29026dbcda11b6d37665248a4f16a10e76313839c8cab191432a4cbd9cba169c65e4d699352222a215cb3d0fce10aa588c66d1ad118e65a0811116222fe431c40c9819223126ebcb4308d211f26d1c59d135a0d426cbc1d5109616543ac47db8fb616744b64d7f897e3582450c7db114133de67b8b448d4718cc3514bd998122f62153c70b15fd036615380d89ac32bd4574866096db2db45a14d5d94c21862610c7c313f9030660880c097f719c423e4bd18512045230fc8470c3d2e463198d5a90332f4434b440588c2101420045fd87422e420d6c5fd0c062062020c109002a06b4254804096ef2cf44da8bfa92e725ac4a0897303a92d863aa81070e992a765a1813d0b61291e59e854f0a4929063ab8a9d0e9d284e1ca89c493e325245cb49918a6e35d24aecb43089618ea49dc6d10a7e1b12470c08b010e27ec29c869a8f37150c368830289930a0c23784c88a3b06ac0da851c8b1716544b2895c8a0b2cf42a789b50fce16742f744ff8352291a276c07d155e17c2138c1bb0931098e13184ec8363209c4a941798516)) (q (ReplayFast.packedGroup 6 0xd0a1eec4b107b919ee468867a8fa339443e848819962334a2f4ccc70bd233123e8c60b0fa11bfe5a28aaf0dfd183e193860e8acb22045a1442f885e3cec2b2463181120234048863089eb213427a461d93661872507cb410a1a0f622d6c6d10b5919ee67c8a530cf527de53686c6843f087c61649f394f61bd2263c8ef0fe5130626384c1169d272e5308ba313f635dc0ea42c388d20b0a165cb3b01b60b2a4e4c0d115d603524a1cc1f185d24fe3cd8c829263160c05780b30a7634ca496c15b1b0236622face510be901462a88050910727ec0ea853910310ec66ae8b4084e301f4059413f889a04fc31e41af8cda32820cccb3b121620b40d7884d000201fc138890b105a2cec19981bd167a28b45e7819911f202f455e427190220c64548827104b2220c496883c84e3340419283ed04e22ac419f83b100c924be3e18d92925b05e4262866d17a9220e3388907028a13146508be684e326dc192860d1106250408f83b3061d06f64da89f4835f00045b68ab1035e2cea0ccc4a700022ac40a6890704e2066457a859f09ad06be19f8013001a0c4c0de8d9f09ae167c0d74907837a2ac2481c39b070123064da89f2831306244aa456f9ca615ba45dc28b049122460438c0705e5204e260849f09311d0653a8c4e89eb204c3a042d5967a153c16a84f4907f11a431d4823968a242c54c47e18c1233f42ea47d199f219ec3568e648f672cf41d58afc8f6324bc74c479992622cf23c4c4691ba11e06500863a8ef32cec12c8d708d0319dc34047759156226444142cd859a32cc6258b890ad11c4e2ce87128ecf01ec509474799a630b42f58743843e1bb2399ccb3031e083a38ac5d5031e16aa370c2c51475120e5078a150d8d0fc6234840084b7237c1e585791bf5014602886be83f3258c36b86e0829f29840fc409384b6166c0a78b43144e28843bc809308d2302a049cb81107a1de45548bfb029e096c5148a2112761654049810b03a9024e64e80930a31053e4e38b4304b6166c3bc81d7168a28842a683f1029e052c59e83110e060df21f8c9c7168a11f41f8883d0352271c5a2825b1452272c51089c9091e12542cd87790466120c2a6828b076917962f289fa8e2726d44a9425b938e096c5138a2316862d1423e814d02960c4402289528def15a42ea41f98a6e07e2218c81d132a220a132c9070ecd096e4e38b450dee33fc1a0825b144e288c4a889b704ca2cec3064265938e0fc42188661097e2d1467f8341103a24e403e8b4308d220e459e846708c22cec59684a5192e29841f4853b14ba02bc1c7826512251bde4e381a916891bd64d48e0c84b7271c5a281a9168611ac12d866d138e2d1467f8341144e288c4aa896512c21f64293425b938e2d1467f8b4308ce118412d89c7168a33fc1a08a230ecd096e19f833d14e22ac459e8245071a116c12d46ed9b2a1752374c7d90e991b966be81cc8dc732c4595420f841e32cc6258b8919f91b2e0b88dee8d131824658417d8d6205f2039c17100e519ee7408c728ce73a0463a46439d021bb231acb8b0dc9182e5c58e6a8bfb2b0437245f5958239aa16bcdb505ad17ae6da8ca685a70b4c6c645db85a6363a15ac2d3056909361268d8c8bb309346c745c9849a0ad22d5c92d0d11163e4968d8a859b0b342d5456d859a15b2107c20f0b5515e6503846d0c7513b603384ec8a2337f45a245078dea371a18cc081063108de11b8cee89e7213c65d411d823a29fa26bc9031bb912362dc857888e711ac6f044718dd22d12211c7331675042e048810a84db09b42fe43b3810e23021b4c8f50b1d016e2cb87090e8d0106007804080ab016c02a433988da2e1a16ec6f7107d0b5628380c0850f2cf46638a3305a909f64278a6883f31f0c5c8417d8d6605f20dcc25f1be1040e7008dc10206363c1438cb90d0e056a0becda1050d05c6107856c82b736542d98db682871bcc03786730c4e17d2011cb0d0f861bcc3a1834d159e2c343858ae7162a008c4e8861a82070ad46c786b281f320d46e140f3897e12a422b40c98cee0322073c49f0462079a064c7df173102de16e8d388167268432c40a394ea2d7a011c0231675012e603893e804729d40798b4301ce20d419c8ae511e602cc2258a07020607e40b88143163e06e4469804b1686039c059844b15ca0ce441a80f311e6040c0fc8b3d02e2050c58f81b9019226144db862511a626944d98443140e11240ad86530cda108c1be8d5f038e1214246847d07021834011853b013e028c0eb8471071e0fa45a680d1051a0f8413e88170b3e0a2c0fd83c71a4a13cc5eb83690d39012e07c844b167a23cc58f80c9136e18944d289b3140e25941878963064a02dc29c84f31496338c452847d0ace038c239804b02fa108c18840f992aa03e452584d7076511ce0688c0305190da60888ad8819325441b480c88847112c50384d70766338c246810901f90ece4eb8dbb061e073407c895486d303e4525417195ca0ce441a80f311e6040c0fc8b3d0002302458a837d136e05c438141f98b6e26d45d58a4b12a200042ec8472837319b432386cd0fb21b2c2a78b3d16862374081c66d194219b45a180e70166112c503883501e623cc0ad8ae5037226dc4c289b3187e234c31281031496229430680f701f22ffc692896517ae1e042f541038c4a275c187895501f2) (ReplayFast.packedGroup 6 0x15aa532cf111e3d182e729860a8e4b3cec59546fd9e761c92164cf3b05911bc669d86fc8c87190c37e443b88761bf2377cd3b0ddd16a632186f08b1f163c2d449f9996216a2348c6911d4116362c68ea08d1312fc4fc8aa486430c84532443d887a2d0a1eacaab07a9065e34481969aef1bcc6bb4ad995b22d122b8c57116811ede3db8b448c932bc43244d899b122d0a65eccbd168523b64768b3c97672ecc59e47158e2a2e3a143c287167a331c519858e829f01b40a7468980e61a226ddc2e1172136d60be8b90870b314c1c24c4391de310a45bcf2d19d6277c4b548259686112c31e8a7b10491afe45b86be917b151c45e4661897e2b0c3304ab9968a2ae456d86169aa713d46a94385870a0732380c7010c7d2ce65a286f9167136862a4842a989f2d1456486f9189d216642c87e29b3b37ec32a81d49b272d1457486f917f1179636786d30bc901ce0398c5a895f0ecc1e54157836a2bc40d582110b36234c6398327039a055c2574d8f968a2b143a2832a9b1b35f43f84bf9968a2fe430d4d8b8246192c6e64d8988d22e02588cb4515862c426c1cb4515ca271c56188f308ad2fe65fc86148b8b2b0c2e246e1841a082437045719e360fd438e8570914333a418746498de61d7432488a09afb16543af8b349aef2bc432887d91b2d35c627e8b4088c7118c221863a9ac70fd47844cdd99ba2d7a4cbc76d132d1fb658487ec8b5734d46c086f70b56282c66242b79a6a182415b4c03908e300c68e4349869216826afc9230cbd0e46178839107112e2e08481a501f92aa61328dce921726d44858aa8878f2ba41dd83c71715208e0b788229133226443e4d5d85ae30da6a7c84f06f90e2e1d3838a95b30f84327492b91e624ac17180f8941f0734383864b17811b5656c8b44823324145748c6c8043008436a81188e8f2d042258a0e8417360469a82cd1b12082c6c086090e8d34e658683ab08b1349e03e85289a3f06a40964d1d8cda19c421443d587aa300254bc113152d0e2e1c5838899ff0cfc19e8c7699f7052c0a68d4299df22b444d887c942b0fdc50a8b50838b1c3c0e246f79a8e1bda550cd810c12175466f8975154233aa103c20703dd0c66478831899a737ec44547439a821d0c16b48259bf605340a5882511152bb66fd81d48f6f2b0c3db4a6993662bb237bcd350c121bda18cc82d0631133e5348e9e868b29d41a284ce99a3151c32880a3199619c46934ccb94ea19441da4cbd829611f265dc14d085132ce31f81cc909321241da457196823c2c1fa857095c72b8c3314b899e222e22511c3f7053110f622389130879065e0cb86091445299672e8a64994f2c6439184fd1e3532862cd8d24878f023c0438ae90776165442a8be3078d320e1d3838082771b3409d86c498f3194453a854f0fce0ed263acda51bf531ce5748a75106a19441938a2e98c3151c26882e2832f36546ce8c2d032e1d1a62dc56d1bdd313e5a28ae9189d30965a28ae91849313e4798614911b038459e4415936a22321d4c3a9082927ae19788728ae33c3c79989eb08f615c4625c6ab04e930fe3228ad6986f2a6446144b795d212da2c5c8ef0b1523b63f388ec976726b45d9458b95e2162a619c07d0b6930a614781d4831f063c1664bb191ae2cd21d2c3a517611a5e06188950d2d14f6512853c98170e5c1c44c09906e1df2603c9610841162e41a89a90b150d8e58f827486c30d841b18b4e85cf1a941734be7903e31825efc5a116c5230641a88c0831f063c6f54bc39d5e294c6354073841e063c0394ba38d5609d25ccc3f516312e1e7878b86972339742d386ea97170d440ea4aa9905a27d2394ce4915510b9e76082e68e3f1ca4798443988721c7a5c4c4391e492c6658c871e970f2c647924b5f9d6a3b1237eceb30df91ae67598ec48b93172435c42b5856a1ae2358c6b10d711ace2e486b296b70ad435947259eca1c9223dcf6508f51aae7b286aa96573d9c3924b299ece11ea58fcf670d552c1603e85f095fb2c345a247818f022d0a448c08d11211cb6043872c8c1f183c5a241f992be07e2276c0130d5d01be03784ec827f04fc5a1414f80ce053a41fc83f1685187e03780810c3d0c6603f83188f130cc415447058f122d0a246c7050919042e045810a8cf719ec518458f859a163a560cac107fd2bae12c876680d70cd40354adf8c1234622f3caf10bcd2b660d48d8680e701cc6594ad38b42029a3a5c74b0e923492568c43b0de12b3e1cd83971321223633e888c91971d144654acd936a0dca560caf5160a10024fec9c513f923de4b285811a3e2f7c47b8c50956f213c1bf40ef81de2254420472d811e1cb2554ce51197a3a7a25bc59b12a10e866a08a9884c7112425b83a104c52a9640f83d69547112c50388de8f7f1efc0034a999c9239742d38cfa91bf265446f4a7f996a34a2538ccb51a6d28c672e88d1146129a67298e65159929962d38c7894b736ac3b68da894a7021c0448c5e947b0c3c1804a318b4e33e23dbc7451621179e3db85e7042128ae4d0837e84cb2bc42cd826490630c3c41843018afa23d449e42fb85f616541804a29968a2b946124a2399a6087a510c6911d3d1cce6a787328f6f2bc43db4a1594b61a6a509c5e712a520c6413865a894f0ccc2538b5a8ce71634339462b91e6358a258cb41103a18aa0c4c8310312))) (q (q (ReplayFast.packedGroup 6 0x15e44f54099872a2d14574821d0df22d0c338814d02961abc1788e1114ca02644c781d50a82363c2be8b228c5b2d1457486f9107a2cf42ce87e7136a389c61288f31a022fdc603889513b6140e3388b9689a319b43ef893e89930e546fb879919c10b5659e89b50a9e2d0c1f98da70aca0dcc5a0882d104e207444382d5195e140c5d5439d99262d0c1f98da71c661fcc51e860d136e343c525885f0739128655189f2892f2d0c5b6814d02960c4a1f5c9a1103a2b246738d150afa0faa231c7c30cda20744798ac9192630844e5825908c508e63e1866d103a324c09e82391842272c231c53b12c2029a1f5c8511196292a1d2cb410f8609641b1c39500f627f2021cb45168613240da8497008612840b983a5169d05ce2318b4281af0d8c3918d631961027623b887708b213b44878331136e13441f588390aa2167c59e80d70a2a0272031cb4308d20ea466a8ac911e630d40dc81b50622225c265849904e633b462880631c6618ac5538a030c5a37e429b828b001621740b989390afa07346a880430f0138a60a5814d0d5d386e4d088f314c213d440e8ce71c66051c2be87018ad61c026c8c2f11b2126be59e854f135e23ac6134db396861114230863a855b2d0c2bc8da706e60534558883705e20ab267acb91146223fc4618b6b1c5d30a62fc8c28989306741944b5f95c234da595cc4113823aac3398dcf16563862570c6871b29121e5708a79090d299657489a9120a209c0bb84b718a5276e31989fb0d3a15e44ed8d9c94b301f46e948fd94b21b4c34e481b99ea2cf21eecb41024a0f744894177904e05da246c46d1bf509fe2468633043a09fc34385bd0a9206fa29ec6331592206c6d9817b0c322a6c62440b58c662b2447e87e7043a299413f89fb00da152405a88750a79011e74c86a916be2dac34280471c012e264fd81d502a20a62425c6f9109634fa532c8fb0ef605ec54d877c8e3f167457488e289f713ec53e8e1a8a7b14f40ea456b939a38a2217cb470d4a0ba4164434d869a234c05281cc85932e2453287230ad60b2413a871f085d38be78d8e2e933332dc4cc88b68fc334d43f04ce9996a08da51bccdf146d31f64d48c7c97a71b446744b1f8b2a1d3a4cdc28b1bf10e160a683f3070922863f38b2711411a2e59e8cc714661a2a27ecb1f154a15ac27e8f1b133522366fd8be88e1b176c0ad89f90d0e1c321c2c1d70d7a15441da864b070903562a8854f111a0352316c62d17a538d629c888497871fd40a346bf91721afa3dac8b90f691ae674c87d113823a6446186b9178613ea719c5390da221a46b24d7399fa087a146c04901ba0a32599cb331ae522ee62d8d470b1222ea718ccc70d96351c69488ba9c5f2d0478583f51c2d22ee30484e48ff71fec12c88ba9c4b38945a14d1b967a26bc68d4e2d83561e9c3334e2b967a06fc0e28a24992319145e34a719b2a351c69a8a7092771b4449d853f1921389e048808d01121f9c3ac470194c2389c3804e2994c21d14713c8470a6e3272380c701039935de6118d769c4b11a423e4d658a723592263c995098d1b8e37189c09c472d140d44e219ade30dc5944e1f8fce13126bbc92f13730a040da83bf1bf219c45014833906632022c5c9a9109e26542c5883514ea26e41e54c3b898a0a2c4884acb959630ea201c7d5080530266638e1c946f17f451b4bc78eba096456b4a2f9b4635da50ac281041a082459e8c091475099e3288ae91352029453a883504ca028c1938a2e8487333459e875f0b2a35f4133824284f31be46be87e70b3a26b469f8da307921d6c3b0827913f6150c29c85670c020a3c50a8bc705a138763658d471a6a182467e84e49c37230c70ccb6b1c2f2d2c23d4e159d5e240635c890089e323ec6a884f111c9384e13280a5064d38465a289051b25312e5c383f518952aa65a28905014a2aa2706c9fb1be314e42b34b39968a2ba459c4ab380f607240138ab2813b027458e49019a26240251bcd6f0fa237c221cca370ca90d8e21c83629b9b0c7c2348cfe99631c94658827484af095c09e824496332ac423b490185be11ee62a8b1908f523fe72e88d11b9908ce48088ff04652dd65b58c6b1c191dbe5a2876f16e9383e21d8d719d5e230c5a58b471a262e8e5c38ba2989710e423dcaa508f6312a5d1cba307ea35c2706ceaf168e15747004ba388722e8a700ccbf0e461bf413a86ab154a15ac6b1899a97471bf45528ba28e3f3cbc6b1871e9bfb182410f42078e0e081c0e64df191862ca26f0cb6b1bbb31545524b5b831e2d6a6e8c2d316b51cce2ed8b5a831f063c2ed46ed8e66176a010c10d003a00642868020843f220410f86ed0bd5373e2d788c2945f119451742d5967a26d416a4dcb924e372a6e6c5a70ddd371e72e8cad1b8536866d08b3c944315bc51045a98b5e16a2267ce5d099d2ede28c8bb705291b7618786dd03f1370e2d386729a77169c2c6475990960754322875896532dac23ac55d0e3a1c9423a827486c72a94594836299632c7c4cd856a96573aac3214adf91021d0a2c7c56d00e61764359858f0dbe32e42fe843b15be1f4223acc55154a2c7a0cbcd81032e082a10ac237016e394c10a40218032007401043a988ea0a0c1d444ed801a13b20c7c56d031e316a399c6cb02e21cca2b5cf350ad511ee799847a96533ccc5944aa59e66) (ReplayFast.packedGroup 6 0x2740e48ecb1cba370441e8d471a6a18240928cb90b6601ac63c8b3d198e065446882611bd61ccc1708b911d56080441a883d0ca219c40518a75168a2b9c37c8b7b05de243c4db888b096e30946918518840339242d389c10ce6190c1008204813b3b2c72e88d11d5608d472485a7138219cc3218205106a19445a28ae70df22d0c630809d048630945e38a0d064a07541878ca2846b2d145a1843716f6243c31e8b390ec9081674c8aad0b5e31ac7858d7084032d0c71441c980d62d1457386f91592384c19541959b8230b45708e1c82ff087447387d682072654427825a80d705fc78d883d1a8e34d4304812504c237ac3998dc119720b845c88e5d0b663aac0358e990b5e040c7658d6f032a19c45b68e491532169c4618b6b0aba38045a382591d5e15a423b8c6b1b2a1b8a0caceab00d616bc74c883d1a8e34d4304812504c237ac3998dc119720b845c88d6f02063b2c5a286f9184a34040bf8195020601ac74c817f107a351c69a8609024a09846f587331b8232e4170883d168a2ba468088f3189e03c45198ecb0b5e1be46128eab1a8e34d413086091bd6176c5a182ef089626dc53d8c131bf636740ea89e31c3e331c6228cb513f2346465c8cf4832b2a644618b6b1c5e278c4f389ed0caa38cc192883103a904961308deb0e1903c659e85050fce153c2ce89b51c3e1e8c69288e306a2257c4b186d1112a37ec53c8c2901e2065434d4103989e2d1437c8c2511e62b24574817f12fa262c4c782dd020619c44238b6d02da091c41941039d5601ac2d78e99107a351c69a82610c1237ac5a280990206370437c8c25196a2e446b78c4f131e0b745198d0102fe0fd478d812514f6351c69a82610c1237ac2ed856913f232e45a28e5d1686112c5518e49153215ac70f85a71e16331c4808d1919550496755806b0b5e3a6441e8d471a6a09843048deb168a02640818dc10bb61be46128cb50ad227e465c8b911ade28cc0858d0102fe0fd478d8dfb1b3a07544f18b891af63c2c2f48d19146224047578b5f099d026659e8805046a242c3358a2480d720f46a38d3504c218246f587331b822d0c0bf806b16da39241f28e5d0b4e1bac04c8f0b072a0fd478d85db0b660fcc0e4898719720acc41e8dc11e3605fc1fa80991e162d0c0358b6d1c920fcc0e482e3168a2ba437c890506722d0c240826303d6249c6be88370a2a322423b8205040209541fd81250a1a0e2c01782f086731bd43ae864504b22b5a159cecb06fe11645958331185a27c465d8687019a365460442478c8a2f1a0e4cd471a6a09843048deb0e660f9472e85a70dd62d1457486f90bb62cf4662890b0fce153c2ce8cfd196a0ed45668e2713f2192c4138cb910361b647658d19165501ae5a18395029a052c1788383107a19c45a28ae902fe1be43578905046a2adc0bb81c900d627ec39587271801072641e8b43072a05340a582f107062d14357890515d219c411a817f0132072455b81770df218544be884304b212f43438d7d03aa2e140fa8ab30ff501ae0a6814b05e2249c6be883700d62eb20e4cb43029a052c178883d168a19c435782350716098c22582b30c760f7412a8277049207242d14235920a2ba459e8505100a242c3f381191c3e368c6c58a2481332d0c0bf8099046a2d14562839515d21be41f982e30d2e278c32a8247168a13d441e86870e31091e1bf8459066227c465d80bd065108d604c8b3d168a242c10e8805144a1be4574859d1c4e153c282848108b20ce4413819d11f102665a2821d072a2ba437c8b43029a052c1788247156e08d404c42479686052c0a6821d167a20144858a250d5d08d61ca84f514c219c40a58ab11c660bc40ed806b07061c040e68d7d0a9a0d6a0e5cb41139a29120bfcb4516823c2478d8dc10df220f46a38d3504c218246f585db0b663aac574862d1466040c6278c2511e616bc4e6817f130e32e45c881cb168a1be46128b4302fe20f41f98b41139a18b4574839505c61a1c648871908b221dc1ac82591042091a0e5ce991ade1a1c6ca8c9109f6211c16e857d131e096465a8ecb048e15a45a584e5185a28c44618b6b1c2e38047968b4713be3abc61584cf073634dc1c080cd198d05fe2d78b451a021be46128b43107a351c69a82610c1237ac78d862d0206140c7558b411b8219c40a682350d0e25240e58b9101323a646b784fb0122276c70d8dd281332d0c0a5814d168a340404c82f1054a07d417f88f882eb0754413817502fd1c665a286f915d235f410e8e1114ca2c04583898b03aa151c6fd88bf108e235446c859b17611a5e5a286230656243c43b462d968a2ba45a08633107a1be459e859d0fce26d47138c2511e63404603888b112a276c3388da70d2e096423b87191a7d140e5a28ae91d562d0478d8dc10df220f46a38d3504c218246f58e5d0c5a040c68085af0a062d1437c8d01168218b457486870ff602645cb45039d321a1c3fd8c5f0dd635bc28184fb907a351c69a82610c1237ac2ed815b1972365474c8b450df230942d78d01168223cc7558ac50c663c242d98723198e38746168a3111861e0476584fb16d6022c0018dfb1c2e276c53c8a6f1e5a359c29d825913be1f343e58ad28f03313c5a28ae90df231f44c5898f0a820b746c7472395d21be42ce87e70a9e2fdc69f8d2511121e8c3b0895f14f2)) (q (ReplayFast.packedGroup 6 0xfda012c06b035220f4012866d00d603040a18175029e09540e485a71c9216bc74c8eab1d9606bc3ec86f31e36351c69a82610c1237ac39985db1cba16cc11a8341196a15a44fc86df0dd635bc06b81d5182626d404e4235828620f401281af0cda01ac0608175029e09540e485a71c9216bc74c8eab1d961bcc78d8d471a6a09843048deb0e66176c72e85b31b3e16140ad8d7d0dbe075437588271ade1c4c65a809c81af1d7c17d8c92813b0a1c04e8d4113821ae46358b6b1d5e15745a380d6829f07240358b43004a03040a181751c9216bc74c8eab1d9620f40d787c30cda1bcc78d8d471a6a09843048deb0e66176c2d9814d0296090467b83111b3e12446ca815b1afa12fc36f8325046a18cc40e814f0472272c1a98cb511ea23c45f5882714fa15a4283865b0e2613944f1868b1a823c2451b42359b0e2d020ffc845074107260128143107a06bc3e1866d159223cc1ce806b1686009441e814d02960c444798ae9035e19b43ec80451116151c11a41758f8620f43368b4316f60bbc24b8341067e0cf44db8b411562304c3198ad507e6369c3968b3f1b39050e060806b066621da060c83d004a19b40358b4302ea050c0e4883d004a06bc33680c103fd0726131899511de2d5442781af0f8619b40a6814b04820c4424882b3097e151c29c83531066189c40881c884c709540d482b283932c543dc414380d6347c0ba884f135220f401281af0fb21bcc0358b0d120a2ba41d2876b02ee129c4bf8855028607220bac83d004a06bc3e1866d0fb201ac5a18b5502160e1413188ef021606bc3368175168626a43ec86f30296090467b83111b3e215463e882513f6151c5a083090d3d098e5b683f3168237ec3198ad50e5a0752012c025107a351c5a18d350c1204941308deb0e66370465c82e1172201ac2d98eab04c63a642d78d6f05d201ac150867117a90ba676582e916f60cfc19e8ab117a90ba66e08f1b04c237ac72e8b431c922a642d388c316d6157406b8b471d5e15a463589c1035230b42728bd51b2a05340a58cf681af32fc06b42a184c620f403582e900d62d0c0a6814b0622009415084bf03521242174c25503520aca164cf1b16823c2c1fa84748567091c63e8d7f098d0a86150806b107a26a41318995109e210c26381a9048d0a86131802500d60a843388bd4854301ac5ea8b4300d636cc1cb883d029a052c188838905420ebc1d381a9068e2fc41d18c5c8543042c47789a9167a20143f3859d1c3e25fc4c682a10a5e2b544128b40854308044d781d513f60a842bc889510d10a8659e854f184e27ec0ea8579112a1a7213cc48d0c75098e0128d1f00d5096e4168846848f280c4cd84c4846b1b441848e3284032cf42a78d1b12fe23aa012c06b004a2f520ffcae9135223cc12a888a804b1be40358b43107a19c40a6814b062223cc0ff8025198e387c57487e7136a27d45fb82330015009641e8671004a01ac4798b43029a052c0ff83130402351c69a8609024a09846f587331b8232e41708b911d323aac2d78d6f1532230c7658b6b0aba169c7248f1b1cba16cc0ca89c118d63abc5a382c905d21a9464a8a331b8220f430482590f8a29c2119c89d1bf508066808ae9167a141407887e70a9e16744da8e1f15c62fdc2ff82ed0f462f7a0ffc83d00d62ba437c8099018226e40d487fa8183042c6808671018105d6680810b13f626a44798ae918fa20946fd8b4114f229bc2bc821d0c662164439869d0f9a1f2c29985a1039a166c5b1402582ea01ac5a1814b029a0c441ca8b83107a19c457486f9120a026442781770d0e35f401281ff120a121c13c4025828607d43ae84c514062cd4145826f0b3e37e421181bb054a0bfc0e9845f004a1cda0bac06b179d050e33880c18dea07542bc8e3280d720f403587d90182332c2a68b45028608cc56486ff05421ebc16e832682472b244798c93136a1c7a060c23504023b2c78d806b168a20f46a38d3504c218246f587330bb639742d98b431d5605d472485a7048e261c36f86eb04b601ac100823502ea392472e883d1a8e34d413086091bd62d0c2ed8b45048e261c2d980c1198e048c6a085a70e661b7c3758ecb1e360e941fa82630f8609641b142639e162cac65a809c84b73a642318c4f0b5e2d0478587af1ade0fd470b82dd08322dac10288c3198e2a640918d4084ab09546fd41239bda3872060cae90df220f448580c1121e21da060c9b50b3a06bc33687d906a2349412d866d0fb2048c3ac82550181096e2738bab0c9616b46cb4255823e38ca123cb3d1216148c1f94175968a2ba441e81af0f8619b437c8b4316f60bbc31e890f136e281c2258b411b5e18cc56287af10e605d440288571af9090e40287af189d08d61008ecb107a01ac0d78b451a8e34d413086091bd61ccc2ed8e5d0b663aac57482351686052c0a682010d5d08d674c8d01189e23cc2d78c5f0f5e0b7411a883d035e19b45a182ef136e304c44589fb1bf615e421f869f0ec908d67248463083208146638cfd13f21b7c3758d6f1c5e2dac4618a991a8232d4143420591e634040d7866d121626d438f83c10b5908060358b45161a313a0e4c6f915d235f419286f507da047c2aa409d850e2cf466f8ded0d1501ae41e8d471a6a09843048deb0e6616cc6e0812519720b845c8806b18f22cf466381950392) (ReplayFast.packedGroup 6 0x375c5a0800900c602d459e83ab168623cc2348cbd027a05346c8860d06de1f5c2be856a80d72d1444b84d5180a38141888a070ce234d403582930caa09846ca8d210f9a1f2c6f78dc1024a32d465c856909ca30b46ed8b3d198e28cc6478d6d19f6030474c8e4911de265451085af0b1e1f446788eaf1a260b2456a881d149e29243eb831d0e2e1fa466d40c19b8228cc5af40b595d21be42ce8e2680c72d0c0048469197a018c05a80a900c502d65a2889709aa30147028311191e281c3388cfb00d623bc4ca8e33098e2a545de852f1b1902a600483ab168611a465e8d89090219c40a68ced1c663644306862a80c72d0c0048469197a018c240814d01522d0c0048469090219c46c48ced1c66053459e8cbd012502a65a283110da9024e2ce830f02322d8c66a89b70c1a18aa03cc8550791018e0048dd716822cf42ce8b43001211a465e8671027a05343198063168a225c1888a0715aa01e46b284c711ee0df40ea89b702f6254c0d48d9e80f300245a18469197a05345a283110fc901ae5a281b519ed018e5a08b43027a19c459e87e7001223cc0358897140e14f403c8b43168223cc562825900c620f43388b43027a2d040048897140e2cf467084c904fe02d2031c239036a2d0c574800911e605343388469197a092450a806280f338cc425406b907a19c45a1813d168223cc6c98ae91a0203c2018c9b7187900265a18025027a0024226863c801300c40048439168100c65a18025027a15945a080091686009409e825f02f2024c0188b4510722cf46118b4114ea194457888351422293451a85950b3607541d98851109a369c258403180122b9c37c80251682024c53a8651168604f412f8179142220e451a8b3d1b2e31842a38703024500265a18025027a15945a180c100d60094004803118463482018c83d00d62d040128ad5168604f412f817905a9002603c8b4115aa3c2474c8b430182009478d813d0b6620f42d7815b0012035c31e847d08ce00c41c78e2304a62cb4223403194d6213c5a18eab027a11f4233863d08a63b2c65a825f156e0e04641833d023e00c450f80bb0151047e2d38e5d1c92351c5ad8b43027a063c62d89870dbe1bac6b78c231b2a06ec6838253019a104c71881571651035e004802514d6169c72e8e49107a351c5a08079196a2d6c5a1813d031e316c56a815b130e1b7c37580c1184636542d78f091d3201ac78d85b301ae2d0c012813d07e5035e08f8b4115aa035a08fc3250dea10544308ecb1c62151c7558d4114fa3882004cb43004a030403c8b4115aa056c611881d00d61bcc09e883d04be05e457488f30d0235f4192800900f2051a004c175023e292c09183f30b360c0416e857d136e00243a987ab12721d6c361899f03f1047e08f886082eb2b542a3854d147a1d14372411f80f22b540ad802514d620745a1806b027a097c0bc8a7914de047c4208bc30a76267c4ce80a9014e168446b80e3089e1efa0adcb4300d6009409e883d04be05e416a407982b62d0c012806b00f203044028c231a41056e06083330fca0e54060833316862e0c012813d00d601e44028ab718461bcc5748d7d1a1e0fca060c0c100d6009412f815b168604f43088d2082b7090c03541239682048c0a3838081af18cc3e1872c818303040358025168604f412f815b189e1ebc16e87ad168a23cc5648681103a1edc525854d0a6a035c298415b9682113431e41579a8230da0a7c53b014d03060608025168604f4226863c818300940a78b43027a2d140358b4100f21bcc5748d7d0d02097c0bc8157018221dc525890f0b3617c4390875282af36c43f78b40829f2d0c012806b00f2201409e825f0c7a11345a08db1015a202422c406b9686009433381a900d5051e5a0802514d62d0c09e863d11e6281c1f54123804a29ac40e8b43027a213c284899511f616045658a070c79030617183f31a1d01ae5a28b43004a199c0d58911037237045358f1b027a20f412f817919b601ac47980c102462144426863d121205a45a0817f0f7602f4306412380d600945358b430372199c0d58b4511e62b2409e825f02f2336c5748d7d064a050c5a087ee818316bc74c8eab168a169c72e8e491a8e16cc6ca82b507ca1bac59e8cc50132141409186030dda3b2c65a8cd902b622ec65c80c08287207453088410646035e29d830f014d030661680a393820302035cb451686009433381ab122206e409e825f072a01ac051884f070218f405e816900f602c2051cb43004a097c0dc866703562d140358ae91afa04f40bc8cdb01460b8a060c5a71ade2a644618b7481470c9468783ed08da2eec413835b13f614e42b380e30e6e05a42ef406b95d235f45a1813d02f2336c59e8505136a15d40e2859d1a7e1d8403588510c7a0f1c0b486030e6d01ae4da854f082a13ac1ad8a79153a1adc35385390c020cbc1478b4114ce1a8a012c83d004a29d4328806b15e220d405186f30fb219b40d7841119961b1c4868d970a9a1b4c46480c1061e205c32d8a3f141a1a5417c84a3028e26cc2a940c1872a0ccc55b8b831189028e0358bd5004a2f345a180a300d605340a583110da9028e5a1883d004a01ac06080d717aa34044798af114ea1944338814d0296028c18881430a32091c2a68156828718ac6ea8b9a81af01ac1998876818309941a6409d92de))))) (q (q (q (ReplayFast.packedGroup 6 0x1c243d28b43149631a41f98ecb098a13540f480e883f707ec32287c70ffe2f020fdc81d01ba000c18781fb1872292c49842718006077412c81af043109965a08c8b08e20fbc23e4219861e07ec4458d25149626dc2ca860d0aad07e600181a900a604040ee8abd050a215c1458bd506660d0412c8ae90e1634040fc8b41103a13d45a184d50cda0fcc10c885104c507e619f80530012215c55e828b06660d0419e81a90212322c528865317821db44cb8c7d03f2209c17a89a10701086640e81a90202077455e82850516215c12c8219182a343c1318be30765090e5848a7915de1872074c81d0b4e39240078e5d001206a408081dd1b022af41428d471ba20b4c42b8d95051209dc14585af1d563a6412c8a330432098c416873f098a0c3c25189b5198e1b2c6cc88450dbe1bac6b782431e1209946b084bf094a24f461c894104e232d401380e9171e35745944265861e34945428ca513ba02a426e42438012096425489e91872090a131c1cd0e0e166c4c081fa843306a42a6811d18f603f408887870f1e356a0fdc30f0b3634946b084bf128215ec05441f9801e00240d482590952042412181e300fa2ffc3f88997163d014e55e8053062207e41cb8033181e02e452e41f986662af4145828517aa19b426a84c516860fcc444830f067e0cf463b8277068206a40738af515d235842388b2d097e12945a089130b9a319464140e7861e222c69289b717c6165430684ae80a72af4142828904ee0a2c5ea834103522d0c02984a909023584236866d0c7a2c9c10c8889111626944d98a01114a07ec22d86c30c4a0fda029c31116822d0c55e828505162f5419f8341067a06a426a8c7707e6118410c8053094a0e646b0884f0cda2224262826280a700bc0eb8857157a0a2413b828505162f541a081a909822d3c24f845b1ac22b0c3858d0100a6166c48b874516161eb460a81f90aee0e044db8dfb100d014e004849f03520964692875301ce08c45ac836500ee014c2074263990e0e0210cc38f109e320a0fcc961061e251c4a5852b1179072e1618218829f2d145748a7682730bfc02489c881d332dc074841281db052c0d28b9703f22d143858ae9168a03b40a58bbf04c603b440e8b451586052c0d281dd04b2194c645813901fa0444530866d0cea072c1d88aaf039a2eac0a88bf90ee6220c3c88187029e1a62131c1dd0cda19d42d68299155e1b345fb41f9829616920b2cb4515862abc5b840ed968a23cc5a28b3d04c6052c42b8ae90e16069412c824f051604045618c1b0c462fe458187af0f5a1e443858ae9158606940ee82591a0209fc0768653069e1d5414c8a4b0e8a05940ac8cc103f2099213fcd011586272c0d7808b12c2099213ecd8102e209343658d990d66392436f85a71cba351c74c8d3502ea182467480a284cb02a42e24263801e00545d4425582961102115c00904b201ec08684bd083a077c0d5819b0455094e59e859d10a6030c44a85431892159a123c009167508ae1158d3e8487252457981c68473083c6a386091ae508d64ca838683730e6c1ca81b881d7296c075421194b625d42fd83250a721b4466441fd834a319a0e4ca61119e38d20ddcd810c121d0a0dccb41103a382a0daca991cba028c4618aa11c3105fe312866d144505ee3368dfa82eb36040b8824d0d9636646a38d350c1233f456f415b9cba028a0abc5c90d6616cc6c0824c8147392437580a2828f01dc06d8658824b0a2c3ec824882470c9c22b411f85160a0454140d79e122d0472e8a3111862dac4e08c6b1d5e2d1c5c38ca70e4a13f413a40d187ea2a92060c67b0d5a33e205acd470fc102a618781d5127a001417f8270812726dc1d58b3d0b3a2b1a035c54f184d018e4ca8905162a09f2028c30f0bfe1682021cca503aa0f2c4cf84e2806b042c1cb8b7b07020d044db8c12804726dc4d482ee8013018c3288b4315e201443ae8009027a34f437985610c922cf46118b450fd618c2004c05100122d140118b4300122d14028806308722d040a6814b06220302011c92f17a900260218b3d00a2018c21c8b4103ea2bc45a180090df201ac0a6814b01260c446a180231aee1fec10889070476167c06c803481271be40048043167a0eac028883d0caa018c3388a2904b22824593851905161f642a8824903fa179a035c00908fd010e028806308722d045a18009199a192405a8b45035209cc021846919fd01460048093075601ac5a28c8f1886018c578883d01ae134c306805101521bcc3ec866d1afa243464d40a980d62d1406b8bd480a301ac5a2809301522d0c00480d709f21124240846f107a018c26981730756310c5788651036a335c1df849b0fb219b408a891b121a014461a8a2f01a1035e004806b168a024c5a18cfb00c605340a58d6d0b1503066958b4481532f34031409380d62d140318b4300122cf4666851d1b9901ae0548b3d107a018c3f38b43001211a465e84810ce205343cd809280c720f403186450eba25145a1800908d232f42d98d471d5601ac755883d00c625145a1800908d232f478d85b31a8e1be44798ae9016a2cf46638a330d961bb406b8d89066e12041fa8d351c92053432a8cfd125e364420689f9196a37040ca8e991972163c3e885af159203045108eaf023e35dc3fd890709160bda08fc6231202278c78540d78012) (q (ReplayFast.packedGroup 6 0x26841c7839507322b3c0f481b90b9a17446998a6312d607d43178a9b154e271c3a28c0d03f224c457c81db01ea05440ae80df05fe204c3a8891303b1039e40e8a6101ce0dfa0eccd79058210020cccd01138503f601a8055168234c40d480fd00f601f447782db0efd03f607e8035072e0e241d383af074606a412c84450332160a07ec1a9006a23746cf8d3117ca03f46d2827918f90746338866d17a906866d282788333037c64b84c10931015601a81a9168623742038be515d203f402a844b1b4a018a02ac00900aa06a412c8077168623745f280fd006a12e42548b59045a089406d81eb016604744278ce31a5e0ebc5008b4f08c218ea08ec3cb011630640ea8a070af231d207ec4c5035e19c45ea4055806a2d0c07e81a9080e381c431805517aa19c446e8be502071314680810281fb2d0c02a8bd50ce200d40d4840715d223745f28199098a03f4388870f078a15340318a4b0a6e34041928861108215e207ecb4311ba01545ea867117ca131401a81a9080e04742368a75177623cc68080fd064a000c368850d0532194c32583fd106e068452588a3096d068600589a9065904de3288b60823b23745ea867117ca131401a8dfb01fb2ba4479888b0089018e2258d3114f637ec63e4055806a06a45a1840701fa1c2c57488dd17ca018c59b866d00aa218c70381cf020501565a180350352101c08e80fd15d223743858063166e2a4454984a9035e07440048b4311ba151c00180fd006a06a42038ae90e16018c59b811d17ca12a412c866d0da237ec665829908da2a74329895d0a1a0ff402a81e1009e04446b281a1026d07460ea882703a2044430f8a651a6206bc0ea866d05ea014c6a78dd50795074633680090352096425681e100fa014c6ea8bfe839f19143b6875480ab01ec0e78ac300aa0f5a031c035001206a45a18407023a2a445468a9301fa1c2c46e8be509520964679867f0b9e294411180710212187c33680630cda1c2c30f807d15d2218c1d58b53013607640e88d65140e225a0e8c99517fe0c3c0ea84df0a522c5440f820703ae26ec0e34063833201140e880631a620dfc02984a3134208cc42141d98cda1c2c0ec411d806a00240d48b43080e23745f284a904b204740ee8035001206a45a1840701fa1c2c08e8ae911ba12a412c8b3703de12b41ca8c8f12d204440d7832507062adc68783ed1776209c1ad8883000606820f7c0fd006a00240d48b43080e2ba446e870b166e04743368be512ee12e4254825911e618940f78863161a2d4c1c782190112022c29c825504c614e4368870b0cda12a440f8811124a0f543c78b230df6283c11381730981098e28f81e10222220c1a982d10af21f044d585a084ab000c0458089132a24f46328ddf00fa207c0f081111106281c1aa4219932a2cdc0828ddf102e265c68581d483df101c4798ae90e162cdc3368be5095206bc0f782430c4a2ba43858b370cda258c4af8961020a17940bf85270006151c29c86530a1a1e8c6f283fd17e6257402a83d483df24f403e81e1009e044409b80a908b9077667985cf044601f4479893d03a107666c2896d0ab221d20e8c96512c227ec33681af061e220c2a383088343281c5308c2e826f022c00185471bf61b446b2852703a61b242368a0714c21024329895d06aa01541fe411d806a00240d48b43080e0964226897905ca23cc28f8a6313420dfa082c961132e342c18740fd834200d619e833f006a2ac45a140e99b0234d413086091bd603a42b4888081d336041698d3504c218246f58d990ad21d0a073c51f138a18da072c8810375035e09b849c80872c9c18788350ca2356425184030d7e26944d9804281571ebc20c40978b3e165427b80d280a71f642628ae9111501063ec84c519a500ee00184c51ad100d602981a9006a03f40888259157a0a240208da7050a2f54336839705160d0465e8db308da13146fd8023111635840ec8c97015600ec0584035957a0a145ea80410cda0a2c32982990046014c55e8bd5008219b41cb81dd051209dc1a081a90da21b3418784a303f600d4445882d023a27ec5748d610a9a2fc425281cd0e0e07bc5a18b151906244c28b82548083369c00482590666014c0748041157a0a1426a8e5d0b4e39246c08d471ba20b4c42b8d950b5e3aac74c8a33012e26843068995196a033405e8ecb18b638c46948cc70cb2366438a86df05ae1bac54c8d6f11862dac2ae80e5090a12a40e88da919be035a072c00904b2014c0748041012e268455e860d017a297429d834110ae26dc609828b17aa06a46b080e5022204146e288190f1621544fd40e58352014c6b080fd0012096402980e90082025c30689b7157a0a140fd8bd5068219b408e8547035e222a020c81f103a2d0425480410212143a04bcabd050a014c0fd84d505162f54199834103520fa407381a90202077455e828510ae0a2c12c884d012e2d0c1f9866d04c6151c07240e78cda1fd41998341098a039c6bf8d1483f711b423e41f98a760b2a074c053035207e413280030352014c08081dd157a0a145ea83330682096440e8a6101d212a46b081af043103a60298a61066620740d4810103ba2af4142885705162f541a0825904e2358425f81fb03520cfc0298d61097e2bc478d833d14c20ccc40e81f90006077455e828505162f541a087a70f42) (ReplayFast.packedGroup 6 0x9542b78a210b5208b208ccb3d0396262408c8a151bc5046601a8dd7029a072c5a282631312263c01a846917f6375c30a84bf168a04640388ab100020714512411984761f9c01b846919da09640048b5703c2073c0888d650231098e58d8001038a289212fc6091a6a09846f78d470ad2087a12ac6091a8e34d4270423388d22fec5a2828b0205072e72480371a6a09846f78d470e66176c0048d811b321b7c304898f131200d45fc8f0b1682186c30a84bf168a26344bf85bf0b82170c336878f167a331c1938cb514660eac0ba82370bfa11a465e8dd70bea33b411f814d0ffa364474c87d1051a375c12083f5198e00246c08b3d146608dc78d8259039636542fd84270ade28842d4822d9d5616bc70a422992c217944fb85a0844f1b443668be8844b3a642d782e682c716fc59e83971a0600e208dcd5f12b500e65a080390816058a01bc035168a24141128b3b027a00d45a28d1115d231fc488828b14d618f4503844d16822fe44be898b006e27c40eb87830a12171464f881d1586046c684896d01ea1d12052cb0d09e602944698ad8844b00d46d88b41089a18f409e41598fb219146a2850b02b2055436385790c3100ae3858ae90dd1005e00b801d003e00aa025c30f0096075210ccd4704c237ac2b4821e840f26dc101c59d061e2d8a0f7cf0b18962d020d4c1a9168a06ac5748bf882330c3c08c41dd874e0eda0ecc8f317ed0746158836106bd070e1878b3d111634944db809682c7112c6cd416195d20f1430a414f8c36053c346415382c216820a8c6710cda0912099c4c517fa31f201bcb3b161a2ba44848b41006e2b0c12f813d17ea2c1c5808e2d14d6369c4278995103a10c468a80b1895630fa01bcb0d027a2fd45d38911131e38b41458ae9006e0e5400a801105e20e246c88865164900de5c0846d161a04f45d38ae912220a2c7168983131600dc33e8078806f09b4004807b04be04f400a8011167a24444a68289072a0bc41c4838b006e02f431e82a5087a02c425a822902c6077a03cc9050b3a01e2096c60d10f104a66148c70810302041014127905a1c4a07ecc39004d03be2ce8c6d173e255a018c30f0061039e3bd819c806b00d45a140899be6073202ac327143a166201acb3b01fa0cf419f8ab117aa00d459e89b5068203bc04481a902522cec07e833d067e2ac45ea8035167a0d0419980e70a9e022402a8127067a0cfc55883f2824f19b40a08bf715121354093412986da11c457a888b100a1e943ed4127967a26d468b880b06e503f607784a9006a2cf4073854f011201540d4840712ee23cc57a8a0517ee167440289150c8a242c5208133025103be5a0812703520b6c59d81a901ce2d04093803500aa0224077812d02a220740a980fd17a9054e048808d168219c43178b890761054601a8b3d0b3a06a40a888f3063d054601a8b3d0a9e26d402a85ef01120c3c2658493084207540ce811711f224f2096cb3d136a153c2ce8d9f12da14b40d881d4824f03bc01a8b3d136a039c2a7808900aa2cec0d48333067a0d0419f8ab117aa04b42658b41006a2cec0d4808901ce0cfc19e8ab1024e0d0401a8b3d136a304a093cbd506820ccc02a8661024d04b62ce88051826223c3d58d61097e04b468b81d4825b19143ab812982b21b22093cb3d136a153c07e8d1703a903f659e89b51682153c0fd8c1102a6221c6d388150d8103be01a8b3d1676039c2a7808900aa06a440287a517aa052c0a68671062221d46cf830f16820b6c59e859d136a31f40d88b6303aa04b408b881d126e3142073c1450999022659d8009011213fc00180550352096401a8b3d0b3a039c04488c681cf15144da8b77018622543d5878f01ce1a8434d8b410222281c2548b2f07b5022659d81d1006a2cf42a1805501fa054409486d100aa00d459e8543061207643648b3b001236046628171049a32d4044808b0db201cc6cc89931a8e162444087430d660b8469a82cf0c6a2f4c3cd8f1b01fa294c2e580cb033a352c34d88f9024e1e3c74c8dc117aa02dc0a5814d0c160c447558cf90b5e1bc446180ef072e2dec1a581c3144903be72480ef14423abc689855d1156021c04488df192a3b2c21741d9806a2cf407e8543006a10aa0a8c59d0bdd04a63688035167a150c02a86c308da2e0207ec035136a2cf2073c5f3112a1e3c5554055967600d459e828b0fbe0d1a01acb3b168605440738055168203f440e8a61001223740e88035035209640ec837d06fe26dc4d083e90a7614e429b8129097e1242094cb41103a298418f848f15ea2f94262888b061e23d417c89370c9618a4094807d053218645b08755015e1b3c14f819301ba161c3b8848883b3039c02a8b4101fa298446e81d1006a06a44ca884f0fee123c57a8be5098a31f20a8c0fd00aa2d045308bcf15d6213c31b40e780aa2d0412c881d158623cc0a880e70a762bac29c830f014d039e07e803501ce01545a0881d14c206e655b89a107d1054602a8b411586207453081d1100218bc54d8aa70c3206e40d48035011a01545a08ac314c20244044831710262074317861902ba054452a8801154e2a6c0fa80e711e6096429d8aeb0a6e217c3a2891d14c6076c07a8a59015e1d441cc82ff173a07620dccc9d05722f2468687850ff1039e479805516822b0c07e881d14c200d40d4825901ce))) (q (q (ReplayFast.packedGroup 6 0x37c4798ae5107a19b43ef8bb70d9a0c0c003862509a604f40d64007907a19b45db8ae500aa134c09e816d11e62b9401a866d176e015422b8abf15761f7c366830314da191c06f822912be24a43e08bb50c42055400385d3068602220b6c4db16ce0f846594123861e134426d83e102da1dcc0918b0315b106b63368bb714da191c3ef89a70bae22bc26c822912c606440aa8bb482db23cc572866d0fbe0c3c26884db07c21dcc27782988247037c4798ae5006a1b3436786d3089e26f426884db134e0f845a887731576048a09cc01b003204e459e4163967600245a081a715b904ce75585af195104be5e28b3c825329841ba811794c2045a090c1110609046e5c981198c8a130a018cae90062222a08bc53907d103de10e83970736247408e80f7149503ee6dc866d17ae039e574857701dd038610b85ce81bf2b9453987ec81af2eac2f681cc81432c142e740958d96083c2598d3480f32cf410e8a25037d018e59e89ad1c562ba41e287e70a8601e2030c9ad00f100e65ee803880bb15040e6403f804a06ac02e803f0b7e170c3858707167a2d1425c84a9080e12541bb8af500c2135c2cf8b4d01be03843b4844309810186012803f035601743858b450952125457a85c30e0e1e7c3c980d7026500fe01281ab0cca017401a8b4515d22e5c338825904920a2c0a6803f098a052c1788063020500fe01a8b4515d2009400480fb131226344c7897f130a025401a8b4515d200940d5825904920a2c3328b970ce226244c280a1007e089c181403f80ba370401f80371a6a09840048d81049a00940d586651bde24b465c81191d3218246a385bd09c2182c06080611e1605f431a803501ce0fd478d8e990c16030401a87051d5610ec03a40e79c9228842b785a9046502561e2809515d22a3c416811a812b1c6c448816d02de24e44fa829f0576171a030c035168a2ba401281ab172e19c402e80fb131226344c7897f130a00dc04a8035004a06ac5cb814b029a0964124805d0972002407d8989131a263c4bf839500f60bc425e841d0b9e0f4c1af8c9900c216f44c88b3d065236cc5e8409599322b0c35d80951322279c4f689ef0d3a25ac382817713f5017602e8b450069035e39c873b09ad01767848b41007e009407d81ab131226344c7897f130a00dc69a82610e162ba437c8dc11b02182412c8035172e19941268119049219c40a6814b1a8e37bc145892d02fa131465c863500ba3aac04c82671e36051c06b832901ce02f41c840e784b21d9c6ba40d79d32239464c8ac30d76222c09985af1ade26642de873909c2254403a88b1127501d672e88d10182039a02ec397072a13c201fc163004a06ac06b85bf04b209241398035172e05340a58075022e017445a81510516153c3d18b45090e1a1c2de80fb131225fc4c2807d00e200fc00081cd025e0a645b488e90da229ec1798aa315762afc0478593024204a20b1c0250356035c2df82590492017400481f30b9d039e267822c80eb035c2df800900ba140425c802503560964124828305162e5c0a58035029a09cc45a8151168a1a1c2de80fb131226344bf898502c60e5403d82f1045612f40138dd303a607446ba8db280bb00940d580d70b7e22d412c803702a20924145854f0f4600d45a2848705062e5c0a5814d04e6002434385bd01f626244c6898f12fe26145a087451572058c1ca807b05e20ca4289805d00e22d04145825900120e54178832900ea374c4ff81b30b3e04442f786070c0a2d4452f8c9d01cd01766e9803f000228b40e6805d025e0a645b484730da21b342bc863b0a2e0e4c0d68c8c82c72b0c42c806b040207344fd812f0531045e5a084b905060964004839500f60bc425e8dbf03a2107c158844307b1035e0128b3d0d0e1e92035c9610ab500fe12c8b18804b009401a8ae9168900964c7803516fa2d144c48615157e2aec25f861b01ae00fc012825902c636045a28b41089626344c789851b4a18ec23683371c263c6c03580371a6a09846f78d470bb636646e08cb902322d0419b8e5d11a2112c6d2863b08da37ec4c6898f0ad20fd45b6814d02fa18d47858609131226143438d951d5605dc44585d50b5e26ac4f284c511fe1a3c14587d51b8e32b458d87bd045a0aac63583d91d320f8c3c4406b967a153c33187e700d61e8c52381210bf2164408b85b481af26244c78bf9006900fe2668144804b20f44c78989006a2fe47858b410c3600dc06b80250376035c4c78989006a2fe41ca8615097e26344bf8aeb046e09645a0807b03fa2bac1ca84bf131a25fc4c2854f11f2009c01f893310f508de59e893310f6281c60f8a4305fe0ca20ddce991cba169c7248d3504c237bc6a387330bb636046cc86df0dd604644e08b450ad2182444081bb153231042d48c6b1c2608ce78d83f50459072e3548ba4823318246a38d3504be37042df8b3d198e32d45198236807f2d0450382ad1286069c01f40d7931e262401a8615006e00246c081cb1b82097c06b8aeb131a25fc2348ced126621ea06bc98f131200d430d8b4501ae274455440d7823200d44c4898f0c36375c0a6846917f6072c343823b0bba17842dc85e301ae34140008233163508ee0e580351312263c01b8bf916820fd478d8e491a6a09846f78d470bb600246c08d991b8232e474c87d10bea1ccc36f85fd1e16) (ReplayFast.packedGroup 6 0xa2c14a817d0a9234d40ba887500f227ec11c8c5f061e3b2c36486350a662984397873d1ade1a746d58d9513c202d4796868f1c2e182c14b42b196760a9c59e833d050600040d682b116e606a4073861702c22e5c4b2896113de279c33889fb10750ac675583311d3216bc1538dc1001236046628171049a34d41078d99197205f415885fd1ade0ab41fa8f1b16762cf42ce833d1e162d0c41e82390fa2230c16f847b16d63b2c01f88ec85632cf419e8e4901f72d0c41e8b6f0fce112c3388a7b01f50ab60d688c116790a9e59d8b3d067a0d9c1418001100a2eac153813115fe2cf42db85bb16862cf41028796854f06b419e8b3d100a2d0c2db85bb0f6e00045d583670b3a0a0c02b8bd908ae1e3404e80a50f5212fc087823b1a4a03c42358d570c7e2f5a152c62f14aa0ec214fcd350471065e6a38589032d080e1498274835b0d04704405b936e260c1c0403986ce08a4141883d0cda1f641cb805b0c2a36bc25f8b4104b2112c07780fb00722cf207dcb27136a2f4c10140ef88da18ea02dc229050620f433687d9072e02740528afd188e0e0459e89b70b3a03bc1a8851b1346257c2f288a10af210fc2258b4103fa1edc07d81ad00b61f043178dd9181903ee07d8b44835b2cf42ce828306a206b46b5829f17561e3441142a195622e5a14fc9fb167a16740ea8895066e2aac5a04295827a15ca004c00916750a4e355803480fb01f45a2405580aa2d12025c04b168900c60188b4481ef03dc5a240e781ce2d12121c243168906660cc8b448407080c5a2428d91e62d120ecc1d91689014e0298b44850f26f45a24207840e2d120b0c161168901860308b4480c7018c5a2407980f22d12141cae9168905fe0bf8b4484ff1c7c5a24205840a2d1213ccd53168909ce6018b4484e334e45a2426d878e2d12133c90b168907160e28b4484cb12dc5a241bd837a2d12131c4f5168903e607c8b4484bf2c5c5a242558c722d12120cde7168908fe1538b4480df01bc5a2423d91e62d1211dcd01168908de4798b44846723cc5a2422f8c4a2d12115cd51168908a64798b44844f234c5a24223923a2d1210ecc9f1689080661e8b4483fb08745a241df971a2d120e8cb63168906fe1a78b4483772abc5a241b3922a2d120d6c9f51689062e2ba8b44831315dc5a2418387a22d120b6c3bb168905562168b4482730f145a2413795b62d1209ac9cd1689048e55d8b4482432a2c5a24107957e2d1207fca9f168903ce3878b4481bf1c445a240db91f62d12067c9c7168903264e78b44814b2c0c5a2409d96122d1204dcb071689025e5808b44811b29d4578888c811331ac099407d8b4203e202acb43000f001c01a80a4800f00d4003807d11e601543098abf01123b2c59d808d012e3aac4958ae50b5e20e441a8a691d32148459e8cc713a628cc484809b1e1639742d38e4902e200246c0824d0d6634d41078d990dbe1bac6b78b4b0c1200d43cb8d4702ea2a644618b6b03de2d1c7578c6b013a270204dc3cf0ac2183c52584ab0e81025e41e80970cda1f643da409791e6025c4b280f8812f2b9441e88f30136025c5cd409d996a0b3a04dc66d0fb20244293408d91e62cec17789b7107a2b94336883501f2249c4b087d90a4d01564698054811300d46c1407d806a360c5a040558f4a315a025c8f315d22b346aa8915136a151438f4007961a1eb43ce8a75012e001c1cd88f3107a0a5418780f9136e0e02003c097000e1eb43ce809714ea23cc41e8295061e03e4171400796861eb43ce879117b623cc067804b00aa001c479808d10722cec5a181450f2e0dac2cf88db0306120202acb3b0f2e0dac541810703aa27ec0aa8c010269012e00387af083223cc53a8b0d0f5a1e7459d82950096023c414808d05de12bc3d6879d011e2b945cd830f17fe229469280f50689012e3ce8a750f5a0a545ed87af083223cc46981d5011201f402a8a87136e012c49180f880ab2c3447983810f3a29d43d6829503aa1ebc20c8bdb00aa01f204bca750a8e20ba046c82914ea26dc1b9854f167a2b9417a408981921a4a03ec03512e20c9c572845680ab2a1c55d84bf0f3a29d43d6829503aa2cec46987af08322c245ed830f06d207343268b61013605fa003c7ad0f3a20f4003808d0122149a003cb0d16762d0c0448007167a311c1cd83ab027234e4479879d0f5e2c0c5848bdb00aa1b4436980cf013a12fc55d8a8707ee037c12c8009000a25bc590807d1056255406d8b3d04b200243ce8bdb150608bc0ef81e5021a08f404b40df889e07541b4809b026d02765868b4311e602240038b3d1a72311c1cd80550da20eac5818b09013a1ebc5ed803512e20c9c5728456813b075440b8c3d12e6027204dc2590012066c06f819b04b200242cf80ff166214a404d881103c204840e640df867606240c581cd060a044411181e1132e30ca06dc19b18b1033e5a089c71586298464f8c4d062d01565a1883d0112001c47987ad0f3a2f6c01a80df15ca1e743d68b43161a2cec59e83ab060615444e480db188e0e6c09c8d3904b20024479879116062c246c4846908fe14346008d57048208fc0888bd7019e01542cf8a2712a9037e5a0826b103a120c57d40898f5e106202ac03508ae03cc3448d2703c1001e01a80070b6e1ebc3d2864e800f23cc57287df0cda20f43cd80350246)) (q (ReplayFast.packedGroup 6 0x9419e828316e606b400081390c4636b401e857b0b36016c69289610db6169c72e8e4904d63c6c02585af1d323aac6c08d990dbe017c3388da7012a017c6d2803d0662009419e828316e606b400081390c4636b42bd859b00b634945a1804b0b5e3a6475580371d9601bc3418432812b34d4074866d1a3a15a46e086870516087c4b680a311be3b2a02fc03d1c92351c65a8b5b18b6063c6c08d990dbe0cc4012833d05062dcc0d680010272188c6d6857b0b36016c69289610db6169c72e881d04d63c6c30a8b43009616bc74c8eab00be2e0401b846d1d9601bc04a8b8108da25842cd8b430506370402c89091792151c0ac818c812b32e4051821f1a521f9c5e98e1f03b1017e01e8e491a8e2d6c62d818f1b02366436f8331004a0cf41418b73035a000409c86231b5a15ec2cd805b1a4a258436d85a71cba09ac78d86150b5e3a647558d35139603a42b48095132a247c76585f101461e3402f40958662009419e828316e606b400081390c4636b401e857b0b36016c6928961139609bc530881d04d63c6c0258a330b5e3aac1f48a63022e27140c683711c3e3b2c663827c80df09a462d8d47031e36046cc828304d63c6c5b986151342247c0a385f119d601bc65c87af1b8101be2d38e5d1c92351c5ad8c5b031e36046cc86df0dd635bc54c88c316d6157438e86fd04ea0a4c5528c551e12242202fcdc1043d016e1988025067a0a0c5b981ad000204e43118dad007a15ec40e8b4300960eac234860d17f6355c03589fb022e1dd40c686450d8a22b444d8064807b0cf4141802516e606b400081390c4636b42cd8615072e016c1a881d104ca2d0c025803d116611a44588bfb00bd00f604a8025067a0a0c5b981ad000204e43118dad0b3618541cb805b03a225941a88259182e27ec04d87910f5e2aac037803c813700246c08d4705a6305c69a82611bde36641988025067a0a0c5b981ad000204e43118dad0b3618541cb805b03a225941a889fb012a1b6c1358f1b009616bc74c8eab1b821a1c6da8cb91b2a35bc42280cd067a0a0c2cd8b4300961a1c59a8d951b8234d412c80090662258c1cb81ad04d63c6c5b986150c4628cc74c898f12fa026c04b8b2300de32d45f0892514b219642d588b71556038c2f5815f09ce0c7427088fd00ea27bc78440cd9d962d0c3438d951b82305c69a8009146616bc7558cb517c216ac67585eb1462230c5b586851c2e3804784813301f613842674095867a2dcc0008025027206b4141826b1e36188c6d6859b0c2a0e5c02d8265012a07444b2804b0cda37a4338868704b209cc0bc86b50235025619e8283035a18541cb805b06a20cc40e88db31686351c02585af1d323aac44f898b113a0e3417783af00be19b43388da51b821a1c5b6845508a200246ca8f091a6a157c68e8d8104c2033413b82d31bde331c2098db502ea08e405a80799ade1a3c03a405f92ca0a0c30a80590d0e2cd40a48dfb03a9016660d87d9014a1b0c0a086dc804b21440124031982627ec0cf80310faa06dc5e586c514de227449a40318a5621d43d186c303aa29e444e856702a6256a012c54d00b219bc5a1833d00be153402c804b0cde2d0c19e8b73050606b41cb881d004a0e5c2a6804b0cde0cf414181ad1b6236bc6fa805b02ee08ec5b2846d1702272c3c68786804b244412c82490f0e298429b81ab004a0a8c64e8df502ee08ec01889fb064a06842b3830d01c6297202fc07912222e043ec846d028211a402f407994c214dc64e819880b319bc19e805910a21534145887514c214dc0cc405f90c208ec192405980ce01a4525828b16860cf45b9804b050601640d6805f072e016c1458b4306620cf45b9804b050606b413b82890cde01e44c7897d00d622444fd82990c8a0754299853f0441017e5d78277051219bc02f854d007e0a2c43a82210a6631f202fc38d1bea0bbc4db823b182615346e487950ca611b402f80ee80f319bc1cb805b00960cf41418059035a0e346fa8177047615346658dc90f2a194c236843f00bf0fe41fe805f0a2d012e0258079055a2cec6628171054e00246c0824d1b822cf419885af1d323aac19e81ad107a242404a81751a6a05f407d82391c9218d46b789b51d5616bc0048cc502ea37046c08d3504721f444618d47167a1f9c78d859d050600041a889a313f606a40e280b70c8a06cc1398c63027102de1418b3d0b3a0d4466286d91ad628947658cb516d60adc3428e01144204ca025c079054e2cec12c8b3d0b3a0cf41418331035a2d040738965016e2d0c41e8b810fce344409e8e2d08da11a4025863d03662f8c0b4830f1ad6141407b89d4816f06b459d833d167a2d04073896500f20a0c000883d035202dc765898f1306368403140b79e120cc474c82a71b8200246c08cc51a6a0ab441e8239035a2cec19e8b3d1682039c4b289611a8e09643f380791e360a0c6ca80b7050606ac0a880f0816f06cc62f830f000603c459e86d91d5616bc0048d81198a05c41268d35041e366465c817d0c6a35bc3048cfd110219c46eb81b5196a141405b819d00ea2d2465b41a984b2066c0a880f080f30ab478d82a7167609646628171001236041268dc1167a0cc42d7833d05063a647558001035a01e448482b080f32d047848b7317f206a4073861702c219945cb824912ca25845a180950ce2) (ReplayFast.packedGroup 6 0x2d0a0c6c67303190abe15e815e831b087c0af401f9a6a063200dc01f00362d04157874685ab2cec120868685a319cc2d44195806a06520bbc03502ed001e01a8007168908ce01a8232826f00d409b4055806a0152113c035044d0b3e01a8e0e80fb00d403e4059806a0162072c03501c9066601a8198851b00d414641d9806a0762029c03500a5081e01a820683df00d40f740ed806a03b2081c03502062d12015c0350055059601a816482c300d40b04061806a0182031c03500c501d601a807481df00d40774283806a0a0a08fc035023e2d120bfc03502fd056e01a815a859b00d47174047806a011a165c0351c562d1207dc03501f5081601a8204813300d404c8b44859300d42b58b4481b700d406d42c3806a385a160c03518950afe01a8e0084f300d413c42bd806a2fe215dc0350ae10ae601a8b10856f00d46c142b5806a2a5c5a24273806a09ca138c03504e109b601a826c84cf00d413341c5806a0712159c03518e62d12132c03504c90ac601a87e316890ab601a860e837b00d40de4263806a098a07cc03501f10a9e01a851084bf00d412f4255806a095211fc035047d08f601a823c847700d411d42a3806a36ba11bc035046d08be01a822e852f00d464c4293806a2de2115c03504550a1e01a8478845300d41144223806a088a10ec0350439080601a820083fb00d40fe41df806a077a0e8c03503a109fe01a83de837f00d40df41bb806a06ea135c03504d509f601a8dac831700d40c54189806a062213bc0350a41060e01a818282db00d40b64155806a055209cc035027104d601a813484eb00d46ff4123806a048a090c035024109be01a8cc2820f00d408340ff806a03fa079c03501e509a601a836681bf00d406f4257806a1972067c035019d032601a80c8849700d45b94243806a188a052c0350149027601a809c812f00d404b4241806a2bf211cc0350c2908b60d5819b0e9905666208eab02b1088674c87d10369087e7558dce841f29fc59d42039bde098412b8d3482b3360410f89c10b4e05620a4ccfd029103ae0b8824d1b3236dc0758072828f34d41668569028e16cc616860909c9051e6c0814683972cf45d58b7683630d7474c41ad8b3a26d460981b1035a367a034cb3d100a01a40938baa838736546a3892d1b6e30c46f540f78336092c5a140d19e162d045c38b9901a203da0dbc08b1aca272c1378a80836b16bc15f41b38fa22b420d4ceab02a5067e33985a8832b19743cd8bb7050d063e2d78ad081133a64044418d8c120b3a0bbc919126618520b4c30f0dba151c4678df082bf2dac342812c81af035c59e41598ce6373a0a9c5af0ddd04b67858b411e360fd4096414f909e0fb20a4c8450281051e69a82cd0ad237f200bc19b012a295c00b81110579050666f86090ba904ee59e8cc714660b3a09bc123026e1852095cb4b025504b638e812c82571c74095412d9bba03da095cde101ed016632e805916f1043e0968b3a81f719744da827e815b096405640f7840600d437e4091932a240a047c08f011602444db88068087243402140ef8506053a06dc0db0edd039e3e48b4281cb1f74121408184b22fba034c069010100ae0158b44819b00d412040a380122d5a04dc1a70c810256004850080f3331c05f8cc480df00246c0856d0499015e6c080e480972fdc0e14039807e31a2018c83d0c120cc419e8039047639746a3802516762d0402585af1d323aac0008b4300623694336844b089a37043438d350012169c13082731b0237bc2ec86510c8a36640be8f1b094232e47658569043e028a018c331067a00e411d802516763c2c5a0804b0506015c0d6803108da37ec03c89b7135226cc4d28023070226840378095168606bc61d809a812b0c3c1e580951a4901e611d8b4108da37ec1fa8b430c12351c59d8f0b0b5e0a0c74c8eab1826201c02989e51876387c04d8dc10d0e34d4663844b0012365413086ed02ea33f40ca83e71b02055c6db85d51b7601e2018cb4306620cf401c823b004a2cec7858b4100960a0c00081ad170218ec1bd844b013603344db8c13100e27ec2a38dfb13ae14e46b2889d10a21a6c01882650a2204ac52540cd835a0cf41988b3b0c1a01bc11d8283000204744288139019a08ec14185471bf614e447088a3113a0fa4018895b12461852066c30f1116349445189b3134a025204dcd471a6a09846f787330b4e39243048e5d0b5e3a647558a5b035e387c1fa8dc10d0e331c00483e51b2a05d467e81951b021bac2ea8a9911fe270434788c318d601d464a82df1d5e3c6c0e582251745025645284dd0d8a041c09183f680df08ec14186450c960474525859b1a4a0c3c6fd88a3113a099201ccb3b00960eac01c860d00de1f64336833d050606b411d84c500be04744558dfa807301bc012833d00962cec02b81ad1bea2bf45bc84bf16862cec087803880df3aac1988e990b5e37040048d811a8e0b4c65a8c5b1b3232e40be804b004a2cec3438d95108a28cc5a087ef168616ac2f586351ade0eac785833d035a0fd43828e2508d23924338860d19da1f447248dc1050608ec01e853900be296c02d868f14ea288478d822c80bf0474453888a80b7191426286cd0d8a154445c88b3142500f61f4803d1bf6205c0ea8cef027500f64558898804b2cec41e80091a8e063c5ad8c5b0662)))) (q (q (q (ReplayFast.packedGroup 6 0xae0a5847e80272cec00981ab04b209a412485a7002a37040168151024a037c07980b91a6a00e411d8a4b098a3b2c04d80c51e1600246c08d471ba2392416982611bde24b436f8cb90bfa397462081a916963a6454c81b516d600aa04dc3ab01220472015cf0b168239240048d810c1208644e080890581004e01680b9002619c40a5802b01aa14dc76582831a6a08ec4288119167608ec141828d0472096474c87b102ee0b2c04d82e705b5046608c83ab0122047401e857900b5046678585a7001236046a38dd11c920b4c1308def125a1b7c04f85fd1cba31040d48b4b0c122a640da8b6b03de04cc39482191b8201540af40d59676052c7658283051a08e425f80091682096408c803105e225245588e99024a076c03885cf03c2073c59b81110ce216bc755828304ee00246c08d471ba239241698d3504c237bc49686df051a03542fe8d6f055e06d454c83ab08d202446768d6500bd046659d814b0b5e3aac7658671001236046a38dd11c920b4c69a82611bde24b436f8d95108a3c2c146828318de1b9c11d86af06fa0dfc0228e99011e0e6c6b78b4b0232000405d87d90fce37046638cb9053e1ca4110813316d607ba08ccb3b0ce20a3412c828312922ac409281db00e22c4c1e18dc881ab00246c08d4705a634d41308def125a32e40ba8dc1017f081466340bb84760a3414184c51b920474445864b1bf6073444e8264805700e459d4013802600e459d4013967600246c08d471ba2392416980b91a6a09846f7892d0dbe36544228b4109723c2c7658013059600c431e8e991d5631bc697837d088616bc37383af1ade157c5a58d41153206d45b581ef02661ca42b4814080272cec12c817905060a3411c8123097e02e40048b41097200b44a4825113e2093c144863d088600ac59d828900aa252476580091b02351c6e88e4905a634d41308def125a1b7c6ca884516820964304801300e2026c2e785af156a15a437b8dab0e86337c2fe80788057071c5c581090ca6078c01587550b3e08c450081f7074e03540bf8a79076902e65a0813d089a18f204fc0091b02351c169860904c237ac4968d95108a15a43a140799d563a641108d6f02bd00be2a38e0c805b20f4017809f048200b405c8cba805b2cec04f802f05fe169c59d80091b02351c6e880bb1c9209046e083e5000a0b4c0a6842900f205c40e18cb90bfa096412281ab017e05e442789950b5e038c06e8a330c12365401f8037005a34d414f853b042213842fa8d75196a0b6410a8dc31e161a441688cdd05be04640a38b3b177609046e0884f1a8e28cc0048d810c120a0c6ca889b112639740aa81df0ac6025c68984ab023e04b20a3c37910f90466427828306f221040fd88cf023231f204fcb3b005e0bfc05d800501c603740a68011001a0a3412c82cf02f2027c59d802f029a096405c8cbb0aa205e40068011059e0a3414181fb02f60464025409f805a14ec04f8381047626dc05e89fb197634741bc81af03f2014c1928bbb0acd02ee59d814d0d7a02ec05c842904820bba063c24b051a0a5c03f8160805f053423f8011001a0b3c59d8283005e08ec179814d04b205e44b680b103f61bd476540b19676053412c8179050625b411d828d1a4a25840ea80b10c7a317c0c18f1b166a3aac0048d811a8e0b4c2d78d9503f611f4233846111f215b462d8e99038621140bd8b3b001236046e88e490dbe09646ca8dc1172e32e40ad8c2d028e36a422981c1156902c659d8033072e2972017cb3b0b3a331c2cd8e5d05e6053400881d7001a00bc16780c71676003400882cf00722cec14189a9029a09640bc81fb02aa08ec04b82f50206096c05840c79d9609fc0b28b4105ee1af411b82ef018e10a217bc14d03f62cec0a6825902f218f450385a71c92003400882cf005e1674663859b03f21eb44238dc1044e098c17b82dc84ff2cec0a6825902f2003400882cf001236046a382d30d9624b46ca88451ba2075c146829704fe2d045b689091c9234d40ba86df19fa17f410f829f028237046d582110bf619b43988b5c82cb0a34141824b02ca032412142f7827e2d0216ec0091b02351c6e882d30d9624b436f86eb0c1234d40ba8cfd188206a416e41f9967608ec1468259050625ec6fd880703aa26dc0028817012207e217acb3b029a075c14186bd16de15441da8b410c960592058cb3b1352090412c8283109e343c05883ec83f30fa40fc81d285e711ac3e942ed8ce23892139cc9d0c8a09ca167cb3b035609a415041499d56169c72e8d95001236043588e4904c209346db86df0dd635bc785828d1a8e37bc4228d411532230c0af88c1059e331c0a4872881b3071c06c40c58596026e59d807b05e2071c40180c50135005659d8013002a069415042a9967609040fe803f051a26dc1bb841904c607340ed8265106e0aa44a482a085d32cec3b18ba885cf06bc640421f9cba23447658e490b4e270433985a9043e057a172c46917010abe13a82ae846f19b40d7824104672cec225823705060bbc53d823b011e2bb2087ca6104c60a0c11d8233103a0c3c19281d51a4a023c2cd880f021d0b760ac815e85972cec00880150d5d05b641a816d039a09d416588a510190b2e6e584650cbe22a4508406d80da2cf42a482ca85b7252412442d79af22cea120c2d7048231a216bcb3b007e) (ReplayFast.packedGroup 6 0x10940d8808f0dee1a3a047c7051462063c03a4089886a2d0c2368469000a07d411d86f481032cec42d8b43000a07d4141803f0a8231f203ecb43029a01944a489a9051a099441b878880cb2cec02e84bb096a090412c824905122cec1cf8db3022a0ca2009cb4300262d045b78b43048200140fa8283028a334463e405d850600140fa8c7d132a213c0e488cf0816097460f404f834a052c080403b9676002412c81a7007501365a184691c4a380c1fe403d96760a340e380311376061440f8d1503d208d201dc071009d00160028b42807300c463740378496207468a402d967600c45bd402b851a0a0c650401f9996153413a400b8016007a009c28d050609ac0d58b3b0482004c12c812501b629d43378ce480372cec12c82830016381c6fa8031048200fc4a482a1024a05440ed81fd098a31f462982b100b9004e0a28285085100160168005002600ac00f8241006e112c00d894900620aac32b83d907c618ea00fc44b1b4a007a01bc0050056112c009802d006e369400f402b967600141cb802b10ce21b401682591682092c01b837f006208ec19289490c8a20040928a6b037e0b2201bc24b000a00ac437886d10d600b41468283006e00e44db82a911220c94131827280732cec01b8241002a00b40028397005621bc436886b051a09641c48391006208744a48151193a0c92015c013000a00b40158b3b000a0e5c009802d04b2112c01c8a611b4a007c4ca825f138a213c4424039800a112c009802d1b4a007c1208b3b000a00b400d894900620aac7038c0b0cae26dc41b814e80572d0459d8259072e00ac1bf80311292049411d8283051a0bbc04789b702a2131444585471bf6383423680e3197a00be1a581c680572cec1cb8259132a097c4e28a61110a21444c580c6803f2cec225839704b20dfc0188a7b046625240928b2680372cec002801308963694004801b09720e5c146825905060494124803b03a601dc04085cf05fa0c1c02683d903ba2562009c00500172cec1748a0b006209045bd4005907a2cec01680091b0236546a3802b007a001414587d90fce1f543f489111b822c6c6638d35053e00c436580b502ea33f40538b3b1cba169c0048d811a8e374472483e50dd617d44e0819f006201142d7828d04b21824755823b02b2002c2d3828d0506213c76582cb01122dac2ae80b8801704740578a5b119a1a3c64a858d1d5e0bac2ae80bb168e089476587670072025c6ba807d0259001659d800b007a00ac2d38e5d005a00246c08d4705a63744724828d0506017c5a08eab047600142cd896d0026089c09c8182802734941928961061e27ec62d85390a8e0684484892d0ace2a8c69a86df01c63b2c04f86eb1882054c47c815f1d322a640da400584760a34002884d1496211c3258dc91826229445183b4800b2cec015802d007a002c02f801304762d042d38e5d001236046a382d31ba23924519828d04b218241418d95000a08ec146864b0cd62f0414c8dc9098a1b4436986cf102e304c41388c912c2196c1e581a30326154a002c1cd000220441138127105a0c644a48cc70242054436584c5108a24b419286df00ca0fb43758995196a083c3a18005043e052c084801f083a16c46fd80a8800b2cec192802d051a09640e3807101660b8c17f80e30152001401740bb851a0a0c05cc0d1057e09ac78d40af80ca2f9c1f640a7932a28aa04dc325108230644d089c480bf0a34141816503b6166c4b68d2500b72cec530881d061e045c49088710a7203b40dc8031038d002e01e800b16761064428866f0a6e0a341418a61057a1ebc0cc8c9d1b7a1312005cb3b0b5e00ac0168419007e3b2c01e85a71cba00246c08d471ba2392478580130f5e37041f286eb00160a2c3f38b1b1222331c165803102ea0a7c74c8221008a06cc4e082df16d60a74044805a80172cec11d8e5d0b4e00246c08d471ba237041f286eb002a2d042d78419007e3b2c2a68851051a18241418ccb02362a7469a800b013e0864178807880b72e1c15d403d967600ac2d38e5d001236046a382d31c92096430481ab04d203cc06f80cd024a05446e08203149634d42628db5125a32e462081a9007a098c18c80ff002500f609c85370832153410c8199007e332c4e08a611d960632015cb3b04b200ac0d580f301be04940a88a4b098a08ec04d402b9676002412c803d097e092c00981210056076c0d38071024a05440f0823b098a044430f8a4b013500ae01e802b140e20fa015cb3b005a0eac048824b002600ac0e3803118de00fc20c8983020e000414682830476042c17688df0176016c3ea894e807b2cec01683ab0122029c146802b0fde364401e83ab01220a341418a070af236940d0823b00b6017a01ec0af017200b41d58091014e1fbc01580af103e20440628b3b0756024400482590506076c0d38071108e04942e7823b007a14e408240c5838e00c44dd40b9903e204405c8b3b051a0eac04882590506076c0d38847024a08ec692803d098a14e426e40b9838e00c4163866918dd02be59d802d07560244053828d005609643ba8a6307d214ec05782ff01ba02e40d3812502a207e205cc1c700620362053cb3b051a09641418b4104962074530811714c60fa429d85370ece02bc05380c7043a088c17f8129000a03fc13e81d501ea18bc59a815d0761)) (q (ReplayFast.packedGroup 6 0x2cf43f3800d00220b3c141859d12da0762009cb3b0116001459e87e7072a2e84129400f829a11ac240400b9676001459e87e7050600fc5d9806080032cec0028b3d0b3a09643f3828d00120a0c00582410efa368c01f89ad002a2ecc1d6812f1a8a19140d5874f132e01b4031800102de05ac0e380710b9e3534051400b851a001459e88c116763b2c0028b3d0b3a1f9c0048d81198a05c4126828d05063c6c0058dc1002a003c2348cd51d3216bc41e8d470d960714496817d1972004c000802d006226ec7248c85103e18ec5c085fd140e0a7c6b7822100f2006412583cd1a91006601a80b680272cec002883d167a27c433889b5000a2cf42ce828d0506254c0e88351134627ec45888a0801f002c0028b3d0b3a0a341418d25136a0d4400786450fce07145238c5f000a2cf414189b50b3a0a340058d2506a2003c322828d000a2cf42ce8283136a0d4413387e70db2004c0ce85ef0a8a152c09c826c80272cec6ca8005198a05c40ab80091b022cf465a80eb0016370465c82e11722006459d8005167a1674005828d050634944da8351001e00546e08f1b1d961f9c0048d81198a05c41268d95003603fc4b688550db2317c0ea80c3112a214c2a28cb50ace01cc075819d02fa32e447c8e990b5e004c0ad81971079006e59d828d000a2cf42ce8283136a0d4469281bd1cba002c6e08f1b1d961f9c0048d81198a05c412686091b2a04c400d81ab01be1cbc3328295172e2ee46d58d470d9605d405a8d35053e19c443a85ef0a4a36d434788d1196a1b640ce8c5f1b8e32b40a9832111f234ec023401b96760a340028b3d0b3a0a0c4da83511cba370476587e7198a25b442a8239057a317c0ea84bf0186225442985450ace067400d89d902c60d2c3bc830b05b9006e0028b3d0b3a26d43f3828d050625b442a8b4118be397400a8dc11d9633140e3802d1c9220f448482dc8033005478d8ecb051a0a0c47c80131d322a642d78d6f036a056c0af81970416092c0778e2d0485004e59d802d072e00ba007cb3b000a2cf43f38283045a044c3328b970ce23722005c005167a1f9c146828304d208fc4da8267025e1ebc2dd8bab02620a9a002c83d1676003c00281f5051a002c009828b0fb2347458d8031008a0232009c0130016194441a8a75000a07d41468283056a06fc665801f0a8e153450881d508ca05b4452866b0085004e59d8259001e004c0168949024a0a3400588350506008c493826501f2194453a8151003e37240c38a1080172cec0048005172a36546c08d4705a636dc0078eab1686004c76586b1003a00640058f09006e37d40168a6b003634d414d82611d3237bc2d788451a820b845c88d6f007a06d45188569028100de0058b4103fa2cec530800f1686004c00281f5051a08ec015801b00b600c40c4837e80572cec12c81db00e2292c04d400b967600240028b951b2a36046a382d31b6e003c0098ecb16861ac412c810d009e04f469a82611bde21146a082e1006e004c005802d10a200aa005cb3b1b2a00246c08005172a1ac46a382d31b6e2d0c027813d1a6a09846f788451a820b84086800f00263b2c0fa828d04b2252400d841d007612fc005823b0b5e392419288510bfa050c03c8569028100de02c8eab00263b2c00281f5051a0a0c1658039005a00c474c8b911532011405385af1ade06d4445803702bd01664a4801b083a076c00585af1c9217f402c81fd04fa1b9202cc079185a05046e080bf19f9013e59d8b43000a003c1418b6d009e2144015801b13e200ec13480ab0afd013e59d8b4300262db46eb825902f200140078ecb172a013c00082cb121204e474c85af1a6a017c0a4404f96762d0c0098b6d0b4e375c72e8d95001236040028b950d62351c1698db71c921b7c375810d001e3aac76582591292006c4f8841d03b609a474c85af02ca35bc102815f198e06d436581fe805700140fa8031014e08ec08e400f96762d0c0098d95001236040028b950d6207d412c800d03ae003c008814d00562d0431e883d027e11fc503844b1a8e34d472e8e4902f20b4c13085a71b6e37bc36f88450dd63504027828d050620d43288ccb056a06fc2a88547064a0acc58e81d50302119429d88a510fd013e10f8569028100ae14680111686004c00682cf05060af40a681d71d9600140fa824b02ca00ac2cd883d061e375c23e8547016211b402780bd08521eb402c404f9676004c1778381134200de40e811680272cec12c8241002600dc124828b050a2e5c3388102806f004c01b884f05060a3402e84bf035608e400281f512fa260c4218c7c807b3c6c027403796762d0c0d2828d0506017425f81ab034e38940a68239002611a4676800503ea36441d5898b12fa00f401b8b40809f2dac65b82c28037013c0e34013848237040028b950112006c347808f0ce2004c032807d035602040b24013812e3c24009401b968602240a2813d001236046ca86f6802709046e08009000a2e546ca8d81168602240a28d4705a636dc65c813d1a6a09846f78845185a006400e808f196e05f431a814d00263c6c00d8e990c1603040c78074812f2d0c04481450896068400281f5050631f2047c2411b8200240028b951b2a36045a18089028a351c1698db7197204f469a82611bde05f44228c2d0c6a004c78d805d003a00645a08f0b0e8e) (ReplayFast.packedGroup 5 0x740128007167600040078b41003e0ae46e08028800f17d46e882d31b321b7c2fe85af103a200457b80171d323c247558d6f0442006c01e8a170f9e28640038a1b09b22fb427440298d0e331414f402580022cec002800f16822d0c74c801f1a8e00246c08dd11c920b4c3048d3504c237ac6cc86df0456092c40e819b04b23c2406781351e36375c07485fd00261f440128e491d32003c5a08009003e351c07487d10456298430481db059200a4043802a804b2ac416283f1054a00a437080250492024c1be4029800a2cec69a800f1682092c40e801f1a8e0c3c65a8201040e04ea008c005167600040078b41103a00240cd8259059613b443b8b0f005e00a400882550436093c15b841b03e207b44d8403194d6003c115802d000a2cec6fa82ef136e2cf40078b410fbe09e4033807f0a9e035a016cb3b000a000400f8df5033609640a882ef04520c5411d828301e200b200ec0011676003c5a08a61033632dc51c81eb04360072016cb3b000200b40cd8259049208341048a3b168500be0008b3b0012066c12c807b06ae0792016c00f050e2d02007cb43000a2cec0008c35005a0ea40cd8259001212e423481730c76120410b800f00e22ac41628401077a0ee40f3402d80022cec00f8259033605445a185f7000d00a60028b3b10ee0cd4558401f967600045a187968033153c0fe826703950036006801904ae0a8a00cc005001a09c4623823d1342092c10e806b0cda00641728b428033272c3c8400d800a00341d58458801b001459d800116822d0c25c801f001a11a41488c3501ce085c12c8095003200a40388b330a1a2dfc0264029800a0eac1c08b3b0002012406e8b4116860eac01482c50502021416b4029967600041c7804901ba0a4423484b907560fc4202831b1a5a085c014827a803f0eac5a1866d08d209bc12b8d5701223624719892f0fe5007603b81b68037030400940199676000412c819b0b9d004e005818f036a04aa008cb3b0002066c150400f81c20002006c0011676066c5a18007001a19c45cb87770f5a19dc3d5867903e62cec0008269033609640048283037609ac1568b410b2e0282006c00116762d0c00387970bed001e59d8001167a001c343400b9d9600160008b3b0482096400280f705aa0262002cb431676213c01f81df00022cec1208687135a2cf2000cb431d560004002828300d100060008019000200340088dc1059e002c7658005167a1f9c141859d12da062c0a6808b14a6004c00780008027194478d80131d322cec2d78005198a05c40048d81049a070c65c86cb02fa2cf436c8cb51bae065c0ad8505072e00cc6674019800a))) (q (q (ReplayFast.packedGroup 4 0x13146e486d100420c9441388170096196c1068209081a0ffa00bc00b00022cec3ec809d014a25944b1895f12ce020c00b80010b3a26d453a846d04ae194c3228ac1183a03ea00bc2990dae1b7200ac00b0022003c53787d9013a029459e8505002a258c0b3841700a1005659e859d04ae0a0c6924011967600043cb400f801e002c00082570fb20a0c6fd84c500a60c3c4db8d250e96167c424400f80022cec3cb400b967600040068dc100162d0c3cb8d110051002e5a1800500022cec005819b002a2e5c0a686ae801700040cd800b116a2d0a005cb3b048e00240058007001a000400785af04ae3aac74c819b00de09646e08b431a221a1c5cb82490ce2080c59e8cc5051636d40ba8d6f0cf606d45b582cd050608ec0d680f11b921cf415e400f80022cec0cd82590cca1a1c1228249167a19c41458a75136a0652006cd81048d002672e800780022cec0088b43000e34440078b4114c20022003c0011676003c5a0800d000e00643d940119676001c12c839500f6009a004cb3b001e2d04125823d04b2001c40e8009001e2d0440e824b000e000c187896506ea26fc01680248013062407e40079686001c09e8dd6800f000459d800b1686003c5a08a610022092c0048229003e351c07480311c9236043048d3504c237ac0cd825902a2) (ReplayFast.packedGroup 3 0x37bc6cc8d470022015a00ac00116761e5c5a140119a6a15a2007c9b50b2617e42f74003801619b4000800b001e29bc052809d002a16844b0895f12c625940018b41002211b43ec84c506922fcc6e4830f0e6a06440658aab1701004e74c8cf9002500560058b3b0002000c5a0801104ae1f6400b800b05721f6412b80c90029005e011823b0e96304c6e440158002131411d874b021e022c6e440038016000459d8015001e11b453a801104ae1f6404e80a5047600644b38961002e020c26281691b920c3c07186530e92000c2868ac107fe26dc106821301a5006653a846d00162cec00087d904ae1d2c14c823b0506)) (q (ReplayFast.packedGroup 2 0x16005800d000e0024134822f0b4e392469a8261049a1acc02a8f1b0c12095c6f781af0cda2d0c07287d90006366400881371b7631040028b3d0a0a153c3d1800f051e03ea002cb3b000a000442b814d015a004a00acb411676002c00a866d04ae2d0c225802314f60a0c0204011848e003469a8261049a) (ReplayFast.packedGroup 1 0x2d0c005800104ae000c149400184962d040008b43027a113431e4001802a3c2c5a083f51676000400287971685))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000a0a0000080a0001000000004000084084004000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000a0a0000080a0001000000004000084084004000820000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000a0a0000080a0001000000004000084084004000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 74, 86, 91, 98, 103, 122, 156, 173, 175, 183, 205, 207, 213, 215, 234] 0x40000a0a0000080a0001000000004000084084004000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
