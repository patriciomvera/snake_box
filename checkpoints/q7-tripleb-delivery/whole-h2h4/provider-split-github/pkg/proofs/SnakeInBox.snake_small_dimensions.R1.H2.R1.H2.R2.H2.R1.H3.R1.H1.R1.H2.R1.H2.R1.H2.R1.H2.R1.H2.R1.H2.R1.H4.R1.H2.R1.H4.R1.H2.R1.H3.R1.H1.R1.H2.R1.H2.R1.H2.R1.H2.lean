import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14b8e6)) (leaf 0x1e62ec59893)) (.fork (leaf 0xe61ac33863) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f636c6985b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15787e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf21a432849) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744a81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1706d929e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xde1a433827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023846e8d1)) (.fork (leaf 0x1722644a889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x19e32c6384f)) (.fork (leaf 0x108177) (leaf 0xce595242))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1da1b42682d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee35c63897)) (.fork (leaf 0x13a2344580d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x165ec4586)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ca1b434865) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1d432855) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21b43584d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba35462855)) (.fork (leaf 0x15224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1538f6)) (leaf 0x1f22e45a839)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c234467851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1de1bc3382f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1822844e891) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0x12b826))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023e460881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14c868)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd219431845) (leaf 0x12222408809))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d232463889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2b9)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x20220430841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee65ca)) (leaf 0x1722dc4c839)) (.fork (leaf 0xee1bc33827) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d62ec568ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1bc35867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1822844f89d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc48831) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14e86c)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1dc39837) (leaf 0xca58d240))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1da1b43584d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23a472869)) (.fork (leaf 0x17e27c4d897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623c45883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1558fa)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe21a433849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45682d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x10e1c5)) (.fork (leaf 0x1021c436851) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be3746d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x5602c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x161ebc296)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xe619c31843) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2744a893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe618c29833) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d61b435863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2f45089d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043f879) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xde19c31827) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x10613d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021e43a859) (leaf 0x122894))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21bc3382f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15e2444788b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc54831) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x168eca29a)) (leaf 0x17e2dc59897)) (.fork (leaf 0xea1b432825) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21dc39867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1131a7) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be2844f88f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1de2fc5782f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1548f8)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf21a433865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0x10a16f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c22844e821) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1a224446889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x85)) (.fork (leaf 0x16e2d459833) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 52 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x164ec2582)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ca1d432863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b234464889)) (.fork (leaf 0xfa1d439855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235462895)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1528f4)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c631461883)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844f899) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b454831) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x121812))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722c454889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1b43282d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21a433829) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021f43a83d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f45682d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1cc31833) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6585b)) (.fork (leaf 0x13625c49883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd619431843) (leaf 0x6a054)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1616bb296)) (leaf 0x1ea2d459895)) (.fork (leaf 0xd619c31823) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f636c6585b)) (.fork (leaf 0x16a2644a893) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2b452825) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21a432829) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1508f0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22844c889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021e43b839) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2b45588b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x10d1bf)) (.fork (leaf 0xe21bc3582f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2744680d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1686c929a)) (leaf 0x1722dc4b837)) (.fork (leaf 0xea1a432825) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d636c678cb)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de33c5786f)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1b435865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15226444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e6f52a6)) (leaf 0x10e1b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e234467851)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x10116f) (leaf 0x11b806))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227448821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1b235c4c859)) (.fork (leaf 0x14224446889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x20238460881)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 52 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1646c1298)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ca1b432863) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xf21d439855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2bd)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61ec35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3646a855)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1776e75cc)) (leaf 0x1822e45a899)) (.fork (leaf 0xde19c23827) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec3983b) (leaf 0x123816))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19631461883)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x14227c4e821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1822c4568a9) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16bed029c)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d197) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de344678cb)) (.fork (leaf 0x1ee1dc39837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722a452889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21b42682d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19626c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1857032aa)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d21c434867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43d875) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2944682d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13625449883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce19431823) (leaf 0x5b036)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1626bd296)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xe61ac31843) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc31833) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1131a5) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2b5)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d61bc35863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69853)) (.fork (leaf 0x2022043c861) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x151872)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce1dc33863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e434859) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023045c8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14227c4e899) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4888f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c457831) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1696cb29a)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a453889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x107147) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x128820))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x181efc2a8)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd219c32829) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da39471865)) (.fork (leaf 0x17a2844e89b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1021c437851) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16629c51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23646a899)) (.fork (leaf 0x1a228448889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x15b6af55c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1656c3584)) (leaf 0x17e2e45b897)) (.fork (leaf 0xea1b434865) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e2644b893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d236464889)) (.fork (leaf 0x1ea1d439855) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3646a895)) (.fork (leaf 0x18628c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17aeee2a4)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c2782f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c22844f891) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1c23646b859)) (.fork (leaf 0x12223c46889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10615f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x116a2b)) (.fork (leaf 0x1b22644b889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de37c688cf)) (.fork (leaf 0x105177) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102151) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22e454889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1da1b43284d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822c4578ad) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21a433849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744a88d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61d439833) (leaf 0x11d80a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a625c49883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x160eba296)) (leaf 0x1722d4598a5)) (.fork (leaf 0xd619c31843) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1578fe)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2844e88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x150870)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1bc34867) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722844c889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0x10a177) (leaf 0xced96242))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc568ab) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21bc35867) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x129822))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc56831) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 50 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14d86a)) (leaf 0x1722dc53837)) (.fork (leaf 0xea1a432845) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3746a855)) (.fork (leaf 0x19224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17def42a6)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e234467891)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa324628c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1c22844e891) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23646b859)) (.fork (leaf 0x1a224447889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x2023c460881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 58 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14c8e8)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xea1b432863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a232462889)) (.fork (leaf 0xf21d439865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744681d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1776e72a2)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1762744d893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x108153) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c22844f89d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e22c457831) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e8ec)) (leaf 0x16e29c4b837)) (.fork (leaf 0x390360680ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be35c6785f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678cb)) (.fork (leaf 0xee1cc33837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a452889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21b43284d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239464869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c698c7)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x184f022aa)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe21a433829) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d2394628a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2b45288d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1151c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12e25449883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce19431843) (leaf 0x5a034)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x161ebc576)) (leaf 0x1722d452895)) (.fork (leaf 0xe619c31823) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x102139) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x19231c62889)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1161ed)) (.fork (leaf 0x10e1a5) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2b3)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d61b43582b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043e879) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x173ee02a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2744d893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43a839) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023045c8b1)) (.fork (leaf 0xfe1bc35867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e2444788b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822c457891) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x168eca592)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0x1ca1d432845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21dc39837) (leaf 0x120810))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023c4768d1)) (.fork (leaf 0x15229c52889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11e23445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1816fb2a8)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219c32849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e63ac71863)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10e1d1)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45282d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca35462845)) (.fork (leaf 0x1021c437869) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14e29451883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x16228448889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 52 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1656c3298)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ca19431845) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2644b893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc32855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1b235462855)) (.fork (leaf 0x18624c41803) (leaf 0x12789e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a6ed2a4)) (leaf 0x1722d454839)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a631c61883)) (.fork (leaf 0xfe1bc3382f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1822844f891) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4780f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822c456891) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1a433863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de344678c7)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x121892))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1d22c454889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1942682d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3646b897)) (.fork (leaf 0x13a2444688b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1568fc)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21e434867) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b635469893)) (.fork (leaf 0x1021f43685d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61d439853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16625c49883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd619431823) (leaf 0x72064)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1616bb574)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1c61ac33863) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2d452825) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c69853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x172ede2a0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219c23827) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x202384688a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0x122814))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13e2444788b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1686c9590)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1ca1a432845) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b633c6588b)) (.fork (leaf 0x102175) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x114a27)) (.fork (leaf 0x10d1a7) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x154878)) (leaf 0x1141b9)) (.fork (leaf 0xe21a433865) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c48851)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622b45288d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x108a0f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1822844e821) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c23646a899)) (.fork (leaf 0x16224446889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 59 0 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x164ec2298)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xea19431845) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a815) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232462889)) (.fork (leaf 0xfa1d439865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2bf)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x152874)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1ec3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac2782f) (leaf 0x11a804))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1822844f899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 51 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1d22a452889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1b43284d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1962ac45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xf21a433849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021f43a85d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x6604c)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1626bd578)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xe61ac31823) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b7)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c698c3)) (.fork (leaf 0x20220438841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce19c31827) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021e42c839) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b45588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac3382f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14227c4e891) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c457891) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1696cb594)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1dc39867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a453889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15587a)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d21a433865) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622b44682d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1021c437831) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c629c51883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b23544c859)) (.fork (leaf 0x1a22c448889) (leaf 0x12c828))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4f01e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 52 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x165ec4298)) (leaf 0x17e2e45b837)) (.fork (leaf 0xda1a432825) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d432855) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe21b435865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b23544a855)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x153876)) (leaf 0x1722d44c839)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a632c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744c821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b448831) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16fed829e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xde1a433847) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1422644a889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3446788f)) (.fork (leaf 0x106a0b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622bc56891) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x188f0a2ac)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2844e895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11d88a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ac13642cd85aa0b3225fc2750fe21bdc37844b582721162256c7f1094b2df45b044a38faa1f6c23e44a184ea1bdc3a686f0893f24144e14497846631141164495974625c44e1448591222264603448396ce32f45b144818aca07340b8822888ff24ac58b894a88fb274c225447b94222834603447587720e7c232c34b069a098a228c4291356112e4eb826e859b0b3413144498a66111e04a81ea888703a4075826c887f25bc4b98266887307d461b81f0885704ec41a80950a7207aa214c9a703d226aa213c41f084b0d0c19f8262883f0b3c1bb434986920d1c131441986420c9c1364417a11242621b4c3691dc9104e1b48ee2881f0da4770440d86d23b7a203c3691db90ae615c8dfa880b0ae46fc4403857237da1f6c2b91be90fae15c8df285c30b846f643e985c237aa1f3c2e11bd10f961708de687c30b846f242f985f2373a1efc2f91b990f6617c8dca87a70be46e443c585f2371a1e1c2b31b7d0eae1858d6e874f0c2c6b64399861635aa1cbc30b1ad10e5615f8d4e85cb0b9469f439185ca34f2173c2e71a610aee1738d2e856f348415b82bb1a250e1e15b8d0e87032fb431942a797d60a9a1bccb7d0c2a206a1bbc3b1073d0dc63db8c7b0f690dbe38b87b486db1eec37e8782813f027c131436b81be2fba1b4ced904ee3b6a1b3cdd10e0a374a01ccbef01b600e40704355810601f219eca6714d2099a19dc7850b8a0baa196cbc715d5017e5fb82ed00be0bd2195c78318ea1e0218bcd471a920c4e30b8bf285f3370c13a8dc485c337846f1813a85b337446188dd2857b37f46ff8748857337bc13e8df0856b36bc6d68c2b1b090ace1588da91b350ac61898317061635c41828d6305f2354c1728d4505c20ad415c82bd05b20acc1589097212a3352158c2b119c50ace1598cf085b30b6467d42bd857a342215cc2b91a310ad615a8d2885c30b8469b43179ae6360a189c30b060a0afc6ca8d971b0a35cc6bf8d6f1ac20c366a78d47184a352215bc2b719fa09c467f42b7856e3402185cd6504f6359a182c2bf05f2354215fc30506160afc15d82b71a46349468e8d111a263434680814519fd0c2e1738d32860b0b946a042f985f20b9c1708d3485f30b946a142e79a5609e469642e59a7209cc69d42e1856a0afc69342b585720ad468b42b9857a0ae468342bd85b20af467c42d985b20b8484a909319a50b861588ce085b30acc67742bf856a0aec68a42b585720ad468242b9857a0ae467b42bd857a0afc849909119a10afe1588cde857b0acc67642bb856a0adc68142b585720ad467a42b985720aec848908f199d0aee1588cdc85730acc67542b7856a33cc15b82b9211a422c66542b98562336215bc2b319cd0ad615a82b7211e423466642b78562336a15acce905672fac67242b197ce335a157c00918e6002a150c00918e2002a14bc00918de002a141c00918da002a140c00918ca002a13fc0091896002a002c005182e001a13ec005182a001a13dc0051826001a13cc0051822001a13bc001181e000a13ac001181a000a139c0011816000a138c0011812000a137cbed17d2300a136cbeb17ce3002133cbe917da2ffa131cbe717d62ff2130cbb500150946596800a849b2cac00542439652002a118ca470015089e521800a843b2904005421b9232001a108c917000d07a648a800683cf244c00341e5921e001a0f0c90d000d077e46c800283bb235c00141d991aa000a0ebc8d300050756466800a83a7232400541d1918e002a0dfc73d000d06f639c800683771cdc00341b98e6a001a0d9c733000d06be3978006834f1cb400341a58dd6000a0cec647000d065632280068327190c00341918c82001a0c7c63f000d063631e8006831718ec00341818c72001a0bdc5f9000505e62f9800282ef17bc00341758bda001a0b3c5eb000d058e2f4800682c3179c003415b8bca001a0a6c5e3000d052e2ef80068293177400341478b6a000a0a2c5ab0005050e00385a90009050600385a7000904fe00385a5000904f600385a30009049e00385a100090496003859f0009048e001859d00010486001859b0001047e00185990001046600185970001044e00185950001043e0018593000104362c18008821715e400441098aee0022083c54b001104162a380088207151400440f989da002207bc4eb001103661f2800881af0af400240d5856e0012069c2b5000903461588004819f0a0c00040cd85020002065c27d0001030e13c8000817b09d400440b184e60022057c271001102b60a680048157052400240a9828e0012053c145000902960a08004814704fc00240a1827a001204fc10d0001027608480008137040c000409981620012044c0af00090216056800480f702ac00240798152001203bc0a7000901d6052800480e7028c002406f81420012036c09f000901ae03d800080d301e4000406780e60002032c06f0009018e036800480c301ac002405f80d2001202ec0670009016e032800480b3018c002405380c2001201cc05f000900b602e8004805700b4000402980520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3bfa209c67f1e19103e33e8f1a86d30da4207870b1d91103e3408ed6881b104c206870b1d8d10363408ed487db103c1f6870b1d890fb63408ed287cf10341f3870b1d850f9e3408ed087cb0e44201868507a737641f34391857a38121c3c38707da0f941e98dd6870f0af47014317872e18f415dc31707220aec1c3868285eb296c37d87f10de10a1613b8bf705ea017c2db82848c0f09cc30386008c631eec31847a385422eec5ec43d78f460f5c5f747a393e20e8a088c27507ea045c08846338f7e18ca3d0c273012a01f23cfcba7175216ba3cec1c104ae15ac0b88234823b11b408e479b84ee0a2c1f982848f33289451983a48f2f09d40b28135022113fe15784fe8f2b2e8c5d484b488af2bec5868af088a7114c22b81ea8f27096c461469b8d3631fc3504791845630f4117478f97e62064640881681bf037c071454394ca150a059c27b01651e3640a8bf28f17204c5f9478990322fca3bdc27711c10a0e1418b328edb0a842be476784f619221c0c09707011d9613b82848be309e42f8476184ea04423afc27300f90bb61768bf68e9b09c401742eb85d62fda160c0050581053e13e814e89e70a0c279407184f201c2378c2750de11d2e17a8bf685e70bcc5fb42ef85de2fda39fc2a117b11cf61578bdc8d1320445f940dd81ba2fba06dc0db17dd161e139860088ef0abc2c3447188e211dc602404180822fda342c3d90d1236dc15a8db91b36367c342473b862e0e4415d8683070e342c60d8d0c8d0b3624342473984ae08d22cacf9b0b2a3e7239bcbf30c2a2df438288108e6b221c30a869c8e67241c24a47319c621f0c71943fb87f6098a070c0e117dd0dbe3dd836e8e5f279c4f68c068d071a0c68f45978b2e4172396c59720b50c5e18b8d4a8c7b18f46ac472997ee00f403282ee8e4f0b3c1698725963e2baa391cbf30c262fcc42488148e333d341948f4e8e273a0c4268e848e233e6c4ec8f9c81ab2fdc17680d505dd1c36002826c8e173afc12d8ebc8e133a447498e831d0a39dc383cc471cdd0bc61788bf68e0304e423046f997ee0bd460c82f08de707cc0f5846100e616aa377caff0c351bae2b382348daf2ddc5b88c068d970e8c62b839c8d7b2c7c2d68aea8d7727544e88c068d730a4423584328d6f1d343a982668d5b073c0e682628d571d843b182668d5309c42dc46a78eba1d5c133469197e62064648881481a7118422c80d3054f2424153464597e62dec37d8810878725ec4bb826685671a4434a82b905c20b9c6ef82f9056635cc3228d7b078619ae15a8d8c85670f0c15a866b1b22369c1598dc08d2b0af470446919c3a386c34882d99c160b62348c2e70d1f376c1f484050d0f0af470342e787be1a3c3438da705ce19ac6c9468f9b7a1a263438da31b351a1e1738d8f0d0b35cc1728d7685cf0b943228d7c85cb0e6434282b78d0e0b941738683056d1a1e18b8d4c8d0b18f46ad46839a36176c68e46819d9609fc766467f9e0e0014784467d97ee3c541698f168cef2fbc7e483d71f9519ce81884bd206519c683c82a120f519b684082af210519ae3228d81075618f4323c3051abd19161d38645072b0c5c1ca46458c7a3572321cef912123bea320cbf316f618fe38188108c7b355404b8d568c7736b46d786e50dbe09ba31cc26f04f609b2319c5c30f0918c638b87b28c3b09dc165861c8c4f25642ff4621961e2bec578461d85160a1230dcaf319622bb230bc81717e517fe4af826e8bfb294c2fccaff15e117de2ee85ee8beb04ec04b85f3906607aa19bc33717ed17be492892b073d17b65f9817704de06cc0de88128bd71ec40d3817704dd17a64078bf2834f1eb40d387b08bcf0ce4197826c8bcb3a0c742886117e5178e5d18a5d16bd177e52a8a5704cd17761dc8bf68b930f441d040d797ee0bd402f8437085e035c054826c8b8315ac1d045b781a209b22dac44304da00ec06445b3838205c42b585b184ae08a22d7c13703d516b6491892904cd16ae235846d04d916a64d58ca91359169e20c82ee8b4b2c0c14a82ec897b12f45fb411d823a135a2d1c46d023a10ca24bc25d02a6125a2d0c463186a11722cfc50f0a0207aa2cece83040e3a122cdc6e70dd2301a2ccc7dd0fb6301a2cbd05720b22dfa2cac9e513be09ba2c9ca9d1542301a2c2ca6114be099a2c1ce371c9900c60188bf681c7038c5f74581939a321c4e5457f920207744e540e597de0974072457ba0860a0c8224579988608aa2bbcbef04ae03922bac25509ed14f64838ba30a7915b65f7826501c915660728bee81bf2fbc61380de8a9f0e84630839c8a9b1d1c5784097812e2fba2a5cf711f0915267ea82811fad151e58f8af68a8b418c2a244e797de097406f42ad89ce0ab2282c50520d91516282906a8a871d0438e84be8a831d445e48af28a7b13bc4e1453b91f6272a293cb1f15dd14963de87b48a472bc46648aee8a3b1dfc28cc7bd0f82301a28ad01108de404a286c78d0f2e1dfa284c95518f6254a282d067052e41a2281cc63074913be4c584ee89ff2f045ee44f9944a272a27bc1c5045113c63a38af689df262413344ed832606e413744eb8f5a32643d744e9832a09ba272c77d19321dea271cb95173e301a26fc9011295135e2198c51086913564e58cbb1389134e74181fd1d09131616482c304c5130621784370152) (ReplayFast.packedGroup 6 0x5d40b18696909b21343384a938a261442546c7bb0e2a0dc2544c5330a212a1e04a807c950b16ac541c09113d1278612a89e095032e7c51c4a7f8f7609ba53cc9c313b627340c6826e94e70b441658a2094e3238c3bd4a6f86720baa532d005202d296e5f988490c2619c23c5c5210ed919c65f9878b191a1e32172c2e5056a19c252cc70317e5295e7968f408fb338c43ec8e3286f3225c1bc41b59c6206d47194a51933a1dfa526c1670efd1bd619e86f4948f14e429989fa948b1174629846094873fd48024a41867a2d824c7c98f0f0128fe40c8820947b39647304a39963613fa516cbf30dfa224430b4a2383da118423485ab08ce07ec6024a218382070c131424f849e08b2059c093016528764a78cab12a1281e5f9884713f125de2348976940727340c689c294033a0c42d8e8493ff08fc11c8c0493f72d946648b6293df21144f749f997e609044fbc6170df91bc63788266837706ec30b49f193e22fba4f9c25f09b611da37ac2670dea1bc24f8c25d01b527be4258c0693d73e4c7d249e980fe1d7a4f2cee705323ba24f1c25d13c305ac11449dd87720e7c16882cb0d59276e47d89cd043625524e7c9a308fa27224dec25709ed26ce07b8c04934b23ec4aa49a3990e189449549a1876a0e7a0b0c77d02c21e0a4cecafb1602301a4c7cc8d0efd261e7fc9009203525ee4838b1712a925de2338c04892f08ec24b496b909209ba4a4c25717dd251e1d18c5b073d25167308e76928324ec65585d1163e254249dc5d1163e253a49bc60d0b0d24d637e86888993119c2648460925711f413788fb1399247e3048586923b08a461d822e92371bf43c781bd0f061d242ba49198c2a225c34c49178472092c117491597de0974070491391161d62488cbef04ae036a0c8c6890322185a487c96512c2301a2ffc5ff10b6217c48745ff90ae217c430885b0bfe301a487c96304dd09365fb84af007e0bb2121ca67067a1aac354421d843a301c121824d15dd1d663a1887c89a31344266894a8eab1d643aa8266921b252c4a781e10bd523f61fa83f304c523e63ad872491ef0bbc62782f291eb22143a8887c91e7184c3c6819d135523c63a88aff15ed0fee1fc83fa91df0a243b248ed97ee00dc47048eb851a1d92099c1330ec12396205840904c506b60d681b104d923865fb829509760bb246fc51b0a211bbe3a886ee91bb2de45298b6082df00d40b7874c91b7296446cc9010ef50a6614c8bf691af09b42d5812b08bd1f3680a87cc91ab3fcc80147a59fca3f043d248d39f3e3eba467cf791f1523367a98f6891933ca479e46819e523d0a33ec6810cf9231e7448e9c91873a2475148bd90ca39ca45dce5d1ce522c672e8e788c7318e472644c5898a38a2457ce111c51228e2628e229137384471147f9881e1c2e3858f54881f103c33fc67f1e7d103e32187f9080f103c2038eee8c87190c79547f9911e0f9e1f387f91d69223e44687f58fea3a7a446c8890fd31fa4745488990ca1f7e3ef8e7490cb21943eec7dd1cbd219631c87db8fb6393a31cc59707d70fac71c4597898a0f861f08e2486ab09cc009834906a913162cb82bd857a384a017c00f001a09c402884c5005d0f6e51983da80fb09cc04181c300f90cbe19c895d12ce0cbc31c467397a2219229fcbd112d50aae29f82aa811b14fc04642e585ca209a338c2e5070f367c1c386731b69165e17283c5878a19c46d0457b8af6165a407c80f0b2d20562bd88149107203c40a487fa01a408243dd00f203d21e6806901e90ef3fac7ff486f9fd63ff2434cfb90f85219e7cb8faa90b33e647d448519f2e3ea2427cf711f0d210e7a48f5e90833d2c7af483f9e963d8241ec63d1e690da6754836890773aac1b448399d023a5241bce811d2d20d672a8e6885670acc722482f8566390a413cd9f07890b9641182e51af1208e6ba8d8a882f41c420b4821a0de105a40ed07120e92066837907485cf0b9c716468585ce38aa159c2e7056638ba1f2c3e51c290b9e40c8687080a0fa434282e71bb920661f28e18902f0f9470b4417a0e6105a282d0650a09165e82a8596902b414c2cb472da0a21cb2409d04f0e5915ee817857a901f40b42bd47d3a0561f4a404d0290fa51f3681387cc8ffb40943e647c39f8e1f0a3d5cfc50f5519de7e185490cee3f3a2a4c5491fb51c2e79d867f8c863c9a31ecef50c7916de77985b688273bc4209467d9dda103a321c4070cfa19fc77586431df919fe33f8f0a8cfb19f478c43699d760da2206ceb908190fb675b83ec8d033acc1f344078ff2101c3408eb10e163b02340c6811d9d1fe674d87f59d0e1fa673887df9cb61f7672587db9c6a0fae71083e1857a383a1e2cdb3070d0af633982bd07d60f846ea8db107890af615e8e008ce73674338cd751b0d0c5e68683168cdb342c18b4417882e19b4338907e8cdb19b48434417882e19cc338907c8ce719b4842457b8af6410433990388af715ec82547d38fa640fc33990368fa715ec82447cd8f9a40f433990348f9b15ec82347c38f5e19dc7e947af8a923f7a3d5c7a90cee3f423d4c5491fb91e9634186771f991a0e2a48fd88c7b18f434186431e091a0e33f8f128c7b19f479045b78b6e18f43218f028c7b19fc78845b78cfa3c7a209c4130b6e190c78045b78cfe3c3a209c67d1e39103e20784130c86))) (q (q (ReplayFast.packedGroup 6 0x4e409d8b9f172a1854044827b0ae208945b08acf15ba15dc2ed87ad0f66074c3c988c50ce624d4431867095530d8404c807518911eae7da87aa895b29a425647fb924a01ea1c1c0550e990d8603d892506ae0e0c1af807b05a60d842b3839e86c30b4c4b88ba7189618ac1cf85ad0ae21fec5348b5e80f70d7c04c807506ae2aa4611807b06c2306a62bc8e515353146233843698370e7c5f98aa71683073c0e68c5886c33114626407b984609ec1ab808900ea026403d838306c60d7c1b08aa91682308c1ab807501320d7c5548c56968325c45d38c4b139a18ac628839f189a2fbc4808ba712e21d7c60d8a6b067a294c5a08b5d18b615642ed8c5d0d562db43548bf30c2a221c2dd81b912553176114875317ee2c8c04d842f163e2d4260dc9010ebe306c2058c5996462fda60dcbef174e25c460d80e504ba06841148bc917a22fca60dc6a7163e306c5fb872716460b3c5e482750e1e099c21785d7013631644864c5b84b6097458f86a70bae243262cc25b0451306e5fb8b1f059e306a62bc94718a3159c626cbf3154f25c45be87e7154d312e4b88ba7139130c64b88c30984701d404c8c23189130be2e282ec984f16fc5c44c2384f6022403a8099038a071c6218bf312e22df44fd853903da04ec09c8615183215dc58f85db1296253c47d85ed0f661d1a554c96d18462aa461186550cb230bc6134aa9978e2aa40e38bf316fa2d8432a865906792aa65548c4997de30ea623c7bf0f6530ee12b843895532aa43f38bf295532aa461ccb7d17e530d65c5873e98630cf46124c2f92da2f1c19e8c2517e530ae0e28a88984b2df46124c2797de071412b853303e130963f38bd69847284c4b68bc714152fd65f98bf50d1130862dd86a8983f0f441d44c1b8d6e17e260ccbef04ae0f44070471f823e044c3f1871e81c72fbc0708c1f01c521a6434886e981f3c947964c0b9816303c6024c1797de038461085588cef3e845bb8fb10ced139e5f7805709cd305634e8c750d3d29fe3df8a7e982736bc6d68c1181e22fba607cf4d066e3d3a606c5df11ce1dea605cf4f1e9a0ccc5fb4c099e9a317c7a747a591a61e924d2ca251349300e5098a0a9803241c23f4b9197222fca5ffc46d026229125fecbef04ae03825f4c6550c121f945f44bfb82b205741314bf98d4e2baa49bc43f126d2fd665085e885a70b4c5fb40fd92ee03f408085aa97e339dc746498790122dcc4c34bed96fa2a8a5f5c59d09a63012059c44301651c563dd87150f6926165f988470ce126064c0898504cd2fa64c2862b0b0d2f960b9800d05aa00d45f14471806a0bb2076c0ed01de11c422140b9816e02e406a844297c71d341314be18bae1d145efc5bf0d512f767418b311d09169e5fb84a70b4d1ca606a872904d92f6e5b98ff88cd3184413746678cd2199c1334bd9812e270a5ebcba716d52f5630588e704cd2f4e02580de97a31fbc5be8b6a8b4f2fdc16385a68237046c5f988850fde2f2e5be8688978b2fdc14a80d6977f24143bd4bb783e6309c0f74bb597e61fbc3204bb386d601bc06d4bad9e723d6479288c8975314e44c18b6497432fdc14a84a705d92e5e5fb828f0e952e3e07680ef180904ae095876097131c0c57f877c970710944d04b8184fa09ba446cb7d1549203e4d789a88cdb19b4407486995a221a23d2cad315a21e923e6c66d0f991ff633687fc8cef2b4433b481786ce205a33ec9e50cf9104e4f28412862f0d9c18b888d1d4516de4f285b6907b279441e468586ce1a121f2c36707c9131618b836709890b9e1b382e6881f0d9c4f28317081d22f61b38317117922261b3831711111fe618b836713ca1fe47b448a3862e0d9c451488f86ce0c5c4474b7f862e0d9c4468e9c8c730d9c18b86388b2f0d9c18b859685cb0d9c18b82e490cb0d9c18b88651cf120d61598834910719b4441457b8cda15ea40ac66d10291f4e33687d2901319b4404487795a621da437cad310dd1eae56887aa8f872b447dd87c296ef2b4c7f34b7395a63fa22afc6530cae099a134c53709960f54134855f08ed2db6329865706792d6609b876096a3122c5a2c4bd0a452d0e0b2816904c52cfe09c81f2967705c40b98262966b1c24599ce571cc12cb631985c30f7e2cb2598c85f10b609ba597ca190e7d25f64be897f04cd2cb6647877e96573d341978f4e9547284c5514b2997ee00d447b4b278ae22f243c84b2385960b441314b158c4a271a585cbc911f12c262b5841e960f16fc44b877c9607095c1174ae9862e0d9c2cb8ae18e62160a56cc323064a301256bca2514152b363f781c704aa08ca417ca33144a153a159c367105e2b5c70f8ad5159a0aca56bc68505652b560da8e0a95a73f845358fe286cf0d9c5f9466d963e40ea18bc3170b8a19b2568cfbf14363ef2566c3e505cd2ab60ae8aac958f057c560c4cd09392ad61208a590d1100ce0ae80329567078410d89ca89c313842678aee956305ac0b68aec955f2e9452e8b6a8e3f099c2c2871f09412ab6028803285471d9454d82a315572c7c4a54aa993062a9a019c0330e992a9e5d389fa954b0a64551c615134d26be63f89ae9543086c0f389a8953f133c24e4a9d920e2a42387c4bd0d6e148a146c28d15351bd613386a70e1e1bd20dcc68903721e3249acbf3112e24d254dc29f0ec92a5e01b874c952b) (ReplayFast.packedGroup 6 0x123424384910d221a240ea8b7d0c2a1fbc443868917ee12445098775123209320eac0430ff2351c0ea8bb50eee1dd43b584331232286c50b82ed006e2df45e48887165e1fbc47a8491091e2c944b888b517de1e741cf846516ca2e54271846f121e0a0a574cd2b1ae62ba26c6cd3311990c5e6b98d2b062d213e699884e8a9734cc2a544c59ae6131245ecd731a5622f2444cd731a562222451cd731145223e6b98d2b111d2dfe6b98d2b16fd18e66b98d2b0c71165e6b9859685cb35cc17245839a56160a432cd2b1ae6219241acd2b10690ace69582b31b0f39547354d839a6a14126b8cd350a8935ae6998f6c9ad334ac7294d679a5639426b2cd331edd358e04981ec9a9f2fdc6a7874a80871d2c50d8bf70ff2010c1784d41924a35026a3c8870e6a351c34d4d61952a2532348c691197d354e54a847d04de079c4d64045808a1d326a8c1b908a134be2148d2e9a9f286c02144ed885213b26a6c3d10739352e0fe81ec990f1744643496b908e25aa6a4c037005d037604980dc9a8f17146a2ca1b05d925460a58950997f1e343c78b91197d350e01b8cdc8ec332f4344412982521d826a0ca13179e196c56b4d3f979e196c43e49b3886626cc082c42f020a10ca3fccbf7049b0ee4126440f9a5634cc6b9840f119a34dc3fc4d3d92f22372461c8c307d934ee5bd87fa99cb0b346724d3997ee12ec1754d3798123ce269ad05f0a724182699cf6312ea3d92698cbef07a2095c488805104c628843cf41bf97de16ac5d983cb07aa25da0ddc1bf037513b640587350d32056c2764d2f8d1213b43c64117822e04ca696c96d142626aa695ce47038e392259ace6f1cf62cd2694c3b9073d343e08985d71a1d349e365839f128e28cc16985089a4b15c42b38b68930f3e944c34d2397b64022493c921124e099a238c3c108e134761e08d1c9a43231c33e45a797ee09b401d85a68087010c34c4d1f852a1d2a68ec03b05ed346e32c892717c1346674182011d09345e12b891c9a2b15ac4f04d1387a20e92688c26713021dea687c5ad143934261a7839c9a0335cc6804ccf9cc639dc6674d0798923d12682c8b5180d261e3d589869a071fac3f682669a030b946cd4cb384e6099a5eacaf319662bc2472c80f17aa16a23cbc8e50f2d0ebe1e483af07412fb614c829517d933fe02d806305e133f602c802d05e120e61d6883899f73d342f38f4e99f30fb47468ea099ef3d345408f4e99eb184c1374ce999d22d7a677ca1319dd33ce3908a9099e3176c184894a99df18544d84ceb8c2a33aa088c13702210fb65b983ec8cfb2dcc33e440d96e6103241dcb7310750da65b98368881f2dcc20747f996e61fe2676c51b07e210da675cb7d134d33a66518b6899cf23f42d584d699cb0fec253849c99c728241cf4c7597e6185463a4ce197ee0d041d885ee99bf09541144cdd809e1d325fccb1f17f12f5e4c18bd699b72df44b88b6299b325e425249f197de015c4f84a3d910e21f2384ce910e121c4c51e4a6d897a29b4535842e988f17446234cd796622fca66ac7170f8a1ed2669c8fb13a61602668cf4d12ce3d3a667ce8f1cae22ea666c9271997175c4a544b189622fda661c5d112ce253265fc42f197b1c145f94cb989c624aa65bcbf30c1a1fcc3444cb58ba21efc3d84cb1840e07ca648c7bb0f7e324453f40a384ae07c405181ea815302a421b46698cd2114262fc9d318bd1e063dd8780995b2fbc04982570aee32a604281f0994f024c60b4ca599422daa303c61f0c0d32863f887f304cd2abe3f38aae993f26345af4b739d5e227c75642e796e60b9c64ecc411c4d0b9e1738e3e988338c47198c411c3d326e5f98b7b0d1132665f987ef16fa18543828c97910e1a22648c61108a11d9614d8764991f2fdc2538c8d85160bb2643cb1312c62532641c60b0b0d27164e18cb513893206519839c98fb2bd464d8aea98f72fcc5be87e70ce131e65fb83b1052a017a63acbf316fa225c3bcc7f10f251dde3bb87790d1131ce11d85798af208b2638c9ab18df0eec5fb4c6d8d4e1eb2632c7bb0dfe1e0a41bc8370d51317e474880e98bb16b45f04c5b832a1a5a41cc3b7180920de0218bf68e0f20e441b8e831d0a39ec3834c5997e62dec0c84c57838a2c0a48dc91b17e51f0e3e1887688271f0c43743ed87da104a342c6851c7d2dce1738e4090ef2dcc43b463d96e63fea2dbc5b713ca18f479b4c518b6e3cca624c5b71e61227e44f8bf2988b005462b4c0d8242303249bc11f126d30960918a670b5a0a643bd40b3804202ca387c4a70e1d23ce4798bf2851b0b5c19f828c983725c46124ba98a662ea25f3cba70a722cfa5c0c23b048229643be49dd988a277246dc98911b505be16a816e8e0314cc3804355801a0d5238fc1230e3d2a064ae85e712ce2e024d7ca2f150123de0f3821b135e2a821afc8f717ed022e1898be70115086640b88ae81132fbc04980e080f7022403a807b14660d7c60d821901c1306e1af809900ea2fbc60d8bf29887239c4d84c23897a314260dcc3b0ace2a9a1afc07b06be0d5c5544add925e24b41334acf97462da2554ca33144a0e8a462c4b709663012431cb7d16c91fee3f78b608f271bdc344467397e60d8630a88970c8101ee1ab835f00f60d843fd82d315520e7c0e28971038e2fcc5be89fb188601d404c853903da)) (q (ReplayFast.packedGroup 6 0xfc1b24cbf9c76359a65ccaef19822baa63fc15902212e5e1908b9698c33d5c6b54c5d96fa1fcc5b0430f860e0c3c37c4c438b06398a60eca6d15dd2ed62c188ba971712f45774b858ffa2cbe3968d7095b73d5c6b58f7c95af2de45b54aaf9d420fb2528c26d08320b02526c5831cc639da4d2cbf70e963074179488f911e19f249dc8ad151923c64b3893a8ff72f2452988f082df25744d2404f809e05ba3f2c6fd0f1d1f8e5be8aae8f3b22145f9451d97162e14603448f94ba2f245d18bd0891b23246c644878fc61f94133436597ee0ee41764261978e33620eacb7d0ff5052e1d0854f18e104265f98b8d0c7d03de74182051d09010e0a5848d090e12442478b2517e631d430a889716fa010c5b68bc90cb6195c3a88bb50ca61fbc4be8a4d0e6e32fc3b0839f17a236541ce8105085e03dc084836504c204344d585ad0f3a27445cf8af704fe26720a7c1c70b61010e5f98b7d0296124c247897117de26f412b8229038e010c68d814e80872fcc5be848f0296010c5f78493137a25c412b8229038e27ec5cf88970e6e1d1c30a848d090e12445288a5315b62b0c6d0836d165e32fc21782610a3a07542284a5182962fcc0218bef12e21d1c5be88970c2a123424384910926123c4de82570452071c49a86730e6e32fc5b18b61085e09845cf8bbb1592368428e845106ca0d6c671451d942e19d428e48f397e6225c49a88f304dd1a4665e87848297010c24684870922052c50d8a1318fe285c50c8c2f17e631d444b874719221a8c4be85c1146629445618a67067a36843bf8ca1126e1ef43e08691031632e2528c14b14361244509804317e6225c5f7848f073e31d4351897d090e30bc3a38b8916fa286450b848d092629342d881c70a1e336c5b08b95173e2b2428e4a4d97e62df444b8bc90fde2d8439b84fb085d10f6049826c86e3146452841759e9a243c7a7414b86e2052c0e38971008612342438491091e2c943a38bf30ce61cdc30a8b7d085e13f44fd84cd149a10f46a889ab136e05d221ec35b1b660e7a0a5c14b06e3225c5f9414b8296010c5f98b7d0c2a31d44b8848d090e1244351837115ae0d04630835b17de2a9c2178437197a10f422085e9176e081406b414b9a822fcc5be8615008631744b884870922124c2478b25149a0e7c6d9814b024e310c5cf8bf30c2a1d1c1b686fd19222bec5808bf70bd230bc42983b11b6136ce1d88bf69b631aec4d54d418926123c44f888b0455317624684870922124c2478a9e988731d43518bf316fa225c30a8491091e050c37e893517ea17a46508b31120228fc4a48439165b025c4e24ad797e62df444b86150e8e25c457f8c65165a19cc23e8c43194129365e3892515ad1d8621b843317221d82351c10f18b9052e3a389ab08a227444ea85c31b421a8c57d8b010dc2052c6038db092a3215c60341758b8629343518acb02ea2542648c7bb0dfa1e121b8c043099e1d1c2668bf30c2a124c2478429135632444e889d51a821d1c5f9836d0dfa17a40d7885306e226746d8c25b116a08a26a0c4510b8636843518acb02ea250258ac9d716291fde3fb8d40949b170c52686a29b431efc2e1877e9917196c6454d3d9c3e34f26cfc15b0d39365e1e583ad0741365650d8a13073d35063158c829a7b228c3fc4d3b8bae1aa2610c96d139d290650d8a130741236647388d89367081413645358af61cb429a47f98b061cc23e8c96d1a811f2647389030ef51aae3e487d104dd083647388da837f14e42998b6882fb172c3558c2104cd052e0a581670f61053e5e386551481010e24780430926053c44f8578829f010c6ca81c11a76121c2468c39038e2fbc248848f12e22fdc6cb8bf30c2a1a446cf823d0d1232f40dc87f91b3a124c1278b250986132c0a78491091e2fbc4b88d95038e34ec243848d1872010c5fb8bf30c2a367c106823d0d1232f40dc8493049e176c2e88a9708fa05f45e38d3d1a5a10cc63c81be82fb109c638880f00be29f46d0414f943a053c5098bc71a7a2a54217810508a20d6c3ce414f936629f46d88a1b07421d2c17680d901f20cbc0be8977040e053a6d8ca951b61053e098814e9b6311f44d849b3820a26cc41c83cb074136860df84329b3f124c24785789b3b2b7c5728b609b2f124c247848d0922121c5604d958086123c48e89489a8b351434e4d478fce2e944fd4a938a562a4a022c031008934ee0218493091e322e4de8bee9903052c34b4c1b8bae1eb251fca25190120de4ae826e8f3b2fdc41c8c050e9603641d4424f846e093a3bacdad182633fc136476b9092211c4f7895b04dd14d66c18d71147d09362eb88368427204c6b840f981f220e460280d90741010e243848d1932084c2488043091e2fbc4b8865b16da322c329865717922fdc5f987ef0c2a2f445b08c1b0a6a130c26586910d120934219842f020a110427e84fb176e0e7c0fe8838849b191453e82670b5a236a109cb9116f210ba0eac36506b60e7a021cbf30c2a221c3f78b7d1932123424381d500862fcc30a88870fde2df424684870922284c4bc8691049a1a22021c6910d1225c42488487110e18540218bf716fa2f242468493091e093450d82ed006e084c11e823707420e7c08680d91366294c69d8b5908c909365fb87f90d3213b42e283b105d907565fb8bf30c2a221c3f78b7d1932) (ReplayFast.packedGroup 6 0x1a1471882e707ca20367058c3f1c650d464ba83508fd71fac64b44ed901a13b2444c88917e521961628e58862f0c5c31cc63910c90e0e0088382815b04c45db80ad148905f608c817c900f0504403448f92e2123a5acc40b03922d625b0cb6719762d82756c2c31d593a2612d8e888fef25cc3fb4797801e1e5a1ebca1b07ad3ae65fb83b111d93ade2b182cf1bf521361898b7d0fce21320cfc13b033e1eca4c8c7470bf103364c8891e813f0334015809e9d172fdc01e8eb68c07180c7454d2f981234ba64dcbf30e06328444b8c9a9d6f0c9c1af4eb59746273261bc89f111608ba1eec463186e117a04cc8b5135d01b603c806d03d901d604c807503d90f6e47d894d12ba1d2a155c3db05560f726d9c5ab0ec103f6510873881f703f46d980fb0b553ace5f783d100ae2eca758c3ef1d4f25dc26b44a987de15ac16d84a88493095c5108228848f2974753408d848e02341244eaf97e61fbc5f98703110a316268fcbf7094e347a756c29f0f353aae535861c9d53079410d894c821304245f94ea7978e2c5c4928c7c9cfb292c73e4e6d912e324246ace6d04d90a1e14387648f9b23543e64ea5944a1602750cbd90ab13a7e51284de97972f2c5f946418c822fca274cc0909d1353e37c8d4e83ef04e413281f69d37176c4a549e9811e27a2320c7ef110a190274bc8a5116a1aea74ac45d02761bc20ddc191037609ba00fc205003d39f658c8bd487072d0c1c147099cc22cd473e870886e70a541b948659a02205c7138cbf1cc62194667cccf17e53a4e3f6858693e32fbc1e889f09c1b184c3c64889911238326dccbef012a36e2746cdeb13593a2e30f85869d13025c06d40a5815a02940f64ba197ee0ec45d04e87838e337a740ca2119bd39fe47e85a09ceb12e43c54e738ab615846024c9f8682327a738c25714422472563c4af158d12a62548ac69cdb16ac14e84629cd7286c1cf40a9815210ba734c4651a99397e5b08b69038e2f9a72ec29f0f29396e2a588508c17182c60a4e598772119460f426b84d611da18fc29d06420c7a084c60d02112c565d88b1499b32fcc37e8783037a1e3a663c7ef179a336207acb7d198d03765f780dd01e939560b5856b0939218e3f7886294cb400428a8a648f271fac3c94e5384ca393a097c12f035539461e783a09c9f14cc725c13903d52cfe2998b3e9c9339845f8cbf1155d391e10c8731197d38f648489c2994f2fbc0748ca69c7704bc2368a44998f2d946638b60992f2e3437d8615192d38e65f780e901111e661dc8b230f3138de746840c9c6b29ac5754e258bb6156207ac0f504d930766808c1c96b72d6c5aa8aea9c0b3d6c4274c1d843232fa5d7cc1d15d51dae4ac876a917338147d24377884a0dda39eca27175e22e439e4ced88de33b257acaf50a461d7419e481d903a105a710c16f04dd384e35d8e11939232ac4e34e0f910e34fa3aac75517e538364618dc7062d382631d85969c0f31447a2496784f211f20e5c1cb0f411d5630a888703711bc63aa86f08b3736bc2cd8dac904317444b38a1c903320644104e059bfa3e4a701ccab1629380630986250ecd29561628c1e91b3295446c4dff85ca226a6fecf5b1acd37ee1a083769bf320e41cf4df798c235ac66888c917ba34826c1cf951f49054680b81508893072c132844897cb2fdc1d683a501b22692403c13f024a19a23fbc6530fed1aae71886ab1c6513b640384ec82fb195c087817c8777284c1dd4797839a004c3cb483b8022003c5f245b7907616da1b4c3690b6d20f641d883c9acb0da441e481d9b06207240ccd831031213e6b2884e9beb35947c14d679aca3e02342c6851ad10b9e1738d68881b3a9c2064a4f9c7a359a479c42911e51bd665086f4829f1fbc0a747c9949e1f2246cc96f11b1343e08986a288e311c45fb4c45821e343a606c119181924de0878936984b004462240b38242309200fc01f0165055e1f7815709522a7a123c89f048d304644e8c10851b0fcc1464d4982ba35225bfcb7f0cf9261e7c989869be72fbc5c780e097a72fbc0758bd29ba308ec6e84cd5914a3352025c04b01ea0daa6f8ca1d12f6176c51980da82ab0b440aa4d438392072c5914a6f807a29ba0aac1551a85304650c8c3481bb2fbc60880dc8a0722b43f0887c80e707ac03981f287770eec2818a409a9f353c1784dcf9d1a230a667cdcf199d37be67e8cff01bd37b67c48f8e9bd709f423e4317862e0fb2375c1c504ae1baa2c9ca1f0b2537a6512897a9bcf195432c826692a31c7417a48b19d063a142f289508b07160c4584de5858a17226f1c1c512392dfe72b8b7e96eb2eec5ba8b689bc3328466d47fd8ace376a29ac8090ffa14d26edc1c51a2d376610f822503d535ae7ac8d6a9baf207c43e4dd5867a37226e9ca6b07e237226e8cbfb0e71373e6e38e8c9b9b0ec41d24dcb84c628845ac4d7196462a5a396cdaf01ea36b20a8c57b0ffa360c396881d1ae2105a08bc151022d320e64182669b932f240ea4dc78e2639ba463c8c70cf9371674185ff1d09370e7418e85136708044d94db984ca036a500ca010c7536d67418e8517ba0814100870c9b3f18f48044c699e9a25847a748c7976a231a216c43318d210b241bcf4d1e9e334441b4c099b3e1a625d6cd6b18122eb26d9c0ff01f9363616e8aac9a833a942064cc197ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2fba7b7c333066e042a7b6cb3110ae21844ac8c068bf31d1c2fc4f679ece159c59182d108ca0b146a183b9155230045f785db16061e8404a80b50aed3dae01d805905d53d9e2478bf29ecb28947504f6388323d8601d835e9ebb13bc6514f5b976a2b5417245af971a26a20e4c1c90b5d1cbe3978a7e9e433a4459a425384a607ec04981f09e2b311c23e4f139dfa2ed23b5c76b12d5352e1298d4a989f0d2c59d89bc8c57025c3158bef04ae07140f54431886a313c2184bf19e4a2fdc6fe8d6716563d043988d191e5a310c5f84aab924a2aaa10cc219197e293c6208dfe8fc31f847814e7b9c1630763988c1c906b20d473d4eed95d23a441b4c707166a0da2262c7e10989359e7ae8d669beb3d746fa484f9eba213a628cf5b1be920fe628883e9d9b31447a34e8f989220fa206ce8f08192abe7478aae8d0b1a147324ea58d0a399a159c68505650b9e1738e649d230b9c7334ae985ce0aca172cae9117508661728218901704fc74846398c723bb2276c80b09d904465fd81109a5f003478940a5814a3b7a640c2d11a5d1cd639a8bf2924f249c76648898c722222440c743114a220443e474194be320238dc7410e3537de1628f20991f15ac6fb42df85be323a5cbcb9717ed0e0e0a18ea485930b241c1454d894e15320bec11302f9181e4b986069dff049c78a4e9194fe1bf43c341579e4a055a73dc7071cf50da66a083689cf73bfc1b44e4794d6294c35c4817859e17020abc15705ce34020abc2b31cae39943838d65107a3a643848157032f2f2474c4157832e366c17288171c8e3c0c705815701da2fca0cbce6f1cf63a447af8bef01ee34641dc8cdd0ea2366c1728e471c1600fc11d81530976065c165872716da343c39481109ebf3c0c680cd01102d1ca6139833c832f1ca464c819699bb00d40b482d119b91f8617288168ddf2f2452986ee81db2f2444287e101da1d445b686530e361af27acc2910df13d5e1f7829c9eab241c75a4f5380b209b27a8cbf30c2a2f2a7a5cf391e933d0403140db97de099406d4f3f97de0f4479f4c8192462efa402c14919011e7675e847c82371e7465e811b1dde2fcc402878e9e8b0ee416783a09d433bcc53c436b86d628cc7504507874a141c1d04f4385160a1279fcbef00ae36e2386cc130e5a1c3431d4f3d88de10da79dc56317220fdc288456d809215b2597c5e705d51f363e68b2e9e6f0204048834303861d7a23bc53708ed3cd65f78257194d3cce5f78d9b1a2e0b947058e469e63010401f877c9de73bcc4a54bad867a0982031cbad18c1016602c806301bd3cae5f784430aed3ca6533861a9e4f004c00683768bbf177c6b5cd0308e523266308d6b1a6e2322790c3b9183d3c7e26c84769e3b15ec40c4f1b92e222322fcca4b0bf12f665ec875e9e330b3c2b1849c822328840888262992732d46498c469e2f227c442822e8adf20642b7881c8dbf36bc6d68c130dbe33da38dc71b097d3c560a18cd69e2728843d04f1192e2218a787caff0655113e22781ea8b5f14cc2d74f0b9e16010a786cecb1ce13c2e14c89a6888f14e45d384469e130ee46f24f07987226aa782ca530c353c0e70f8f018e623bda77fc7091a813bee5a18cde89f3025c27c40db97de3bec74d80da8997130c2658c049a7b34f445d4ccd920e2c84666429d853a11ac1ee48419cde39da41fc83f108234dc7a24efd9a02226a77dc05707a2036a77cc96d18053bde7138cbe8c17284c32a860a9cd325c40df48ad8aca39a208ac3f5022903b6456875881c72fbc07680e29deb0fc46154edd974625c45b54df782be053c5f94c8f97ee0ee46474cf3963e2494577412b858e04aa3ffc6810ffd200673d8e908fff3b746fb41b1979221cc40087ff1dd506ae58c8cf2809b01340d881aa9a7f222c69f4ef3829a255269fc7511a7d3bc609d80729ddf2fcc3f78616979f24945e74eed9cae2222775c5ad1cf93ba65b88b9513f504ae2538ac0822b04540954ee7897a129c579405d80ba0bca772cbf7078200fc4704d4599aa3512771c4a70086127218bce57062e1cc23c9c79317e53b8652e8ace971f04e437944798a321ed2094c115025111ce5f98885021103b6076847308f22e3a76fc13108c13b7669b8c609db73b446904ed99e82380e6308e031e9d3b4607b8ed09daf130c23383dc9dab0fc44bb84349da70fbc24983dc9da32f7413c8d1904d938064b5847d1c0209ba1c1c03507053b3e2538b190a9901be037808503d939461628e508a9b12f42a64ecd84ce24046884ecb82ba31ca761ca531d853b2658f8cb4931f1d1c53f898e9d8f2fcc5be8ec58c2a1e32085c0af020e042c6024ea588fa23ec4b68ea485270a4c23587609d872dec5b041578ad6055c760c2cf17ed023e040808f0ebd39561678e549d7f0b3c69440dd9b5e03746d64bcf979e23e22a3c9250a8d3af658c836e9d772d0c2ba4e7d94ba396658b8aea92d30b14600453f8a7e25a2651cba3159e328c5af4e0398c237dc4ae8f4c863b0c7418c80da8c4b18944eb8ba712e2380c62548d99246236256bc97114a62b5a719c7471cf934be2ed8a968e6b196c50988870c2a34bc39a4d0584ca015c0d54ba197ee0b3c5d04cd58d42171216acbf705aa23b265dc74306de33546824c9798e20a641764c3f824a04fc23e897113512d9e2ed89108d0b) (ReplayFast.packedGroup 6 0x26cc723814b1b2e1d961ea88c48c0f0d0c543444b9e9e33dc4eb86130ec212f429185ad1266181c0bd84d483ef2c8c3b240f781ee36d42d5863303ee3682151cb1f12e20a543cc8b2304c623ac15189090b5a2afc4a6817b06da1dfc55984d502c6112a076cbf701da39561f78e0d899e3952075c47d0a7609bc5988e0c80932fbc075804906d51e5e2b38bef17ee22143f787370f2e33740334bf189ba2fc2262c4c5197d3e8e2a588589f3f189c28c42f789760bda66cc16103223364137406b812a01ac21c4e3d8a7238f41ee4f99944a24044ab44498272112208bc1c107ea045a7cbc3f311fa28842234dcd858a3732329c653126d3e4636f859697bf1b7c172475596fa1d5218bc6e5062d1d3e3a78bde911f318444780629cab129c72a468585661c1c72b86849f1b1b8c2f84f8b99f2228c7c3c72d1f0b1b946da4f839a322caa4accc5112b237d2372cdaf0dca36b265cc75b163e32e2293c75b0a4d3e061658f80911f366c4474f81807e12ec145836494df29bc5fb4f7b8ace32b27bcc9b30f191d463a88b6d1ee93dde4d986708a071d6c281488f8dbe223a7baca69067a16b45ef4f499e5e3d22011ce851dfe3a0a010c023004233ea7abc141028620da7a9c019003633ea79ec0cb0f293cee7928a9e9c971fbc7254f058c3e18147494d3997923c120edce831b6a076c06f4c5597ee00fc1e082951dca315469c4bd39c161f645e9485b90b61bf42f44cad87e232b24d8cba319b5160e5be89711361072e2c181ca81cf024c07347ff9a421ffc7be4e4b97923b0a29fce6f0a7d38ee1fb8ee299ff2e8c750406597ee0b141938d6680bb019402e471394c61c4c71b4a639886298a658cf3f04c532b61a08c2b8a3630aa654c017002a2c8c1bb4c1798c237d2606c34302212fc671d88d491df0b2c4774aa19e5a2a825d9cbef012601bc2ac4a639cde39dc531840c84d714bc1ea826a974b1cc40e54a9f9e5a2a7a544ce6f1e4a341c5f88a890fb2072c7964337962e0cda58acc430e612a867928ed91541019e03384748a7f310c29f4b0f8d02232254fcecd15112a467378e77081a29c63988a639cae2ed245ecb0f15f62bba2b6c6df117a1cc2166c2cd09390c5e6cd82191cae398473b8bf317de0c5c6e7872d1b6912260e280a281d32fbc04980e90ab1037e00e801b17de110c2b6406194d6122425e861a80a7014c03080de94ab12ec5fb402d805a016c06f499784ca392a420cbf31cae1f9c730884092773a144018bf291c70d041d88a548f93123468c80f719f518d623e84f88bdb2ecc7a9453f9cee072a0eecbef0126077217bc29505ed0e062668f5683ef32f425e84d683bb32a460b41d78a5632c2046c56703ed02063a1893a80f32fdc03c897103b901e616784010ac63b8c03c83b10a360d041cf811902420cf4253874704ee2f1c2a38aff17de2cec5e28015010234ba03cc97100f2129c16784010ac609dc771874907022cec1a68b1f1b2a14fc6498563069a36544b881d7011a265c51f8580811b17b45a7808d17e517b64b8856311c6075c649834d1b2a28fc3348581138a1c544cc882911e514fe6758bf2885b3bf45da8d211e72123436f840e80f325c403c81dd920202ca052ca17135501e616784010ac63b8c2b181dd08020b3c2538b1f038a25c4491811902420cf429982771676124c1a68f3b120230341a681c5124614cc13b8a7117e628fc5f78ef31296095c04a8d2f1876176c0528f170aee0c4c03c8cd719fe09b42f48cbd0d710e060b58a9e84a3286c1d889a683bb2fdc5d1842d038a14cc7b881dd03b20a642008a631206158c13b8121059e238c1288a3f069a2cec77142519642252c2848ef31d421ccc75a8a030bb609f438b838113a232b42f38a910c6a094429f442d9ee207740ec829908022c8453189030ac62e943908a9104222fdc5f987e7085a07740ec87c8885b3cf4767846f172213ec2168b6b197a0b3c58a8a3f0c2a3b8c5738ac90a1217b40af832a9e7b3b3c79e4f7193121d027b3c09516cd0c7e26e805707a20c7a3b2c263084a1d9267dccfb17ed3d867028959109d3d665fb826d0832359e1dc8f6088e30a54168847097a737fc5da4aa18e622ed2544cdfd1ace256669b8f40927b2fbc1e88bd2816324f47a7408b97ee0c847ac407780ee02c404542f197ee0c8414882f0811b1854479408b811a022a47cc26f14fe170c54a86e50be1213644f8885045509860e381c504c22fca3d0c33d16150cde2d68c7c83ef097411441d18ace019a0e5ce5717e633e455787131cde2ed2070c299187d019e5f782cf01c20b442328bf30fde350c3a383f115122e4419b80670dfa2c8c4b88bc905a60ee43d081f706263b243388aa911f211f45a68e11031624aa033cbf301c21fbc1678bc90a662c8c6a182d108ca09cc16282d304b6072c18980670ce2207c0e88e4f03d607c409d8861163e23e445a8c470a460cf466b899d12b2311219bc0e117e61fbc4428f5083ef14cc3d0809503ee213472940e192920b442328b2301c20c4c0e540e185a211942b38f670a66350c117822916461d1c5f98ef50a2e2df41f8897111be2a4c1dc8aa9122e072c16982cf058a2c7c29184bd0772019c05a80bf17de03842ac83cb07aa176c6028977143a252c19b8aa112120bac22e8299033e30fc53f41cb8396)) (q (ReplayFast.packedGroup 6 0x25c48480da820325c458f80b70442012452e813917ee0404148828b16862a0c2d5826d088a117a080c04f02da2df44b889fb163e2d440248a67194202dc1108a5d02720b8c54185ab08be242466540ff963e06840cd81a3003600640278a5d02722fdc1dc816502da2d445438c4501fe0ce451980b51b722c8a07fcb1f17ee00ec1dc85d7188a252c19c890905d601c41ee8459020203fc2338469084614dc4bb89ff1ce61db2543ca6719922fdc0b28ca1067a2d94139879516862c8c0658f428f332fbc21286070f31114e2d58e38888b09f44848ea085c72fdc61e816516862c8c75586f91212280c4aa80ed1501040e3bf85bd125502de0248a5d0272294c7f88bf7077225c40b4816517ae3dcc2128b8315522c8c03e8f37012e16ac0d18750809325c461e8a871746241c024816517ee2a1c02789b1038e25c45d18b7516fa34946518bc1164e1fc43f985ad187a2a9c0b5816d0c4205a472c807b162e2d442fc823f120e0ee409c80b705220a2c5a1806903ea07ac0768103088a14dc136827d01563a8451983a11be60b8c22984f2816f2df44b88ba31a4a3c5c58b8bf707723c7451983a11c722fbc59185ab00d601a42198df117fa029c05b8b2e9e3b241c5d189710e663d544aa8ea1012e397635d86fd03ea07ac25184450a6e0cec7b7843680f72e8c03d4e59877210945c18aa916463366399809700f92a1e027897102da05ac61a851520023ce406f8fad009e2a9c3888f8917ee055c792816b2046382c1f28e990ae22a1c7b98cd91b6323646d889291c6732843394db182d605b4672cb1f0bf933667f88bd71ea6210c2a5885110d221fc69187ab13d637f46838d411e42307261ac4ad1803317435e4bd79e72068c70583e501be013c5538e5705ce14548008bf707723eb4737871112e22df47c481571e4a05ac811816902da3a6444c8b2d113e08fc11c85370a5a291c60588430a962144434887f1a461eac49dc9eb1bfa341c6a088011b6a24ec3194b2d82d230f444c820f171d231e22f84611212231a543c57117ee05a40b2842517062c8c5438bee9563136c4bb4a6d93062f1c52e8ca294233cec433886910f2220c40e8711130d16d62d5841d18f107f61e58c0503fa07e433883130b6927a67d283dc93c720743d5887a93bb084c40e491b838e288472e89fa918f14e44e648998f22071c5398a2113f63cf41cf48919da2231a3ffc7ff1f1d18f6242819082a3348c80d880910b219dc4348ff50c7a40140a844f5977a13d23f2caff1c651e8e53287d30f9a3c72392d02310111a464928e5886670ccc17544fd82c6263a27aca11113230d224bcb7d14ba328476e44818d7622442518782809f2fdc2b380df009e1e5c5f7825d09022fbc0278797039a2192240c22902ca2192027c567009d04264e9853a81cb1c0c5c681090901013e06f8bef04ba013c0b584f6809f037c5f7825d09ee013c06f816902ca2fbc12e8497048e2e8c2328bf713ba34a411780e5164505de42387e481cb241c365807b14662cb41aa407b847e241c3658d291466300459189c50bb6025c3af807701c9013e02780df17de097427b816502d211942fb816d00f62d745ab872480f72fdc06f8bef04ba01ec29981c5027201cc4b88f17167e394c04b84491d760a2c1f885f702d205940b68b7d09fa12f40338a25035a0ee40e880eb04fa0a1203dc3f113c6037c5f785f702d205940b6897116fa125c12e87e70c4a2e9c03d822f1e2e281c5fb87a300ce0e0c5e3826f17ae09e455b8f6512123aac5a1827313d230c42d585cb0b7a168450e84f502ee1a4421847a382da13f62fb8b1f0a4501ee5fb862513c617dc4ee8383112e1f9c5be8bc717ae05a4356828b09fa05b403d8a6d197a18545fa407b81be2fbc24b8bc7117a1f9c1f8897116fa148c66c891b163632f4137843104f216ac30a8c7b1096211423d87a300f636c24f1c5f702d205945fb8a5315fe2ac45e3806689031adc57f8cd8809f037c5f7825d02d6278c0e784cf0902013c5fb4c0f981e25621e6cc0f1ec103be5f783cd01de139a027c04f19c92a867928aa092b73db44ad8b309f57214c516470192b221a47d5451b972a3c4203dc3b90a360d04043807b06e5037e3e880de835b14cc13c85ab0e02168459289091de504be0d6812f04d93e5642c8d8308263e526ecc21915aa131243fc87f1bb121ee691887a9f5727ac7ca4987930e084a7d4c21310313e9e28a8bda9ae33fd46b84fa588b214dc4bb4f999e4a3a3a7cac8790f56220c691881d10f7406c43d4f9390d21eac71ec8791a463766441901b103221ee40482128c7b18f443d4bdb97b621ea6b8cbdb2015359e7ca8fa690cf3e4c4334ae995d21c1a159c2b30e0d220e8268882994f413440a4213a09a084a076cca701d90286236843101422912490c00d1ae1004e0098b829017050c40546538fda194a477c9211f31216e10c8b148abb216c5f9426b8aba09aa066c655019902d66b38bf680ef02d403b431f858a0c7a095c3ef02551d3e32b874e91d70cfc4774383827a0e0a3cbc00d059105f6494817c8ea338f4230433986722fda076ce3901d228cc74d40df910a03b409c8bef04ca1e5c5e487ef1e2225c45be81d50a7218545b688f50f4e1d441398653012e26ec06f899703da37640e08ec70e6e2fdc59181fd040e) (ReplayFast.packedGroup 6 0x341c19a83518c0e2fba19acf730a962144434887f1a461eac4f58f3b1bfa3d3c7ab8dc519f2210479943319c160f947908f3285c7157461d42ad97ee013c00c8a6b19b62fbc0f1c13904aa33747cb41b7809e037c00c8571036e076e5a38e8702da2bfc3818a6b11b22c1c6f041b784aa25c40278bf701be15c45bd801914d62d8c1f9841b082a04cc09c8169168628842238bee826708a47408a73006a0d9208ac47117ed03de7fa901b14ca329c3e982130add03be811887e816f21646308869016d03062b5857118f902de43c8f7d1106360c4f140b59e6e09b200cc0b7016a037c00c8a5d09ba0a7409c825517de24f479a89f101de34145f8826d0a6e14b40f181b713fe08ca05ac0b71992045405a8fad144a249415140b5816e013c52e851501be00645fb8e0d2046045458f874702722df44b887f3148e13246648b65172a2e7c306867104e62fbc72b8e7b1cc22a9c7378e770e223ce474c8e0b07ca0b9c3848d411e4a341c41a8f9914a63fc48008f89112e24d439b80b514e604cc59140b581822afc6d08c1105563814428886910f2220c40e82131012406c69187ab13d637f46288f7318c23d047968cf909a6167407b81db016a337c1988e72818325c45be902317ee297428a8a531fe2400466488bd15de12f45808e47055a2bbc25e8bf707720a5426b85a5175e16d40608363003d0ab67b9854b053633e44588ed1142e10a2155c17510aa20da151c6551df1045605b833d022a346c7d64115809e02dc53485ad1992297428a80df17ee38348118b1f15ea299c387833d188a175c35b8bef1cae39ec7308aa71cde39dc4b88b7d1d32382c1f282e70e12350441a8f9914a63fc48008615112e16fc6878e6d0cf60aac5fb8cdd0772006414a86070546071c56680c50b4a0bac5918115065d0a8e5fb8295112e185458f8e0d003229a46648a5317961d8439b876908da2ebc197835b0df20a8c539813285573dcc228854b053609e43198cf9197a391c6e142a78cb23be214dcf89142108867cd8f9d06fa277c0fec731112102de05b81fd009e037c10cc1c31a2a09cc4b88215895a038a0fec0b7002a003406f8019034315c474040b7809e02dc5d180db009e02dc06f801901f315c474389b081b733a44b840b7809e037c5be897101fe2fdc0278b7d12e2037c00c857119be036c03683b9178e29cc1cf80b70af208e411f8e87148e336c0d080cb8022032c3ca8e7f09b611a407c80c506bd06861dc83a1073e04e4027810386a2098c1a98cdd16520ab406c80491562034a07fcb6118ba12b40e38d1501c716b458f8c7c81b7013c068c79709ba246a05bcbf701be00642b8806d178e006c131807599ba2fba036c1c119bd012606c81390092118406882a709b60aaa024c1390b4227a429b852d01f1006e008801705962e0a00cc0190036013c5be8aa714da2f1c61e816909ba25c448d8065171e39a45fb81650092013c4b88bc7095a2df45538a6d01be30f40b484dd123601945c78ba90fe62b74296853717ee0b140b2816d122e1e4411f8ad9163e2d4437c828b1961006e4b88019003624945be80ff03460064036804f154e25c4536801b14ce05ac5e3816d124a22f4512813916fa30f45c785391752328403a839308a61d4422f88c7012e24244eb89d113aa036c55b8b1b09ea120460384850dfa128c0814075809e2a9c4b8801914da006c5be80df187a01b45c78539124a05b43c88f17047e2c7c05b8b8f0a6e14e4512813900ea0e3403480db12120f740714075950616ac3a8845f012e242421c875f00ea3a8205bcb51144a013c4928a6d17ee30f45a1828b05c60e3406583dd08a501d6189855c80db013c553897114da2fdc00d8a5302d62f1c0b68925117a289409c8b7d02d230f40e38a7314422d945d4828b173e2e5405b806d00ea225c763801f17dd02de2d584610b422c944848b5112aa10cc37c8961197a18f4540401b809e2f1c256816d02d6300200cc01900ca2fdc16283b901be013c4b88b7d02d230f40b280b714ba137448d801b00930124658401b89ba04e448b801b0f2102de00c806517ee0b141dc897116fa02dc5d18d2502033c245f740b781be013c058caa712e22df40b48c3d0272137448d8b8f0a7239a46928b27122e006a024ca5d053e3ab41ee838b08a5006e1d083af047e0c444f4401997ee0ee4027897116fa30f40248a5d1992299c53481390162006400d801d034603fc16989290b5a02d46508a8704e60cd45b28a47096e2d0c3ca8461019611a42f783a5044208542b08be703fa2fba058c04f154e012452e813914d2299c664897116fa3c945fb80df02d230f40b2816d02d63a6405b82210202297428a8a531fe240045348cc91e723eb4553871112e22df47c481572046382c1f28a331956114c6cd8e3904323c846a08f991a0e1e647b9854b10a221a443c8883103a084c404901b1a461eac4f58dfd1e9e33dc30a8897127e30fc4038299016219ec22587f31ee9040608089290b5a3284139860d16ca291c5a18be700e616ac2d0829b1eed04060b5804f009233240b688bd016e08845538a5d027225c45be8c3d020214e45cf8b4b17ce07ac0398b8f012e16ac59284e102121684580890909aa255477986bb0bfe28b423e4101834625c458f8049016e297409c8c3d02020e2c229875108be))) (q (q (ReplayFast.packedGroup 6 0x12ec30a8e991c3e3d7c1668774811f0ecc72b80e30c2a2df4553804d17de2c7c0bf902312e212b45338ac11cde3a642e08bf70766013458f80e3067a31141388971095a16b430a8b7d17de05fc57a8a6b023a054c08b8425011e1ddc0c38acc8b83387c7af8e611cee366c2e082cc92370b4475c45c18e6204ba166cd9b1e4a3ce474c8d851ebe387c06f8d411a0e34041d98bf71cae231c6b28f991cde40041568f2d1e820b346fa8c610b82380a166cfad0a2a3fc4388891a83973e244f5408f852a0ec425d88e105d629cc0478b2282ff29ac5fb84bb12e215ac1678c8f039605fc0af8ee30b662b7c16689fb05322884128880f006e24844da89b719e20bba380cd07079a3cb44288ed90e012fc627189fa81c72fbc4b884ad16fa2d8462e8c8f01c503363f980cd137634b2026c21514ce29ac5538bef17ee35241d984a920460b1425d8971095a14547f88b7d0c2a1c4474c90011a02366c0268e1f1ebe037c7768d4117e209cc3f98111160e291c7c4828b1ee62ffc5608fad1e4a3a3c2a5885110d221e4441881d0426202480d8d230f5627ac3ba8a9e97e33a6455383b3042a29ac0268f5f1c3e037c6a08d011dda366c5f784a920462fdc25d8971095a14547f886150e22400419e85ad054e3eb405a8f731f123c94747854b10a221a443c8883103a084c404901b1a461eac4f588a3153d1dd66c288970e621d8429f846b0ee92b065098a25124a379c50548a39b0a225c68787310a7e228c6d78c130dca1cb433785ab1b6a22343b0884119f10a9e51282a6842b25c462e84a904290ece1d988ed92e223743a988d919411d4e44b8752876725c446e8bef041b323c4b888dd0fe612b42d6897111ba1fcc52980e7841a2fe2037c13900ae2fc403780e685ab0fbc162856b094e2b040b98c2682ff12ec1d8856b059e09a42d98ba102be0b541d9824f0af227a40bf83cb1d6102d61468d49181a277a01ec4bb07620b141468b97007a02d447647758eea228a5c5cc2f0e9639b45c5480b8e8e225c5fb829507620b3c2538ac31a3e30bc4058b8b90423882031cb7f00c523b647681109223299c3a38d1b067a3284066809712220c2468f874b097a33ca4f8ca0f1339250e09c8e55058a137402d89f112e20f7404b82fd0ea21d2c4a18b8a94df1c3425e836c898b39bc6c28d011e4220047c284c48e5312ec14a83b114de31e46228729164532ae14d8c4f8e6214fa613c2c50ad604ac600c17113d12f7e3f38bd796c22df202dc46d058a0f440db841909ce016c2d54b09931a260c5844baf8b7e2462397c7bd0f821cba4bfc97f18b92ea66ec8f5e958f0b1c563408f811e179a08ec4bb02390ab679c82ac8ea71d4c6134a999792140a525ca99162e292c54e4b8f9a3233e24a8cba316f6254427789fa96cf0f44744471b8bb615da03dc71b00f52d2e7c4874e91133e24628874e881b361460e8e611cee38dc2068f8705c90c5e6cd8e6f1b0a3bf472b8bb5062e222214ec0971221072e2b58d16825f36147c581ca809b2fbc12b84dd02a6015c0db8139053a01340974b2fa0023fc43888f949637400428a887901ed25463ab8950960f0a3408840b79bfa02da28ec6bb0a390ece1d9823d1ce9147628e89aa956f37b46b345e385b617ba046c34b069a2d0c04643f994660f4475041b1979206c42f142cd8976005414583f900860b32543c28b07f23b8a516cf9118c128465ef8d2093d310941d883a893c7166c172405b80b60d7a4efc3d11b99261e1288e8a92c325c43888ee1200224fe7d6871918a2246e42c886910f2215248ac5c506bd231e1738ae891232fdc25382c705220c843a547999f1e1e6201ec32700792156441881d1f12261a3ccd0011fe21eac69180f706c91da61e8854e80970224025826c8e9f219c7c9870f8e2227aa31ec34d189d17be0b88173115902265f780f10111138670f84e0807b00f417b45c18dbe34f22dacc93139d13ae79c8d411a0e3cec6fe8cf900462caa270ce0b0e623c4a23bc65b179a244a229cf491ef9113e58f87471925113652983a488973df46918f8f0cee03da222cb6709d503de7f8851501ed10ee2b38dfa881f2c7c5298925178e2bfc27843a595fe1d1c579438b9e4a103a1c4c3cb0b810df62eb874e86cb19dc3884075974e01d206fcea5166901d64b88b648033037c12a80190476054c11981c317ee3e040888074836f2fbc12e8eb2809f21a481189eb0f56013a03dcba709de33a2027d0011fe2145471e4019809e2df40db801914d62e8c4b88d2500f60d8e5fb8a6d020102ee226844e80f7037c0278019036e29b45358b7d174625c469289b1038e0954114816502d20d8c6518747164e1fc43f98b17120e16b45a88bf700f6033c5a1806917de02ec519838912963a842ed827d01720daa05dc0bb12290d8e1da8b83084a027c5548cd880c71a040318f7c86a70f3c2b08476866b152c14d41b7809e00641f78a6b036e0cc64b884ad18ba038a156ce07079906de5fb80df04aa013c5e38571027206dc26e801903370ee43cb82c51ca2251c1d780cf154e288459382291df6245c11f806903d610ec2968ad9180a066c27984b2836f2fdc06f8e99009e15c400c81b707e62a9c15681c707de0cc46a08efb204614547f88f2502ae071c3888f891e722f1c7d68bbb178215c48008e991f32) (ReplayFast.packedGroup 6 0x382c60e8f211a823bb47cc87311dfa14fc15688591f5a21a443c8f73163e1d1c7378b7d12e216fc6228e6d11ee3e2431d89eb16fe1eac7a5844a820b0cf467484f1173e2e5457d8b010b362dfc7c48f4b13d6038a079d02301523eb402bcf8900ad038e7be879881bb2fdc25382cf0ad62c7c3a38b7d12e2284c5f68ac11d3e201c771827717162cec1c28f6680bb2fdc25382cf0ad62c7c3a388970c2a0ec414a8d1f105e3b8c61788f102e639b4213847d14262b045c58cef0d2e06042bf405b97de3a646c28d01154e005c7058c1d1dda3c846a0804d1f3239bc4b884ad076614547f8871120022fdc72a90231b363e2402d812115823eb479280571882017429f85970dca1cb46da8cf9015739dc599405d9d3236146808c1d1e42350479c8d071dda3e64737871120022fdc1568f2d0e0221447a0886910f2220c40e82131012406c69187ab13d6303c63086df0b2e395c7ad405b9f1225c45be84ad154e366c8118e991b0a34047058c1d1dda3c846a08f990a2a3fc48008f2500ba25c425685ad16fa2a9c6cd90231d3236146808e0b183a3bb47908d411f3239bc28a8ff10c2a1c44800805b0b5a25c456082a714ce24040df8261124e265c4cd84f880b73eb402b8c410e8e2c7c35e833d0b7e34ec6228e6d00b614fc2cb8daf0dca18ec337847d03ce160a02ecf730a961d1c58f86bd01520cf47d685bf188a32ac73688f71c11016e79c8d070a2a3fc48008bf71b0a0ab4796870110a23d0443488791106207410988092036348c3d589eb12b2318436f859714e1015e79c8bf71b0a3bf442d8e77174a0ab470388511e5a3d04434870110f2220c40e82131012406c69187ab13d625642b68c60809b3a645538d851a02005c7058c1d1e4235047768e6f12e20ecc28a8ff116fa1854388900117ee2fbc7928e8f00ba3dcc2a58d9b0e62013470f8efd0a7e3cb454f8ecd00ae31743f98a6b13f6291c5cf8b95019a2ffc0378b7f161e24fc02d902280af015c7d68e99154e361468080171c1630747908d41076625c42568bef1e4a01747b98731009a387c77e853f1e5a3b3454f87471b363bb4747854b17ee1c6473785151fe22df430a8711200216b402d90230d7a02dc19e86810b7e34ec5bf8e6d1b5e1b94337845080df1d1c44b8daf1b5a1c3437486e7133a0db202dd0010a2a3fc43888e991a02382c60e8eed1e4235047928e8f1ee6152c42c8fad10d221e41e88bf7058a39bc5be861512e215ac1c08a411f1210a44f58ed10f56348c72b80f709c21ffc33b405797de095c1e88bf7058a2fdc4b88bed0e8e2a9c2568b7d1a3602a45d6833d099a129c1f781c7037e37bc0ee80ad11a901365538bef04ae0f445be897117ee04e426e84e706a6013462e87f314d6291c0378a45099203cc234883900b501363888e991b0a340455380171c1630747768f211a820ecc5f78f251d1e01747b9854b1f1221445fb8e5500ae0c7c4b884ad0e8e1cc46cd825707a214547f88b7d0c2a40040268bf71caa25c42568747015101367d6886910f2013454f853f0b2e36bc37280dd0b5a1af413e833d08a216fc3378d3a815325c435e8a67158101761d98ff10a2a005c5f78aa717ee0f4416a805d0e6236147058c1d1d32387c77e853f1a023c846a08f251e5a3b347768e8f1ec2366c3a39023051a0ec412b82c5112e39bc4b884ad16fa02a4139812118ba1fcc5608a6b13f6291c6e689611a622ffc1ad8b0f01262dfc5378bc481532c7c3a38bf7052a0ec416285ad0d7a2bd471a8911097a37345cb874b06b60c2405485ec811f379c5d7405d851a2fdc14a83b117de095c1628b7d12e204e426e831f1e7e06dc3a38b431a0a017413680ab1cbe29ac58f8942809b14547f890011caa408c42a4017954e25c425683b316fa185474c8bf71a0212ec5f780e314d6299c5608fad163e05fc81180171ee6013413987f31b3604bc0268d9b0fe609cc00b8f730c2a2df41d98aa717de038c58f817f20463c944b884ad14ce2b047d68a6b17ee12ec74c8d851a0205540da81171cae044459182e7118e0a2c6b285a3020a35047cc854b112e24d439b870d1c8e2ea40478ed11b86274c0c1412f9c3e3d7c06f8eed1a820a1474c80df1a8234047768f7317ee0ecc25d8e6f0a2a3fc45be861512e2400416880371cae398473b823713ae274c355812f03510a16088829b05960a2c2d18774846f325c4d4418398e2017a082cd851a023c84262872d1751013600b8f730c2a2df41d98aa717de038c58f817f204625c42568a6715823eb45358bf709763a64680833d1b360b346cd801712e22df40268b1f01c60cf462288f7095a16b430a83b3154e2fbc0bf8af51ee6408c7928a6715823eb45358e9917ee361468081b51cae0b9c4638d65050a35047cc854b1a1e041478d82910cde3b446d78ba9011d04160a984bb0eee2b340a78237047a061c0c1856108660414233897710720cca166ce1f1ebe037c7768d4111460a6e28a8ff1200206a2142ce6f1002131400e8ed083533e6419a408f9cde14547f88e992002395c724829a802f18545be83b3154e01345f780e3163e05fc8118971095a299c5608a6b04ae2fdc25d83b1052a047404782730fe6291c48d8111002e0b2c654833f050a1ca45f282cd0ab615840498139176606a451142cd97ee0ecc6cd811d052a)) (q (ReplayFast.packedGroup 6 0x28644ce8c070a320db46d0826f11ee0844141405f8e96017c6a2896504da25340788e2482ab2c7c5cf897117ee0cf42d685d7049a31140718f07046e2864167821c81c726d44db894a80f70c4c6d94063802e1fbc5e4806316da2f5a031c01701c62fdc5f783b11bca026444387ef1792095c72582951102343c0908a6b14d20cf427782730c12247c3018ee9012e05540c18017110e2f2472587ef0eb62fdc07183b117de379447a81211a1e29a4277833d0c0601ec139815502fe408c6808e7b1e423a445748f25107a382c48f80970c122c7c79c8fad0e62366c28a8ff1200212f4293836d1b420b4c41b826f105e210c0da8bf70762379447d82570fde1e9c7548063166e27320dace1f1dfa216c5488d071c0a22246308f41062e3cb20c1c761030629cc591879f1e21060e58f8bf707620a5463c882f185e35142d5869901e2089c2ac899d0bb60f6c4c7417f963e2fdc14a82cf094e2b0c4178c2f131e14341ed415597ee246c65481108243005c3f78bc917ad038e00b87ef08ee22d45e4865b11021d6c06780170fde11dc45a8bc90cb622044c1875b16c22dc44928a250a8e27c450540cf930624945128d0f14160cf45078a150c06033c58f892517ee0ec414a82cf1a3e202c1818910819f22f436b8bf080f72f2444385030cae2db403d40638272291c338899703da352c53982071b2e1d942a74017802e2fca02eca1709c5005e28a805d1c1630740318f39002e15c474c90011a0233245e38aa71f5a3c847768d411f32033c5a38d9b108204147f881551ee6152c09781212002145400b8bc71f5a018c02e8cc9019e2d1c0828ff10e223a646808e0b183a2a9c7768f211a823e640aa8f730a963ce46cd8841025e216443488791cae39bc3988bf71caa387c7c48efd062e27ac55080e282ab018c02e80171992033c5a381051fe2382c60e88411cae1fc46cd87f30b5a2fbc2b8814f1d3234045538eed1e4235047cc8e6f178e3eb43a38bc11776145479c900117ee042c81186211f123c94683817f055a05543a7417f9b0a33e455785e513c505567928bf71b0a3cb46078f41145a2a82097cd851c1630746808f211a823c946838bf71bfa3e4454441058ea623646f040cf9d32340402e8e0b183a2a9c77680631e4235047cc8017178e3eb46648bc117762df430a89710a2a225c79c85712002336c5ca83611fe2033c7b9854b1e4a341c7638935055637f40828121a0462d2a082c7470c2a225c5fb8ac9059e129c6d08105016d033e0318bef00ba005c5dd8bc119920d847f88cdb172a3a646c28d011c1630745538eed1e4235047cc8e6f178e3eb45be86150a2a225c79c85712002033c72b8ec7126a39841558e771b363c946838e05111231847a08f2d19f22abc68c806f05c9045e44b863e821716cc0b98426819f095c5e38bf7052a0ec444b8571204625c456482cf094e0fbc20f838904d216cc7938c2f067e109c2728b3b008a32f4116849d085e2df426b84c3148e16ac220810b1ac501765f78063002e15c474c900117ee34046648bc71f5a033c7af8e910a2a345c0e08a731cae071c41a87091cc235047cc80f31ee61c444b88b7d154e336c2a58e6f1cee3e24428805d1fe2045c68b8bf714e612ec572815f07de3b8c24e82990516203c73889b7136a32042684117a0463e4c4f58f3b19f2346479284ea81e73ae41bb40cf97de018c00b8bc7199215c45fb825d02a60554116891d112e093c0a7823d097639c45398ca905160fcc6cb8c3912e218547a88cdb148e06e4067861512e22c7c5fb8a7d18be09444078c3f0e9609bc4db89b51985033e3b0897707aa27ca044cf3916fe1f241c54063802e15c45fb8063178e0b145f7876917e62df46f28d4d131a185463889d1143610a4388888d1ee6395c7d68bc1177614547f88c4d1cde3a648008d01112e1d1c39780f3100e0f4412b8bf71a2e352473884bb038e033c49a88f30ec2354c13c85c3100a16ac2f8808881e739ec7908eed1cc23c946a08e771d1e152c05b8ac915f6408c4588cf9153e21647c981ca816f18541b68da108a101d6429837880c7005c2b88bf7178e0b145f78de51a9a1da450d898d16f2317c403805b00bb005c2b88bef1a2e071c339405b8e8e29fc7878a5880af2cec0954017802e2fca026cb7d0fce01d200bc3b30a2a3fc45be89710e223a648008bf71b0a34042568aa71cde005c7058c1d1e423bb46a0804d1e723e6402d8e1f0e623bf4621853f1cee0ab470380f3024231743f98ac11b3627ec7d68b9f172a3c947968f4100c60ecc5538017009a2fbc02d80f3024225c462e8b7d1e4a12b45608fad1b36387c74c8d011c1630747768f211a823e6473785151fe21c44800805714d616cc56f805c80af408c02b40639ee62a240318747112e18545fb82cf094e2b0c6088da106da04142284063a04602dc59786df00c5041623e8a17046e14642e2877e81e7013402d80170e8e387c5538e991a02382c60e8eed1e4235047cc8e6f12e212b41d985151fe21c448008f251b3603cc4b884ad002e013402d85ad1b362a9c3988d851c16307474c8e1f1dfa14fc1d98bef1e4a3cb46808f211a823bb47cc82ad1cde310c73b8b1f1e7214547f88b7d0e2240041f785b300ba3dcc544885901ba3eb44348879020a400428a8ff10e223a645538d851a02) (ReplayFast.packedGroup 6 0x2234214841315962b2443c805d01ba07741e880ad1bde235202ecf251b0a3bf439885151fe2005c8008bf71f5a17bc3d58f391a462a846cd901b1efa3e3c33b8ff500ba1e94467842d1402022203dd023002e00f44de874900f602a65128925178e0a8c054407b8e223dcc01e8e991a02005c0e28d171c16307477682e7166a35044de87491e4a3a3c2a5885107e214547f88b7d12e239bc7308e7704ae30dc299900117ee3eb4434887900f602961f88257038a08bc4de8533089204e40468b3f02ca068c59184c9152602bc1358df880f713845578f2d153e27ac3d58d23203614d45328ff50cee01be7c78f7d1db22c3c79c8d2107a20b1478f8de509a616743658a41107213ec05b888d1845018e30a88d90ea6326a01ec03d17e5017e21f80438abe320a01ec017038a00f400b804304ca393c04b86530c2a221c3f78b7d10221bdc2d6837d04ce01e43d04043802e07145f987ef008501768008ff10a2a1e8a021cf73007a387c0218e0b0e622fcc72b87551e4a0c5c7968f391e8201747378bf71b0a31847c1888e80bb3df400b86150c820fc428a8f5f01be3bf45318f3b1fe2221c39b8c751d8e2f245be89710d0a16dc7cc854b00721f447d687110a6640045fb82571f1227ac3d58f8f02a2408c1678079094e157c35c8d0f00be01ec133834b09f62cec48f84311e321104315404397e6221c01c8043002e14cc1f88b7d00de3b1c5fb8063059e12ec64c86b912e2095c0af807b1dc60a2c02e406397e618543ad80390086005c29983f116fa01bc5e48bf70976326435c888712e22c7c7a88ec704ae018c08f812314d20694393807b00ba0d2c02f8d9510e235444028c6c80f7185404a834d087236544d982791aa1018e0218c7f0fa22fdc00b825717e6221c0378ec70eaa0fc425d8c990d7214cc01c8b7d12e2018c5e4875b002e2fdc1398095069a16b435e84390d961e845a6885f146605f4495406380ba2c8c13b834b00c501760888bfb05a201144d98bb7187604c421e4043808623645f98b8d0eb6221c0378971179234e456b8cb915fa2be449487eb04ce157c48f887d1376229402e88e480df1fbc5f940438072005c200897117ee12bc01e82cf17e61fbc46c8b8d0eb618544438bc915ae057c24e80431e160a6450c85af0fd61d542af887d08fa3a5c4da89b7190d018e2af805f910e18543c686890e6a39ac276403d87a22fdc162803d1116005c3a1803900be2fcc30a8257038a0eec5be8971016e26ac55284bd16022bec74b80630fde34fa031cd4d07e214cc27d81dd1bde130202fc03d0e860f445fb82c51116005c1dd8aff17e61d4c5c687eb087e02da01ec039002e2fdc1628bf31a92071463f8b7d12e211946a687ef0e6900e62b3801797e6005c03180391c9614547f885711e222e7c29c804d12e2075428d8f730fde40046c28d01007a3eb40bf9023095a2db45f78d9b1e4a089410f805f110e1fbc5b6875b10fa22945358b7d0c2a25c45fb82c517fe077420c806f17ee10641628b6d097632646a78e470532261c136406f80de2c0457d899d1d2e0292037c0b71822286c50b891506e1017e0378b1f110e1fbc5b6875b10fa22945f7853916fa18544b88bf7097631fc64c81551c8e09cc48f8b23012e26ec4df89c101463c1c4078c71142e286414c805f09c501be7058e7b0e62343c7488f21067a2ba441e891f012e028c4cb806f1c3e165c31c8a63035100f62b88f1116fa18544b8865b019a34b44da8ef9095a2b7201ccbf7002e392c14a80630fde221c5f780f10ae202640908a6b16da299c53482571102343c2778267044a156c2b08ee90c12247c04b8439007212f44ce8761050225dc05e81fb17fa15dc2d5838f19f900e601c8f3900c600f40bf8f25002e1fbc2b880f11c962fbc6cd809902422db46878a6909de02d46838a6704ce247c04b875b1102033c7d68603044a340473d8f211d222ba441e90230a2a221c7f8900106da368441b859510863e24702885110d221e4441881d0426202480d8d230f5627ac6288c6116fa3d045238f2d132e387c03d40b59a0239ec7908e0b1cde395c2064039807a03c45fb83b1002e0a5403187ef110e1d6c5f78571058a25c4774812116da21f412b8881044a22d405a84bd133a30bc3a58e6d065200e42e887bf1f1902d6078803d0242005c5f78063044a221c3f7875b0ae22db443e825706da368401c407b8e62382c18b403994d62fdc1628bef07a225c41d882951a1e244419e89df123e180c04b8b6704de306421c8039063a014418a8005010a235c212403d97ee0ec400b8e4b052a018c3f7888717de03c42b884bb007a2c7c05a8a6b16da08942ad856118fe1f4448d8729084a047414a82cb16463cdc03d8d2e823b23845f28b7d17ee29ac08e8a69097606146878e4709ae13bc1368977148e094a05ac7ef17ad00f600b8e4b17ee02d4535811d007902d600b8bf702fe2fbc5e780b482ff15ac03140f180c615c400b888715322db45ef4063802e392c5e4806312e23c4428d8dc9110e1fbc3ad8bc916da21f44528b9f12e22df430a80f1110e1fbc3ad8bc916da21f44528b9f12e22df46e9861517ee12ec58f8d0f067a247c30189bb1e0e203c50b8a190532267460385190ec211bc14188f712c61d5413740f1963e343c19e891f0c0626ec40789ab142e))))) (q (q (q (ReplayFast.packedGroup 6 0x26f20bbcbf700ea0b3c5f9889717de005c48386151b2a28fc5be8ba302ee2714228809705c5099679c8e070305089e03a8a8717ed0846510812883fb284c113402184222b6c0108f5703f9093e6a0824e84a7005c4b88a5d16c509467c78364849f3cec5c784ea849b3a94159407580ea2fca118c127100a23e20bbc8051ac101d603a8017091d0476746804a810b025c18e4075810a05dc00b8a6d17d22fbc03a8bf7049a161408e8230849b02140bb801714da2fa403a8bf7049a05dc00b87e4849b0a5438f8add1d9e1c8458c8bb119da2a72118ca251999089e32c8bae83073ce40c18f2514ad05de042801702ee297438f82270ae2328c4c58336844f02140bb8075002e2fdc1d882311552089a118c0170e3e08c4113c345044d08c600b8bf707620e7c4b485d709de089e6a38b7c82ef2fbc042807517ee0ec41a08567087604741d182d302ee225c00b8b171466241c779897b17621f9c5e08b5517762cf41fc876b13ed05de00b8b1714ba31f2097c48d02ed03ce43487ab0119021600b824700ea2fdc11382950ae20ec400b8b1914ba2fbc079812f04620b4c53982d10a9a16c40428343084a027c04d842f06b508c603a801716322fdc1d88227174615c45f789071ef603cc52e82950e8e0e7c1d083450462248c4948de0846315341fc8c2f1cd902165fb8a7305a6005c5f78de5120e095c5d18543112e1d1c58c8d27155211fc2ed85d709de14f45018ea106d6025c3dd86fd067630ec0428a80825f005c52e8b1913221d4c4918ce1025d089e00b8a5d002e01d45fb874716322bac3938543087624a47ae41f7827a256a079cbf71a2e070453980f2825f32844a84105812e127a047c92d194902366918bdb03ed01d600b807514da159c03a8a13002e023438f8be9011e005c38f8be915ba284c44b8747163218545ea8c7d141224643b98b7d17e9023603a810517de095c4b68a13002e29b444b874716321854483808d025e089c1188a6114be02d455e8b7d016d08c65f783d117ee0b14492801714261d1c58c86150d2215345048c151232012c2e282f0844f005c4838a25124a25b45f78257112e1d1c58c822714c2297c05a8abd06da33fa113c925002e00f450987470c2a1a4422b8bc31412305400b8907144a24944b68a130c2a2aac6f485db046214743738ba306d504be4b6827d0c6a14cc244410597de005c03a8a6d1bb501d638887471b362fbc7b9801717ee01d45538a5d16fa150c4b88ba31362079c5ba8d2504ae071c3f9891d1e66017450b8c6f1bca04142d68ff108ae22c479c8e991b0a34047768f251e4235047478257038e24747058e6f1f5a2fdc72b884119f204bc52b8fa310d23e244f587ab036e19dc7c7821114222b6a02ec97116fa225c3a386151356201c21480b713a22754397899d00ba09bc113814790a617a203ac07517de159c044407592e22fbc3fe8567137a095c0e2856717ee225c3a380171632150c03a8c6f143207ec483814717822d5c1268273069a02542d68aa91a4e10e4779895b1d8d093600b8907143231bc50b8ba317ee09344e989d5049e225c3a38ec719ae215c2e18370849f10e404b873314660f5c2838501164602745db424d802e2fdc75a8e1114660f5c04b85070b3e0274591414796fa297476e87f31dd501d65be88970e8e005c58c861519d626ac2148807016e29fc5808afb028e2f045ab86bb00ba18545be8429135611441138074828f2df400b8a5d1dba2bac0ec8ca1028e2eba02ec5c3100a2a5402e408f94be023c2c24227912e1bf43b98c5b04dd087e509865509d2182a108cf3908a507ee5fb8a1318de159c6f241f7836a06e44ee41b79ae23e9c0da8819036e084a0f6c7ab036a348c0dc8fa883cf29745e08b9d16d106de28a81b8835300847ab8eda802f005c5f7418599422d5c5ae892315d505de60b8177156e1eac69181b9030a3e3c4348879035220640db901706ca290a0efcd231f1e06e433b81dd8352290c40c9017036d06fe7c481848027003400941b9a0361c920dbd023170906d681188828353408c3364185909e219a0c1c84f10a105fe4648df482fb23247bf417798c23dfa025c04b17dd055614781f682a303945f941219122169a057c565015d04762b388e281e305dc5f940cf9786033a06ec1c118fd00f658084f480733e045fb4011802232a200bc039007a005c65640cf963a1cf2066cc5314a102f64b68d08816b249456082a7130102be2008ac6815b1d1c68d86bd0786099c0ef8aa2807b005c2b3803c811b225c31985d1152a302437b88ef1bcd00f601e80170113071412b8bf316fa1f9c4b88615174e022448e822f113e1d1c4c28c7b103e212c4128845135e38444e8847d133a170c3bf81670b32286434b4089974e2fcc5be87e70c2a1fdc4438bc917a230c43c68b6d0ec6375a01ec03d17e501ee44b8a13016d00f600b85670079017637085f0807b3e247378e57002e00f40e28d171c1630747308e771d3234041738b351a823bb412b8c37137a1d2430a87110a663dcc8008bf712e22df463a80631fe214541f8805d002e0fc401e8257038a30dc4de861517ee11247298b43011a2cfc0b28b23012e0a1c3cd855d147e36544848451138a09e45a78f7880bb387c270807b155e3c9431e82cf0926122c41f8a9f1b2a152c43389eb016e) (q (ReplayFast.packedGroup 6 0xb4c49289290bee3eb40c284fb004200a47648c4710e217d449b85ad0c2a1e4a014cbc917ee0ee41d08a3307e225c45be8bef163e11f40bb8ee70052025c049853b01ae1854070826e82f702e40128bef00321d1c58f8f7b025e14547f8871112e23dcc7928bf71b363e24800852316a22bec580817b0e8e02e458f828482f73eb40108b0b169a00a404b8e1108fa3a5c764417788fa25c45a6833d125638440bd8f0480532fdc1dc8bef04ae14cc0e4848903a211d4014803501aa3caa010ce0b07ca3c0c70f80df049a1cc46ff8a630b6e3e6472d886910f239bc0828f391d32093c10f8e5713d6295c01087ab03bd04be4b88bf70772071412b8f17163e1d1c52985fd15fe103c38183a505a605845a48177074228cc49540ef824a13f204fcd2301dd00965538f89003202e45fb81571e4a400470583e51e06387c73780df059a3eb40da80b9059a3eb400c8e0b07ca3c0c70f80df1cde3e245fb81571e4a400458f8f390e8e1cc414a802505a60b2c2fe85231fe212f428a8bef1b3605543038dff020a0f541e58b23013e298c017809b1cae341c26b842f176a11b4233852116562fac0978dcf1792085a0dacf730e22366c6ff802f1cb6018c7f8851510d221e40da8819042606e469187ab13d6395c02e421794ae03ca012c01901722fdc1668d29131a0a547d690010e8e018c7f88515004a334476487bf0ba204bc3f78885013222947748da10b8612f4580899d0df2243c7c6402580c614547f8801901722fdc5f78257059a34a44c6882f1f5a0ee4800859503da1fbc1118217179200945fb80131a5209ec173898d163e1d1c291854112520cf430f860516da3a4a012c26f000a2df41ae8f110212291c04b80a30f3e110c7958025084904be7928f391c160f947818e1f01be1cc46cd8dff14c6341c5fb8157005e39bc7c48e9903da087c72b822114ae04ba012c025019107b67928f391c160f947818e1f01be1cc46cd8dff14c6341c5fb8157005e39bc7c48e99043e395c52b8265176a21a409488790e1e07b2173c4bd022a31e41bb809b19cd0b3658f8747124a0a165e3832d14ce29a405a4155822a2fdc1dc8bef04ae181c71c826301363dac67340b997ee05540b98171093611d44c1846507720ea451f85f70926122c24c81c50a662a4c1668bef04d20f2c1428b1f13fe02e476b89091de618d438d8aaa850b1f44581415597ee2a9c58f874702aa2df44b882851f5a3d1451981fd0fde22145e48f111b9236742568a6715862db41be805f016e23d44e086930a1a252a0fecf250e223dcc00c8e0b07ca3c0c70f80df1cde055c7c490011d3207f46a0824f1cae3e647d189eb0f561f0c6cd8dff00ea3e3c33b8d9f00c62c6a172cca11b390a1624d815502e62fbc3e8807b84ae25c45e384ad0e8e02d403d8277144208ba0aac4930936122c24c817102e62c7c14a8427105e24945f782570c0e0a140aa8909050e14240768539059a0cbc68e826c859b11b476f42b39092063c33842ad9e8a2c7c51985b4854f2d8c24182a3931a268214dccbd0dee32cc6e5429189de3a82143c9831ec90a16303804a84d7159402b42538a660fc45ff8f63035106fe1a5828b184902368008515011903ce60b81bf0e1e03ca0fbc1f70bfd031e09e8143021224ac2fa8b4d097d03160e282570bea042203dcb7d14263c6c03d80c5018e12c4176405180a220ea118cd6b04cd089e5128c20813b08a404e81ea843f39bc70f8e0b020a37fc5d2407b92da01ea0fece6f015505be0b78cf481e3113c58f803d019e1d1c1c18a2512da07f412d8f1701e2273c137882b16fa1c8a078c8a70e8e03c41b6882910562bec70941fd870628944b68715139e09bc5cd861316fa114452d8a0d105a11e20fdc6fd0f0106a65ff88d482ef1c0c2b88b57038a3c5c62c4129982e06a40bf411d914e1492082c7e11c3e382c3988dff149903d64bc80f4817b382c1f28f3b19f23c044a240778fe6262c5b140759e722e9452b802080bb1cc44a28f39176a1c4c6838f3b1bfa3e0c6e7402f9d1e1cc4531401780ea15ac5f9802f00ba29b400b402f80ea01dc01780af82e605c41a483f7185501de03a802f17ee0b3c03a8bf7052a38ea02ec02f17e601d45fb82cf1e4e2fbc75b801116760172025c8eb167500be5f7802f00962fca02ec01714ba053c4d8404b96fa25c403b804b17ee01d41678897002e241c5d18ee103ce2c5c5738ac915ca2eec02e836d07f2290203bc56b00e9012e00b8ba300ea323c129402f80ea00bc5fb8e54805f2fcc0bb80af112e1d1c5f781fb00ea15945fb82c707a202f4017803d002e2c6430a8257038a012c0b9817108ca2e8c5be8d2d0852201c05b89d513a22bec564810508fa32ec1178bf717de01d41638c1f076e005c5f98ba303fa00f41e88ead00ba125c02b8a27120a2f6404a807717f904160fe88970c2a005c0938633181208c410f86f713fa30640828266809701d41fb8bf7058e02f47718c8b05320a44604811d0d3900be03a889703f615945fb82c707a202f41fb86150bc617241138ee305d20a6401789ad115a1ab45fb807507ee0b1c2b28ee305220f443a381fb002e095c4de812900961a7434b88710b861e72057c17717ee02bc03a417792e201d42b28bef011201d45f78565038a2fcc00b8b1902ee0d341a58b3b091e) (ReplayFast.packedGroup 6 0x6a47ac8b25168a022a029cbf7058a2f1c3a38cf3005312f40458028808b2fdc14a82c500ca2f1c3a38cf3097a045404586f9061e0c0c17e89e911ae3cd2016cbf70772071426682db037e094c135812b069a3ab45418b3a804b00940088971038e0b6c1f7838116fa291c5ff80299eb23cd2012c011004200444b884cd144a2fdc1dc83ef0256019400f8f35024216ac0988ed30ea20c5414e402197ee040200fc12b071a0c447568ed3150a015a008c011038a007c008890700322c7c3a38a5d174625c40108c930e421f8c31289cf035604745dd8bc10b2609ba010c97100322c7c3a3802105a624942ee85f70a0e14045f78a3304ae1ccc7aa85f51e2900862478ba3120e2c7c3a38021050e2fbc519825701da2fdc2d8825712e20ee440b86cb0a0e17f427d850b0a02074404d809d0862025c2d589671c210086483894b0bae150c5d1829080232a9c00f8a5d0022071c4d840118032382c1f28f031c3e037c737801f14da3eb45d18a5d0a86241c7c48b1f0e8e008400f801117ed00867b9848f0e222df44b88e9900ee3bb46a085ad1f32366c7508e5b1bfe041410f8e571e7627ac3d587c317ee3dcc7378f89017217f47928ff100ea06dc1284011876a2e8c52e854314da241c58f829500420a545d1854314da241c58f87470fde1fcc2d68bef0b6200440858e7d0bfa148c5a984bd07f20552010c021004a0b4c49485ad074220bc05a82a712a214f40d88b91012e05e45f789171876095c5818d9707aa3c5c05d823f12ee10c421b8cbd118a081c3c440258e8e297458f85fd0a462c2c5f784bd122e181c2d88011160604540aa823f11fa098c1ea83cb01363a9a010cebf01722c2464f8ae51d41007e00f802d1682006400f8029004a2c7c01682d3004221343a38c930fce2e9c5ad8523139e2bec5808a1f145e27bc763402d803e071401680190052007c0788bf700321d1c58f8c9308fa0ee469483a1069e28cc66989a30b0227244b5826f1202184c5be80530ce1009600f8019005201143a38b1f19260092029c82d1056306c243404580321d1c5d38971055a2fda016c01f1ef500a65fb8019003e00a47bd81c5163e011416989710a662df40108bef137a095c0e88b59026e07245db8073012e029c0628005021209b42218a33005a014c02c80710bb623dc50e40c5826e2edc1698257029e2c2c08d80c51661011600f8533038a00845f789bd0dd608e411f8257109a03844928929124617742fb83a1069e28cc1ea83cb008a25dc1f885dd124a0e8451985f7069e2fdc49489231a0614cc0e28b7d163e1d1c27d8431197a32dc0c885ad067a09d40638e9508ea09bc4848cc3165103865fb8021003e00a45f783b900323dec0e28b1f07e225c412b89bd109a14cc3a385fd0a46053c58584bd169a03140708a33144a141a022c5df0089031658f87471d92311c2e8894102c621c42fa893704850116681870302a211cc06286f08053007c20081c5004221344b8853316fa1d1c5f786eb029e26f412b8269047e08e401482d3124a24a449185dd0bee2b7c283838917ee13ec51984a71e32132c0228eaf0462031c0a840459daa32f47778cb70de204ec0eb40299d822c7c00f8021038a21347bd8bef137a1fec3758239047e09a412b814f12e22df45fb80b9094e04bc00c8b1f0ff62fdc253807901322f242008747007a05bc5618bd1172a00a4764894102c6257c452837080532fdc58f87fb01322f2429981c50e8e11f40148045018e09ba0b7cb1f0e8e151c5a689db01c203bc4a0412f9a52365c27d87371da9038623e80451255007e00f8aa6816b260c151401f963e1d1c4b880e1003e3eb44928bc7065a12b402eca670169007e7c48711003203845fb8e6f1c160f947818e1f01be3c9400f8f731cae366c6ff805d13d6055c0178e5b00c61eac3e1809e81c33b045be8971012600845f7814f01c204f44a080ef15922b0c5b040e1803e2fdc05c802117de038412b80d7029e2fdc1dc8b7d12e2024c58f87471c962bfc207870311b205442d985b11e8a3cc447d81c314660b7c5f18cf106bd038612b80d7029e2fdc1f784a708fa011413788fb12e22df404988f70a1102e65198a251e8901164b88b7d0c2630fc11b829900760382014c47d17ee0ee458f8747007a199c4408a0b141a0dc4020823702de0d7a00fc97116fa008458f874701722fdc5f7814f04ae181c52389fb173e035c00f82d305a229cc1658b230a46092409b8b011ba607cc6e58cbd023632dc0fb812e803f00845f7825701ae181c0a780b917ee0a5458f8747105e05dc0108bef04ae035c0a7801901722fdc388897116fa40044928929124617dc7d6801106b60d5c1ae80291fe214540f68dd31baa32dc3068cbd053619c42188045003e16aa0bbc52302ee12f441086f882ef2fdc14a8b1f0e8e17f429184bd022a1be463c88fd01c209bc47d895d0a1104be6228dd481c309ec3098db281af227c442822c813f40047f88515013d02e60108bf707de0b3c14a8ee2812724a449182e480531d1c3778aff16f615e45c0868d156900961138383169e2ce413782b31c0100860108019174e1d1c58f8c9312e211f44e78e111466025c41888330889008601281c517de095c78b8d9b1f1214cc05c900100322c7c3a38f7b17ee3c947b98b7d0e2204bc7f8851502f6))) (q (q (ReplayFast.packedGroup 6 0x3ca457789291942291c05080cd035100967b98e5b10d202343d589eb153e087c74c87ef1ba637245b68a4714ce343c0d48085008500160028f73003200442b8856b0ace2c7c2268ff11e72387c70583e50e623bdc02680df1cde25c43888bf702ae3c947c48d9b1bfe0414531802f1a0e396c0128b0115f601747d68869011a1eac4f58dfd049e31a474c87ef10c637245b6888109c500967c48b1f089a3fc44b884ad0e221d1c5be8cf31e522bbc7d689290b5a21a4650808d16ca3ba43d58b9f00f222e2002cf250032387c70583e50e623bdc00885710ace013406f8bf702ae366c6ff802f17de181c14a856b163e11344b884ad1f12001425e8b01022a23f4012805d802215c42b38b1f12e212b449280c100b900967d68025043e3a643f78863110a372430a8b6d0526299c55f876117c211b402f8097137e270474d8f2a804b3ce40268e0b07ca1cc477b80df1bfe298c6838b1f089a14547f88e6f12e21c443a3900114ae09940798869011a1eac72b89eb176a04a474c80990a3637240ba88a5004900167c48f251e7200442b88567009a006470f8e0b07ca1cc477b80df1b3637fc5318d0717ee055c0178bef04ae15ac58f844d0a2a3fc44b884ad0e8e2df48008cf31e52186c5778fad125216b46508b65148e3ba45cf807901e6295c10f8e99044a221402f8c1116da180c1b68da1012e26fc2fa89c104de028c0028f2b0bb61ecc7cf894c80f33d3c6688079126624c413e883708fa187c26a40799e9a31a45958965090a0db2033cbef0c0e3cd414683d117ee0b141dc8b97022a05547ac826311fa0842010c60702210046033802100222fbc6c6823b0dd605644328bf680cf019c4b88bef05a600840088bf718aa12ec7848cc113ea2232033c06700f21d6c5e48081011f263401281d481031fbc3ad802100f72fdc1dc8e0f128d01e60088bef1e1a00e2033c02117ee0b14008823b00ce1d6c3f78bc917de3cd45568f091bee263401c80fd01ea0754431815f14d614e4038406784b60044028cecb123a288401c4021802208ec01080510dd62fba028c01102ba0564028802100ce2fda028c7d1004200446ed8bee8043014458f801114aa008403bc223038e2fdc01c83b9007e29cc51088e1198209c464082990c2a2df45e4807712e23c4449184ad101e26ec02f407796fa25c478880e3046d01460088021008b070c639803917f500965e487ef16da28f2010c747002208ec5f78b030e7200840af801901322f2412b8b1f04e6181c5be89710c2a146c7888dd5088e311449485d70856067c07187ad03a626ac50c821c804300e46e8401180421f9c008801901022fbc0128c57140e2df2012caa70043006400880210e8e3af412d8b190c62176c07485430dfa1eec13e8bf7008a071478b836d192212f40a284ef004a24f4162808b04d900960e28bf71746297438b8b190286049c54e8533004a2df416781850375011600c8e0b07ca3c0c70f80df0e6200440108d9b1bfe298c12685b71e4a3a3c5fb87471d7a096c58c86310bb62e8c13e80e919f63e245f78a5d0a861c5c737802314da3eb47848f390bae292c6838f5d1fe22f2474c821f1cae1c4452b8bd30306305c690886913d612343d5817d1f1e19dc0db8ac900a50086010804516fa071400886fd0e8e2c7c4a4804f9e2e32442df81850c2a2042012c041003225245be8bf7077209f41af82ed004a0a6465b86f5067a2404491877a808b2fdc1dc80210a66071400886fd00321eec13e8747005a0b3c4a48b7d1e2e3244020807900530d7c0128cb70de9009658f8c450bae179c77887b280432fdc010801104fa0b14029802880432fdc0ab8f250e223e245be80191c160f947818e1f01be39bc00880230e623ce40108f73004a013c0128b1f0e8e0112027cfad00ee2bfc5808ff1009e1fbc5e4851b0132366c6ff8a63005e341c72d8869013e1eac4f58dfd1f5605d2027cff11d32350472b8f99017a396c0274025804225245fb8971004a2fdc1678021002225240298ac3198e0984114817300f62fba012cfad1d7e00945648ac303aa07f2012cbf7059e0ee4008874703f60db40208f1701ae070c0e081730916098c06182ec804300444a48bf712e22df437e805100ee12f408a802514e63c5c047802100ee2bfc7f880511f5a00640088f3917ee055c79287111f12382c1f28f031c3e037c73780230fde3a646a08e5710823e646838cf904ca295c434809f0f5627ac0948bd31b35023e5238351011e2c8a012c3b900221d1c2d28b8300820704012408f8c2e04dc77f81f280ef0044029c6fd0f761d1c1954051963e1d1c0108045978e25c4256892515d60172010c747002225245fb83b9059e00843a3801112922e8402081fb19222b0c1308f16804b3c5c648402193423c9c19f8b3b01ae0db464880410b4900460128021174600444b88a5d17ee2df40228101178e24bc047404597ee297458c874700a2123c5fb804517dd01461968100808b01442d98864804b00840088362804300445fb83b900420b4c0128925004100962e48bee804300842998011004a1d1c1f880711e690086022801100410116012801100a61d1c5e3804500e9014e3a38025178e014c5e38b7d12e2291c3f984ad004a02b2029c05300eb2c7c71a4053802200945ff805280e32ffc5fb82c500ca) (ReplayFast.packedGroup 6 0x2432018c031008e1d32048cb1f048501663168096805717741d1839f128e02740fe8bf303262c7c5f98b7d04aa08a45fb82cb005628cc02c897b120e2e8c23f89fb13b6270c4e6814d0c5e06340f2826e80b309541148165005605ac3a4852317ee0b2c1318b010bfa2fcc11c8a330272291c02c82af002e043422c846101a6242423682a912aa05ec11381eb03e618bc04889cb0436082202cca470272132412a8afb160212f45f982411466041c57d8b0114662e9c50389fb1472144428989ff139e0f2c316805913aa2722083c1f3020e0a040fa885710c2138c51c8c0683eb2fcc762410797e608e411f824113fe25dc0838207086a1c1430b419396fa2c7c3a38239047e28cc0fa824d0e8e291c0c98b1f0e8e04ec10bc7ad0bb1064e58f8a330486064c484810d08b1064e58f8a330486242422e845912ee1244140852316022bec10b85d90492138a0c5c18b03261b02126c97b120e2e8c0f68a7884931ef43d8424392961762118c62f03d5086e10d85fe844f2e9c0c7c62d138502762ee8947074607f43c8822f0e8e095c04e4033831e00cc360409d963e0272112c4b70f1505e64bb851f010903f607e82b502f1027651985d9121a188c04e42238dfa0de2110c47d016a018447f862304dd087e3148266843b2fcc12089f90dfa06f43c142178bb228c4486821193ae188c4e4420b969a2d2457541fd97ee0ee41cf8a7283f7173c4a741f78476054c11640598b9e18b402c86c083eb27e40d781bd0e8e1ed20f6c13d024a05342f5415b82b6052436041e58d5a1e445f982410dfa1a2430c875f0aea059413141df827611620ebc2dd05ae1ab20eac8fb04dd074e314858683a307bc61981f0839322143ac419d96261f043d84195832a067409441c18cba161a0a7cfe51f82053a0c1c1831c9905f60be8e28837f05f471141bb8e1606d633f8643080e0f9c3fa81b18fd206ae3ef81858fba1f6c0c1c3eb03030f840bec1770579026e4c5860904e61fcc314809a82f715cc10540fd81fa209a0bcc0fd070d05de07e83c482eb3ee40aa404d809a39120b7c04d1c8503f641180fd1af103ce0798e2c828b03cc715404d81e601347174101828a3852079c16f0d0e10141f480f3020237720b7c1451c31058e0a28e1682ab3f1c0aa41519f8a054207acfc30a9203d47e740ed9a1a03b20abcd0b01d905563d780f51fa505463d480f51fa1053e34180f51f9905161c8840301e60f4a076c39701da0aea071c6b70b5a099c2ea80e2828709c4071412f876e0a8425585570af904b6309827b10ba27b4324412984fe234208ec2971771042e1408a4881e70f640798db7020b36b46d786d481e703cc08580f31ae604146c58d75072e03b439d410b9b0a3624085411b80be069c3df826e81e7046c6d240ed81da3562078cb0d15e5017611d822a809b047434a82b905c204046ef82f9009a35cc0788d7b00ba19aa026c05d056a03cc6c88da7009a370208ece1d1c360b64347810187be047408d8da7020203cc6c9411d9b7a046c6d18d991b7636bc6168dac823704046c7810b9ae6041607e8d76820303f40788d7c81fb0e6415b80ed1ab503d67e48a371f9503ce0788d81075603b432340f1874e0e546ae80ed9aaa18bc6ab40e997762c0457640e38c9a16fc2dc40e1827618bc2f940df819a0376325864d04cd019e58f806701ba240c06b40dd8b5a252a06bc06704cd03560c681950d81033636180c5018f1b3c13740c58d86060435f40c18f6a31dc3d940bd8da21b4c05340bb9746262405cc905016b273464289c6815728a403040a7973a2e4c60340a39166230427b40a18d8a31dc36340999746026204eca3b0bb2025a04dc64b0c01026648389c2812f1afc64486c0811b1a646448696810b0a5c2a8408184ba08ca03fc9c303ca272203cc12d03e9019e38e87ac80c3272c65789c880bf1edc64a87b080bb01346df40598db61b74603404d9ae60ac4182830b1b5201346af8d6f1afe0ac418582bf1b5201346d58d911b2636146bd8d6d061a3572026cd991aaa30a46ab40079216001a005c8cb0015010e395800680071bb400140338c6e001a017c5fb0005009e2f08006801300242c8800a804b00242c7800a804300242c6800a803300242c5800a802f00242c4800a80230f8c0044001804e0002002cbf3002e00442b3800514ba15ac2b88ca31316150c19b400592e21d1c00885710ace12b45fb8019058a001401f823b077200442b385610ab615ac2b88021097629ac66082ef05160c9c18482fd060e037401983dd04c603ec2d5807f019100660088567154e0062010c97f0d7900660028019002215c42b58567163e113406e8bf7097600fc30a8b7d02ae3c9470f8971095a2fbc6cd82570fc2037c0128fad00423dcc0178e990fde3c446e48a6712e22db4687833d008609cc4dd8b23046d00be3888f891fe239bc6a08e8f1cb621a404687ab13d6093c0554021807204540104025963e2fdc01f83b907260e6c4928e391dca0bbc06a823700b220846f5826c800b3c94008856717ee055c2b8804d0032387c70583e50e623bdc06f8d9b1bfe298c7478bef04ae001449e8f351f120b144b884ad0e222df41dc856b163e11347f8805d1f5a344c01280110ae23cd449e856b163e11342d589710e8e2df45fb829506ae0d6c03384bd00c2)) (q (ReplayFast.packedGroup 6 0x17e2e687bf00bd0e9e7928d06874708fc3b6424195fe090202ecbfb00b90e7625e838d094d0e5e2e586a886532fdc4a589570d520ca41cb435797ee0b3c63c413f8282049409f83568737194451480a085cf2fdc1638c2e828b051471880f302022032076c0ed17e506164b682e68307060c0c2420598c6081216ec7ef0735043e08782dc8713193c1c44269914209a20e0c9730381063e5d8818e86571bfc195439b9792081a04ed017209a02721ccc0c704de188c36343978b8a0bba1cac89717110e4e2b582db1a990b7658b82dc872300ec175438d871a2bba126c53304990e3e59082ba871b3314576438b82761c840f5406980d20e720c2c17702c6389c65f8e63030a333a0d5caff15d903b60d580ec86d728a41b5411d8dae04721c4c8b3122503164b680c4870f0bec37c438592120a9a134cb0504d10c9619286f8837f11f40df826e83f307e456c43658f1e1e0c0b08364823b04746034317887e0c5a1bec5bf0d350de60c6826686ef05dc1bb423d847a1db21bbc287197d0dc648081ba86d718b44e443578c220d5a1b3c47d0f9e1aea0fec907146207f2076c8c31b8e03b21b2c1bd08f90d8e3e287c7180d0d8607e889a840b0d2c1a6820486bb11941d4410b8c4e042a02cc5d9116e0162085c6e302150d6e4eb89ca86af09bc23e876686a3395c0da4145828a35a2079c0f31ad10b864bc82e0869315c467142ad8cca0ab208cc10f02310d1e12a82a0848b154c1224227844e19f21a0c341076a251a134ca1904d10d1635d806086770ca44d24337942e301a076c0ed07d90b7648382dc86670ed4212894685d3188c3b340cd818e0ba406642f9827e0be2113ce57044d0b2e2d682ca85cf284c32882e68597241c0dd429b818e037434f417b853605dc0bd8d84848b12e428b83bd048a1db2115c5710ace1292102cbfb0455019e165833300cd08067418e85040a080420c433584d61872199c6a7120607f2160c32105810c9e53d8a77134d0c7e459821681af1a9c06b42cb924616b438e8c6c83df0b2c0f7431d806a1d3218bc267038318a40e042f9824a11f431180aa85bb16b416e42f197e631d417c864d05e10c5635886b509290c362ec8c8914620c343258046861b188c36042a997920aa2185c92319410c265c98b68860f170c367869a860b09c407142f997e631d435182f18136176451882670b5a240426842b194620ac208dc36f04de173408d41bf91fe02d208fce1f023d055e5f986150c89047e0df87f8813b1f4c0ab402f827a0272001c02f0006047a174cc850d910b9e56e80c59452282a017ca310bb21afc01785ad01890b96063869c85c32f1c130c92504c103162ec8a31018a011a16fc5130a2e30120c9cd2b1ae6064a076cd731a5603b20becd7302f906ae6b98d2b035506fe6b981be844f35cc6958226830735cc6958182830335cc0c041859a5635cc0c2404d9a5601346c342dd946217544a541bb946202420dacd2b1a6635cc0da88cd1a6e06ea0abcd35102a055a16cc5d9018a243216bcb25099e0cb2166c5d9163e1ec2165c13b0f590b0e09d8539151e291215fc15304762b3215ecd731b3204140c041779ae605da15dc5d91462255a0bbc177020906d65b981b483772dcc0dd42618ca2098215cc3290e950ade58f86a715ed0ad62b289e08567193c51e411f8246047c2ec8c6c8563084449542af94fe1c0c19542ad979a0aa63f781c88523137415340f3852232740798e3e854f14cc25a42a58cba198413342a3940a0b4c1cf42a184b617643d84143963229fc3a387b8823304640a14059946201620a1c6b702850a7632e866106790a6e6cc80fd9ae603f20aac15510ed0a4e0aa886e828b051471f429181e63902103c64f040d087611d821c83a725b430681d284bb2c7412e42418476090452c87828413049c10441c18fda18340e0425188120942127c5d3049d08961df82248513071c3a4887304510a1e0b188ae850b1fcc3f88adc82a33ed40a8428194a62de45b4421b8ba6086a023c0911202011a13fc25b123909ae1fe83ff04c505d60ba886e81eb3e845bb8fb101e909a65c3873e829f234c0a742658bb2253a130ca2b1805097645f84fe84a72c4458e86ba84a30d1c14482c31535093e3a28142849b04dc52241d38cbe074a124c8ab0491031e36680c68487176436141c9916607220d8c25b04ae1b120bacad102e9053e5698ad1029d03d656880f482c70d9c0b140ed86ce03b40d88ea2828b0d9c0a2410186ce04020bec0ed06ce05f2079c36701e506d61b389e501da06d20d5c36701da06aa0ddc0ed06ce27940dd8f68837f03b41b381be844f03b41b381b11d39060e1b380ed030506061b380ed030105de1b380ed02ed03f61b380ed01f906161b380ed030a39e20a8cad102a105565688fbb02a9081e4438206843719343ae86a8841304f42e680cc840f22cc3ad887c83fb1764590894a83ef0a944e641f597ee0c9c01d82f283cb056402e419381da0d9c0c08ae0831b171c2de86a882df3c8c79641578a0a204c2a28192809b0d9c0b781571c3e2b540c6804c82af051402640ed81da17140ab4193a0ee105a0c6c10101e505ee12e81f682cf198c2e986a8829b197c3318266821b099c35b86f702c1041e01381670d81034e36886d3180d027613785cf0199011e58f85d90d4e) (ReplayFast.packedGroup 6 0x2e8c03c8277093e3bec3178a830ebe02fc1af83e115b210640ff81f080f301e40158bf707720b1416e879704aa0dec23283a907920f3c0e282291e2e245c0b686fd03ae2a0c5a181cf04d60a2c17d8a93079501e6015813517ee0b740e2813104aa08a40a982c50f2e0dec2328f170f2208fc1dc83a9079e063c0b6896d145202ac110862f0c52091c089810d097a022c0e68a830ebe3d6405f807903f20d7a0e6c2dd038a095411484bd17ee0ee401582c50f2e0dec23283a91686073c1458386815700ac5fb82dd0f2e09541bd8465038a08a478b8131026a28a44e28909039e09cc0558113178e125a055c2dd17ee04c451489c5121225b409a80ab00560b140a9816d038a0ad43cb8add06f2088413e8065039a12f4045826d1506073a0fcc1ff03f1091e56e837883af2fdc16283b904fa10647ac835f081a022a0e7cb430669073637e838d0f062ef45e187d70901063e4b68907031d06b680d87d2826b159c09a41998db6267209ac1ad05ba00ac0cc82550f22393c3178b3f0a6604e409a8a2909ba0fc437982a716fa09e448489c509aa2d3c4e9847d166227e20ccc2dd035a337c5d3816502d2119431681351452271448481ad0056137416e8791047e08e45fb83b9058a07341d48199079e0f244bb8390839b0fc41dc82c507520f3c1e4897708c614a41f68ad9080906b65fb81cd0056073c159834b1d5904d65fb82dd0ace075c0d6822904be1e4411c823f005613743cb82c507720ebc23a83a1081604d4188845f12ed075e2b3802b02ca05a423289470bb906b60158bf703ae07342b3879708e900ae5fb82dd005604c40e282b5048d00ae16e8255038a0b5c51882dd0056071412a8e4f0c5e04c44928533027201cc59f816d07e206b42b382dd038a24941f882550f223c5c13042d78ace08a2130cb7d146225b40848b3106ea09bc4fc8b5d169e0b5c1c289c4826309542b381310aea0dec0b4847480570ff44b6802b04c10dae4b68c070d762e6c1b543fd85ba159c2ba8567005605940b48475164609cc08c8c3080572f1c2b482dd0aea0b742b483f10c5a28c40b5816d02ca05a423285f712e21f9c6258bc11776332401589d513a218844548c068263159c12a837b02610de60a6837886f705940e6822881cb2364072437593ae184c42f8e11169e0ff2160c2c106ea0dec602417d81fa2b540be421f9462087c29e441390a227ac0bcc17502a238f2026c04d0e0d005e00b8178876f0edc133436393a20d8a151c571054505de1bb8176881b12f47984409963e0aea0bec17d197d0a7e204829e880f28c44a941f983f210620daced103690b2670587d90591101646284f2880723247be43f787ee06f2021c043032209ba1ffc7d50da20f0e42983c287fb2df43c64149826211d2013c02702921dfa1fcc96f0e810bce2e282f287db14bc2948c04850f3cb414343eb855a245a1f4c901124606ea1f3c731044d0f96797868087c73dc40ec81fc8723116c635845e862712bc78c42c986c22ed2159c2c904c507862e1808c833f096c4598228826304c43a38bc917e61fbc15988b302630b3c1698b1f0e8e17f416785670e8e0b1458f82d108ca0ee45548b2304e60b4c1f8897117e60f94098825b04aa00ac023832d169a0842098c2cf058a2c7c1698d430ace1d1c168846507c614cc29184bd17e62c8c1f889711dea0ee45548a83045204c418986130ebe18bc0dd85d904ca2acc4848a8114fe067c22e8423072216aa098c2d3059e0b1458f82d108ca159c1f185331a8608bc44f8229164609cc3a38bf307ca148c25e8ef516fa0fc446f83b915522a0c5e58cbd0d7206ec0f08909007604c413643e58fe22d745ab86bc83c32c7c0dd85d904ca24240f081310bce0bac14c8423187e117453f819e87c70b1416981fc87c314ac2988ad886cf13341ee435b8c460d6a1b1c9d506c60d9a1efc19316690f6e51889c487670ecc5da408583fe021207ec0fd197e293c620836087af0f6c78143bd9c160dde398837686d301340c9836882fb0f6c0be428798923d1a0a2c1451ccd03ce0798e64832703cc733404d81e601320c1c193117505de0c98e6282c705dc0b140fd81fa0a1a076c18301d90e2616983d6821f044c087422b92fa08aa154cf250101065e11d83bc82f70a741544081832e03cc0b180fd1b32051470f81011c1608ec01f83b919ba2fcc040817b0711020604084bb14e62884646417b8ae22f240bd4197809a395c73287071aca3a640cb8bf307110466494811887b703f40b143898fde0e2208cc5d50231021e04380c887b321240d7439b8c5e1b541cd43d7964a124429143d58c5e14e470843d3859e11d21e5c8c50df103c657d80f0878b32840e943c3912a04a205cc96f01710a7e14f8290872f16ec1cb4131826211b422e430594ce0c121b8c5ad06e10c1619e8a69060902060a98080877f1d744978166877b057c2bc43bb9436251a08fc11f11750ede4828d10871f241c1c743b382ee226a18bc1c10b5a0c5a0f7c0830ebd07460e881ee8757092c12c8c04862f28c426f8316842f22ac45f8c06824f2c7c10b402f824a049c017413f99ae04fa0c7ca29031d06be30881ae827f09bc0638623027d0ba6381878681db395c07641bd894e0bc424e41af8d9a275c1744043808606ba0d9c1b3037a206a0d7c1af0c2d)))) (q (q (q (ReplayFast.packedGroup 6 0x1f67058731076501b613780498c4609fc04b403b9efa348c018cf8f01ea03da015c5d90c620ac200ad01b0029009e0b18f02803b051459a400d85ba0954006823b02a608cc0e182bf18e62fdc7c0811104e231d4055822a802b2f6c04e400d80562df400a800d14d60b745d189b112e2071c3f987f11a4a09544f08229004e007401382c517ed00762d68bf714da29ac4d883b90742071c3a38f1714662fdc1dc897119462f044d88ba3162e241c18180991eaa0d7c020801c804f0b74015800d002a29ac5be8ba312e234944d881c704aa328c5e087471e2e27845ba87f10fe616b43108907162e25c45d18b7d021e28c410f80b51d420fe44cc86bb0dfa051a00ac02b001a0fbc535833117ee0b7412a802b178e15c409c801509ba00340cd401597ee0b7474c802b0ae22f045dd8e0b001a01241f980b3154e25c400a81c7168e1fcc3f885ad14d6095414483ef0c42009c6a08e8702d23bec78b90230a2a3fc479282a9168e071c55389710e223e245be8f39178e3eb45dd8bc10ae240047058e991f32341c0188b470fe21fcc1a1807d0c5e0f6c48080e280633dcc2a5885102ea21fc691815113d63cec6fe8f4f19a23d5c6e28cf9108203f46cc82b10c2a025417140279cde20047418e85004622c442f82b10c4e250200acbf7005600345358cdb172a0b745538255178e15c472b8e6f12e21c447c48b7d00920fbc811851507e60fd47f88f391f5a2eec5e090011c16040474c82a903c6366451880fd07be39846a08e771f32032c7b98747002a12f45628ab91e4a11c46838a2111fa10945f38a8303de18bc08480271c0a0f3406c8f4e804f21440ba887f1a4605444f5802719f237140fd8bdc804f3c9479c8f2d181e3d04630803b01a23d3a00ac02b05520b7474c8aa71c1604040068bc7009229ac66d81e31b3203f41ef8d411f3239bc12a85711cae398473b8b9512e21c447c483ef204614547f88f391f5a2f04800802702d20b441168031113e01b470380db1e7203947928f2d1e8231847ab801481cb2c7c57840db879a303c209402785ba3a6401590010ae22f045dd8bc71f5a01247f8800d07de14547c48711154e29ac66d8b9503c63664705810101fa0f7c6a08e6f04aa395c7308e7705523e640658f7314622df44b88a470272319c1f983f5144223f42128b83164e2f9c0f78f170bee0e2410e862f08b604240758909004e272c4a9899f01a103666e28cf881a317fc33840cba0463ce42a5885102ea21fc691815113d63cec67c8e8500460aac1d38dfc8167040472b80f280db33e46d08db4809300ac16e800d0ae2076c12a897116f60b742b880b30e9208b455a806d15c629d446d8048816700ac5fb82dd0ae22dec0068a6b16c60fcc20d8415026604e429c8aff0e0605a45108f17154e03941b281eb146218bc29d406d84aa003457f8a6b16f61c0c54582dd0ae202cc5bd800d14d62bfc1f98703151615c40b6816914422c9c78b821d032201b2059c22d113e2ad40c880b30092239a059c89f043a01b60b0826f11d1012630486b680372164630817510f23df44418d83021900565188f4d1e9e33446348965126212141ad836d04dd003600680aa80232e7c12e400d8036003401582dd0431003600d8015001a0b7400881a0803700ac00d8ba301b600ac00d82dd002203e200dc02b05ba2df44b880ff17ee00ac5be897105ba00442b88cdf009201b41dc8bc714e60e7c00d8579047208fc7438a4719b6032c1dc83a1073e04e40158102809300ac068401b97ee0ed416e8011005615c42bc8239047e2df44b88e87148e336c0368cdf178e006c53982b304c60e8401a8cdd0e9a176c59480d9009211b44bb84db0f2a185463a8935013624242d6832f080d02c65e3898319d100ee5fb8c610c1e33da008c2e1015600440328bf7058a0ee4015897116fa30f40b6816b007626c45d18ca3162e241c0e387f30fe234945e08f1707420c0c1ed80b506be01042d6801c80770b7401580b0803b25c4074862116a21be435d80b3094637843c285d50d52200c35286b1025100460558011005626c40e3897117462dd46518bc1164e1fc43f985ad187a2a9c0b5816d0c422c5c5a885f9120e04e400e80b31bc2043a00ecb7d12e22e8c6928f17162e2fdc1dc8a31120e2e8c4b887331eaa2554750862f1cb90046015897102da05ac61a851520023ce416e8fad00562a9c73787111f122fdc1548f2502d6408c70581011d3215c45e08bbb1cae03cc0088f731b623fc401d8279003a3d4c421854b10a205d443f8d2302a227ac6fe8d071a8220047418e851da22c7c2ec895b11f628c44a6403b9e72068c705810105ba00ac5538e5701e614548008bf707723eb4737871112e22df47c482a91e4a05ac811816902da3a6444c8b2d113e08fc11c85370a5a291c60588430a9621440ba887f1a46054449d401185ba15c409c8bf7077225c40b48165052a10945c182a315521b2c5918a73010601f479b8b27122e18bc11f801106e6068c3a8841d0b5600ec1758b1f06720992008c62f12e2276400884d51c220f5448485a10f2a2ac209aca531d860a140d54131910627ac086c81d02a221ea05fc539046102ae04d830480f3145c1d1402b8ace0b740e2825506f62fdc098896d026a28a4015879707720b1423289170f220ea411f83cf031e) (ReplayFast.packedGroup 6 0x188c36689d7014231c45198506802b2dec62f801115fe1d1c44b8703003200543c18c650152016c3de87c1018e188c0968336816f003c2b38bf7058a37ea059c31100d102ae5c68615001e2d5c08b405980ae0162003c9d3000e203a054ca7f065609ba021cd231f1e06e407a81dc8043225c02180d880332eec13440178042006400b40a589b209641a9409da03615ea048ce0510a1022635780b2802328d400840578112015c0078cac8113159c0074057801e159c02b407d93a2287c50b810a80df20e411e406382be0c4a02bc057001e022202bcbf3001e159c7c48e57001e015c0e28d17137a2fdc63a806300de0b3c170800f0bde0442037d023001e015c4de874901521c447b980571d3236140b1800f038a345c705837706d203cc59a8d41137a1d247928e8f0a9621441f885151fe22df44b88e6f1cc239dc12b8c370a6640045fb8fad02ea21e4052807d155e3cb454f89eb02a2348c80d853514ca3fd407a806e80b72bfc5c680b680af2fcc16e400f97e6003c16e40438fce211c111400f801e2fcc01dcc75022100c65f981110fe2048c2ec8b1f0e8e2fdc1d88295112e026c518870316f62bfc00a82f5008623ec048894d05a625744d28030802b225c07e400f802a15c45fb805b178e0b14007876917e62df46f28d4d131a185463889d114361c447b98e571f5a2f045dd85151fe231347378e99200236140b1889718ea1d1c01d842917ee345c6a48e71038e09dc49a88f30b860a6a01dc3bd07be0da47308f251a8239dc747854b016e2b2457d9023116233e402b400f801e3dcc3888e99189a36140b18d99020a009c1ef8d4106d2005402d8bc71f5a14547f8857120023c94747803b0a96408c04e805b1b0a3a6400a8571189a39bc7f88bf3178e3eb40078f7302c63664082802706d20f7c6a08f251d1e152c388803b20461d1c63a8b7d0c2a395c7308e770136332428a90011f1221440bc89eb153e2abc08f8b1f0b5a00dc57881c70eed027670582bd189e015e54f885902f2072a007ce99189a36140b18d99020a009c1ef8d4106d2016c5f9809b1cae2fdc00a8bc7058a3eb466485151fe239bc38c857120023c9c0078295051a0ec4705805718ea0af407b90231e4a313c7478f2d1d9a38140658b0f1a4216b4100874b163e153201dce991b0a058c6268d99020a009c1b483df1a823a3c2a5801517ee016c5e38fad0a2a3fc47379001095239547c48e0b1c3e214439880ed07ce05d47968a9f161e21e44f5803a812b0a3c160405b97e6027402d864d0156025204ecbf3017e016c326801517822eec069406b858a0eb404e405597ee095402a8897123a071c0358a2081a725c45bc8c5f15fe1d1c44b8e3311ce33ac40786750e5e0ba205fc05b17ee00545e382c50ae20ec47938349067e0d645fd8579030e062417640ab95fe25c45bc8c5f0c2a225c3818747072a1e0c0b0867519d619a44738ca1036501ae0ab80da80b72fdc00a8bc7058a15c40358de51a9a1da450d898d16f2317c403805b002a15c45e38bf7058a01ac3b48de5143635344c68b7907a233245e08bbb1a2e35242548bf3038e288430a8ceb19b609dc0a5832714ea29f44dd8f51126e224c353836304a61aec5788939050501ae07f809512e22de462f801515ca093c46c8a310bb22fcc04d88970dea01aa04acbf7002a2f1c16285711e4e0a3407f805680d70c1c1cc403782a6337a007c2c51e4e0ec4583800f02ba00dc490854f06020bda018cbf715fe225c38182950d6e0bcc3be401597e6026c00a8971095a043200acaa7002a025412b83d117ee0b1444b8971095a2df430a809b030a00c42b583930b6604ac5208173011a10a42e185bf0cd2099c13b82630aba01aa04ac01517ee0f4416a803192e212b43a3801b813602ac35e401597ee1c6474c8aa71b0a058c0738e0b06ee0f7c6a083691cde25c425680d30a2a3fc438890011b320af4082809b030a2c547d68f251cee3a3c5d28f2d1d9a025400d809b002a0c145be8b61038e026c4b884ad154e095409c8a31023216b465089010ef6266c05f4015a002034c28a8ff1013625c425681851f5a1c4474c8d8502c62a9c0738e0b06ee0da41ef8d411e4a3a3c15e8e6f020a366458a8e77174a3cb4766809517ee3e24428817510f2387c3988227161e25644f581511a46406c00a8ca7200a20747fa821301ea20247c790231efe129c1c083571b860d4200dcf73153e21640ba8879024a387c3988227161e1a047be801b1b06408c0a88d231f1200c2092c5151fe2400472a90231f1204c2073c0e712e212b4088c09b021b28c42d680911202038a073c0ab0429034e476897111ba08344b888dd05022e545cf87f3038e12b45298a3111b216b407382b701ba15ac0af8af915fa034c0cf824281c7026c071410997f224040dd8409058a0cea081c29911b5009e0be802681ff2fcc58f87470ce6046418585fc81fb1efc2e182e881f30e5c13340f79b0a3664082818281973e2462880ca81d705dc73b40e59b0a016415e853e803737f400d400783d2001c05a406d824a050403640e3849e099a05fc4d5017e02d202ac153058a015454b40db84ee037206cc30704dd03464b88ace8197219c0bc870e81671acc24f80dc813b0f241d0403b82a200ea04ccb6f061101f670f807c812b38147b0871902dd)) (q (ReplayFast.packedGroup 6 0xfc11d83c117f6020c1aa839b019100c645b80cf007a1d1c58f85d9059a324c1c180270492067453f8e010db20daa00ace6f1c3e382c00a8361174900ae21083dc804f22dc54640218e8e2c64018401587ae387c705873106c22932007c97707b9001e003856b17e600540108a6d001d00560038027002a02ba013c00717ee0b3c0038bf707ed008600a8bf7000e0b3c79383b117e618540078897174625c404d8c75094e0a54617808d132a02ec05a8267121209c41fd8037009500565fb80071caa001c00a897117e62df40078615163229747708ae715ca225c0188021009100564b8800f16321d1c0188015027a05045d181be802b2fcc00780070aca2fdc01582c716321d1c01880c716fa225c5fb8007094e185402480270c9e0052013c02719aa010a024c1e108a1010e23e82368057003c00381fd15ca2fcc0078b7d14ba3b74087802a806f001c5fb83fb0379009e2e180268057003c1f18ca0804f1b3c350400797e6001c007848e800f003c2a18a5d000e2fdc14a83b101360444162800f16322fdc48385ad0576153415c401987ca100a003c971001e2c643a380070062006444b8b7d14ba009c50b8a1900561eec3a38b7d001e29742b88d2501e2026405380bd042e0f0a015c0d11362071c0108ac5006e0db2013c019112e001c007874701362df40f3854314ba18540468ceb135616fc13381d901d2115c4ea89d10d76085c1ff4021801e150c0718bbf132602ea003c9710032003c5be8a5d000e15c4068400780322df43a38897001e150c0138a5d1632001c06e86750176264c0688ba3136211f45df8089038e1efc56280210efd001e44b8b7d001e29740548ba308fa001c05d80c706fa3782013c00f0a86225c3a38b7d14ba185404685c30b7e25f40f3842919d626ac013826f01ba279c4f681d901d2115c3978c07042e0652013c42905c900662b38018802b003c5d182b11432285c30a8897002a19443258747001e36843198afb0dee0374165827701720eec4ea834d042e3aec02f40158ca219343258747038a003c58c802f123a005412a836f00be11f4021802b004d010e007802f0e8e247412a805f16320dbc23e802101ae1dbc05c808d17562e6450b8a190a31009e359802680172e3462f800a806318c463b836e805725d421f83bb0e3a02343b787b4804f1abc03040198032194429981c5001e2c645fb897116fa2e8c3a38543022203741628277120a02d4003808913ae29fc18a87b10286095475d80e1071601a45198494804300bc48e82550f6100565188014803302a444b8533038a1854007897116fa2e8c0038019004204e412a81f30aba04fa010c747001e2c64015401987b2008200ac5d9163200bc48e825500cd003e00780151ef5002e3a388970e0602fc1ca805b1e1e188c36681af1432285c33a800b0f8204b406580a0802b2fcc4b8809b002a194451480a90061005680080570032003c02c804312e2005428a8d8502c604146cc802703262cd40268f25107a382c0c0873114c63a3c7b98e6f01d60b7474c8ba5153e1c447d18ff117ee395470f822707ca100c6c1829310f20b3c5be86150ac63eb40a88f891a463e3c07a8a43202e06b404e856f0f9a053c467803b02560e040b8817308ca365472b84290369010e5fb8019001e100403182f080331d1c00785670032003c02b8bf31ef607144b88b7d0c2a2c7c51885d917ee0b7404d801105c20124021802f123a09541a38127121a0b4c49189290b5a32840d28f51113e2274449820506c636544d5404389760fc429980a5005e247403582550496049c09d8a4508ce11a44bb82df00dd00665f9889716fa185402a8bf300ae004400780591ef60fc40e289710a662df430a8b1f1462176403e8bf7058a1c646c28057020a36640138e0b0e622fcc16e8e9901ca003c02c80191ef60b8479283f1038a1c447b985151fe2096c8008fad02c6009c0c98b35009a060453185b71d1e2a7c7d1817510f23a6473782291f1227ac0218adb07ca089c70f829f16860a4405980b680fb025c31780b703a2049c0ce8249034e32d409d845108fa291450c8a1708de138c603886102390156088877880873eb40a88f89008500c65be8615178e284c77c8451125e24b437a402f84b622cc48e401980622c7c02b8a310bb22fcc00782dd01362dec0e285670032012403e80550c2a25c446c8c5f015609bc066825b04aa025c01780df03da1fc437d894d1372204433c85a880ab015c5f9809b003201f42ec8a3100620b7402c800f038a159c0248b1f00aa025c31780b719c22432066c2dd1bc502de0e282551c9d01f63ab83710d4d01560078bf305ba159c01881c504fd00660078bf305ba159c0e28b7b0022026c0188b1f016e18544b888d905c2317c3538019019a193402a80dd0dea328448e86fb054209bc3e787cb00fa204444e86790a39033602b8bf3013602dc46c86a716f6003c4b88c5f038a28c42ec8533019a02ae5f9809b11b21a9c52986f502261af405540cd87320334063825b0142038417a85ad01f102de5298bf3013600c45fb83b1016e2f1c492810902062fe2018cb1f17e6003c529840f074a2d5400a80b70061032e51a8c06817f2bfc3a382ae8153225c183401997e602dc4b8861516f600444038019143219340694019801e25c45fb82c500ae) (ReplayFast.packedGroup 6 0x84004800b16fa071400086fd0f761d1c58f8347009d002e5fb83b9001214cc0e280010dfa00343dd827d0e8e00b41678b1f068e2df478b8c9100820fa4014400997ee00ec38c8f250552003470581011e06387c00e873105c23c246cc836114c63a3c3888f8912e2016c74c853f050e02447d680091cde00040118e57059234841f2817f13d605440aa809f15fe014a004c03b001a00043dd87470012096c166400997ee0ee45be800d00021eec13e874700122aec5648ac301822d84734813b038e01cc090400980a600060048001154e00ec5fb83b9058a3c2469483a1069e28cc31688b7174e0044625821100fe11f44e889d50b9a056c3608199131d0026000800d0061000600480010076150c0058bf7058a0ee40e28ba312e229740068b190e8e004c0e2848f122e2fdc16283b9174625c40068747002a2df45fb82c5077207145d18a5d001a150c58c8747178e2dac1ce87f30086003a00acd290a0e0d341a58a3316760884051805e80272bac22b832d01d22f0469485070a0228cc1108211027a017c02b88ab0689003e5fb8a2905f2016411083e1027a0de402b849e8013003470581011e06387c00e8001007625c452e8ca317923a646a0836914da3eb45d18e6f1f121d1c5fb8f2507720b147848e8f074236645198015001e000401d854300160022007cf730e22336c1108e5b153e27ac0e3805f0f7e054412d819f02aa08bc78b8e5704823fc40078ac51b41003e00687311c3e382c5368bf71e1236641b08bb5027a0b14792897114ba328c5e48e991f5a2c647c4874716a2022c7688d2100323e3c07a81b7159203bc1c7400b9252248c10f400997ee0b141dc829514da29741d08ecf06061be2000cbf700760ee400082d3001a1d1c0058533001234a41d0834d001e0132004cb7d17ee010c1f88533038a25c416980a5178e24bc4968ca1002629a4250801716d604ec1618025001211ac02a401797ee010c1f883b904ea29a42508b6b058611a44bb8ad907922ca41ae4013925e24b4024400b807625c45fb8f2501020ee400082d3001a382c0808f031c3e00747c4873100163fc400989250001004e7d685c91b320d845318e8f00562fdc1dc83a11a520ebc009828d002e2fdc00683b90e8e1fbc5e4817b193e14e40074017802e2884037401797ee029414a806900c60ee448b801700e900ae7b9871116fa016c72d8e9902ea005454f89eb02a2024c04f400f801e01d2005c03b12e22fdc1dc800105a61d1c7258035009617240058bf707720e8469483af014a0a540318013067e01a40308017122e2884594811505fe0bec0154017980a14b400b806680c3105408a88fc806b2dec4b880930001003e58f83190622077c18f4001806a00ec0008061001a00ec3a38001006a07140088bf7008625c416283b9014a2f1c156891700d6299c534800f029a012459280c5077e174c291824900822bec23d835f052e2b62007ca2907e22fdc02182c5077202943a38a6714d22d340a68049077e0634020847d06be07dc191800e80d71d1c58f832c80c30184026cbf7058a0ee41d0894700d60fc402181c5014a245c4bb824d08ca01ba00fca29003d00d60268fad007625c40008bf707720b1478483a100e2004c01a807591fa01be1818b28806b2fdc000803b12e201347d68f09058a0ee41d08071052a07d40318947067e02940378a21165200d417f82fb06020f7418e80fb0b56083c043406f97ee013401d806b058a25c400080a50e8e0a54031806900de14e42968c05122e1fbc0bd8bc916bd01c67928bf70552003470581011e06387c00e87311b320d845318e8f1f121d1c7b9871100b6396c74c8015153e27ac0a88155013e3392037cbf700c60294038801705ba245a034cbf709660c92026c74700022f1c01d8bf707720b14034828d009a288401a85a519e501363a38bc7009a01d2034c74700022f1c0348bc716fa25c452387f3095a0004056406980ea00ec4b88bc7095a00045ff8bf7058a0ee45e38747163e2894679832d097a299c0458f5904f61764024814d077e16f40ea832880cf01942d58bf7058a2ffc52281a91eb21154263809480ab2fdc1628bff148a3d642348054809b2fdc14a8063058a2f1c052874719e612f437c830f06460bf41ee897707d5005e602820306fe005a01ec1d31759007e3288ef8800300ec000803d000200ec5fb83b9038a0b6c095806502e205cc00f835c807b2fdc2008533099a3d1418d83111076116409b83d2800300ec0268067007625c416d800d007a0002033c2db17ee3d1475f831b060620ec51080c30df2129a026c03b12e20134000c03b00010136026803b12e20b6c006803d97ee0ee4032803c809b0b6c1d780a517ee3d14188830300b6245c1f784a706ce3b5c37c897708d2108c4ff812e807b0fbc5fb84a7178e12b45128b7d163e13343a385d9049200f4533814d009201340c68329053211f447d8066807b00442ec803d178e2df458f84f1016239a457d8b9509c606a423d827b018a189c477814c80cf33d44d44001876a0b6c5fb8ba11a3e04ac00083031801018e11f822480c305ec585405b8fde2f240e4829d1b91016637c82ef053201040b383b680af29fc08d80c104b6038202ac3ab00e5013617383be80972f1c09a4049878a099a021c3c7096e155403c403784a2))) (q (q (ReplayFast.packedGroup 4 0xee400482d30002000c01f8011074228cc784897118e63b2c0ac833316fa185401c84bb1442330411b802f00250046497892d194200f2004c00900221d6c5e48015011d0046004800317ee0b14000803f077231cc7658159002226342128b7d0c2a003c78483a1146612ec6608013046d00563f7875b000601ea009c29908fa269c33d82088023000c5fb83b9128e003e5e3801e801b000c0008c54801322cc12d800100a1000e0008003001e0d2c1a68bfb001a00243ad8b1f0476004449189290bb20c7c6818317034a18545be820710da2042007c00d0bee0024000823b0006003c008c75b163e0714375823504b6176418f8a310376070402382d9006624040c5887510d60a940d28b7d1035003e000815d02b2003c001814917ed003e3e880088017143c1024009800600040e281e51d9611942fb800d1bb600bc3a38197163e2d6c10585d91462243431180d51c21000e0048b1f00022954001807680130004022800397ee0b7400081971d96345c00680010e8e2c7c2ec802f034e000c25d803f059a28c400581e5163e17643a3802f034e0022005cb7d12e218544fd800b046e0b4c3b88522801711f44dd8106801300bc51885d9163e10942fb806d1219000e58f87f10fe6000c2d6830c80030024000800d0e8e009a004c00d0002) (ReplayFast.packedGroup 2 0x2a0c13689d908220212006c341047615e46ed81c5006e2fda004c2dd00120b4c000800317ee0ee401f801107420c0c1af4009801200345be80011d96000c4b8823b17ee0ee401f82c50c2a026c00783a1146600e425d8a21198208dc1178299111a1a2c349867b043606c437a833d13721dea004c2dd17ee)) (q (ReplayFast.packedGroup 1 0x616e8001000600240068b7d047607141178259122e25c40058bf7077200fc1628615048a00e4032835f09762b6402e832107c2330411b85131526) (ReplayFast.packedGroup 0 0xcbf3000e00042b3857112e212b43a3856b0035))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 2, ReplayFast.get4 done.1 0] = [0x8080000a090000000a00060000000000000a0084000000890000004000000, 0x8080000a090000000a000a0000000000000a0084000000890000004000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x8080000a090000000a00060000000000000a0084000000890000004000000, 0x8080000a090000000a000a0000000000000a0084000000890000004000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 2
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000a090000000a00060000000000000a0084000000890000004000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8080000a090000000a00060000000000000a0084000000890000004000000 (by simp)
  refine peel_all [26, 52, 55, 59, 86, 91, 101, 103, 157, 158, 173, 175, 204, 207, 213, 215, 235, 243] 0x8080000a090000000a00060000000000000a0084000000890000004000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000a090000000a000a0000000000000a0084000000890000004000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8080000a090000000a000a0000000000000a0084000000890000004000000 (by simp)
  refine peel_all [26, 52, 55, 59, 86, 91, 101, 103, 157, 159, 173, 175, 204, 207, 213, 215, 235, 243] 0x8080000a090000000a000a0000000000000a0084000000890000004000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
