import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44680d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2102202402803004)) (.fork (leaf 0x3603c0600b115c2b054030) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1822844f891) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 120, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be33c4784f)) (.fork (leaf 0x106a0b) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3646b897)) (.fork (leaf 0x14224446889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc758723e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x19623c45883) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de39c53867)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea19422825) (leaf 0xb6d66234)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3344)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 10 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2944682d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1762744d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14e29451883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xc357f2fc)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233448851)) (.fork (leaf 0x19224444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de39c718a7)) (.fork (leaf 0x14227c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xb2d5e2ba)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd259d338)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 5 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021f43685d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2544681d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1da394668c5)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be35c63857)) (.fork (leaf 0x13625449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d452825) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xcad8e240)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2744688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xbbd702de)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xd8daa248)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2b45582d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15e27c4888f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x1422744c821) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e80c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x18624c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4d897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb0d5a2b2)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd0d9a244)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1622bc5588f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da39452865)) (.fork (leaf 0x17a2844e88d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3cc5a8b3)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c69857)) (.fork (leaf 0x1a228448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x120810)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb8d6a236)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x124818)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c71863)) (.fork (leaf 0x17626c4581b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3646b897)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11f80e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x11e23445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023fc7c881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb4d62234)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x13e2644b893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a452889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c66851)) (.fork (leaf 0x1021fc3783f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x115623444))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x16626c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x121892)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5a034)) (.fork (leaf 0x1822c456831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xbdd742e6)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10215d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1131ab) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12589a)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2b4558a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15e2444788b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1822844e899) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c48851)) (.fork (leaf 0x18622c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x110a1f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2644a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122814)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e895) (leaf 0x13583a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc7d8830e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1141d3)) (.fork (leaf 0x19626c45883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e470881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb7d68236)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x132834))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd5da4346)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2b44682d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235c69857)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12222408809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x1c629451883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc4581300)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11a804)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23646a899)) (.fork (leaf 0x16a2744a815) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622a452889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x123816)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128820))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1be35c678c7)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c4b857)) (.fork (leaf 0x1a625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x10e1a5) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15a2744888d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4e891) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a839) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10d1ab) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xd9dac248)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be344678c7)) (.fork (leaf 0xee1cc33857) (leaf 0x12681c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b45282d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce39471863)) (.fork (leaf 0x1762744d893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d83b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11620c05803)) (.fork (leaf 0x16e2d459833) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c22844e891) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xc2d7e23c)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1c234466891)) (.fork (leaf 0x13224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb1d5c2b6)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15229c52889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd1d9c244)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021f43a85d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2844e81d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc5d8b3)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0x340580a012223846010) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xc9d8c240)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235469855)) (.fork (leaf 0x19a2444688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xd7da8248)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c6388f)) (.fork (leaf 0xee19c2b837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744d895) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1da394668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc658523e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb5d64234)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1101d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xd4da2342)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3544a855)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6a054)) (.fork (leaf 0x1622b448831) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844f899) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11d88a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10c15d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b4558a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xdbdb024a)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc33857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023846c8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x1101b1) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844f891) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc05792f0)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e234467891)) (.fork (leaf 0x14622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ea1b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2644a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc53897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a472865)) (.fork (leaf 0x17a2844e895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x16224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59833) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xc758730c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10f1d3)) (.fork (leaf 0x15626c45883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e478881)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x17e27c4781f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x11b806)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1b23542c855)) (.fork (leaf 0x1722dc5a899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4246)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc2b837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c69897)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x15629451883) (leaf 0x13c848))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc3d802fe)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae354698c3)) (.fork (leaf 0x15226444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c71867)) (.fork (leaf 0x1be2844f81f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb355f2bc)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235464859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1d22a453889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xd2d9e33a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 9 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021f43683d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x16625449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10216d) (leaf 0xcb58f240)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b44688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x87)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e899) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xd95ab248)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1822844e891) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x11e88c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1a233464851)) (.fork (leaf 0x18628c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4b88f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10a163) (leaf 0xb155b2b4)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc53837) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xd159b244)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2c4578ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc5b8b3)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a22c448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x120890)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235469895)) (.fork (leaf 0x13a2444688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xb956b236)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x124898)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744d895) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62ec5989b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3646b857)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c62ac51883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f88e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1e635469893)) (.fork (leaf 0x13623445883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda19422825) (leaf 0xb5563234)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x16e2644b893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1722c454889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xd4da2246)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a626c49883) (leaf 0x130830))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235462895)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11d80a)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x133836))) (.fork (.fork (leaf 0x10615d) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1171ab) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x105175) (leaf 0xdb5af24a)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 20 1 5 (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e899) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1141fb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ee3cc738e3)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc4b837) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x122894)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc558a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239452865)) (.fork (leaf 0x1422744a81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c69897)) (.fork (leaf 0x16228448889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc8589310)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1181d3)) (.fork (leaf 0x1962ac45883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc54831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139842))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb8569236)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda1ac32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd65a5348)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1dc33857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2f45682d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15629c51883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4d82302)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae35469893)) (.fork (leaf 0x1922a444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4d897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xb4561234)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722a452889) (leaf 0x140850))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x123896)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021fc3785f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1de2fc588af) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2744681d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1de39c678c7)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1a625c49883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x114a27)) (.fork (leaf 0x15e2a4538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x121812)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2744888d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5702e)) (.fork (leaf 0x1822c456891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xbd5732e4)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f1ab) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12581a)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2b45282d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x134838))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15e27c4788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12620c09803)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227448821) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xc357f23c)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e234466891)) (.fork (leaf 0x15224444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4b81f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb255d2b8)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2744c895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x20230440841)) (.fork (leaf 0x16e29c4b837) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xd1d9c336)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021f43a83d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ba354668c5)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x12e25449883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e84c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xca58d240)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba35469895)) (.fork (leaf 0x15a2744688b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xba56d236)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xd85a9248)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x109145) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ba2744d895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c63857)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc6d8623e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1e635c69893)) (.fork (leaf 0x15623c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e25c4781f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xb6565234)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd55a3246)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1a233c64851)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xce595242)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2744680d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x79072)) (.fork (leaf 0x1e22c456831) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844f899) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xbf57723a)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622b45588d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xdbdb035e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc218ac8351332200a188c565161e159a187ca7b031a06f2186c85d0345058e0b18a7686171d3c53c430181d2047c0d342fd906620d454542fb8a7a2c3c29d42f9904e2cec41242f78f4a27fc49742f1838229ea14fc29f14f906f60de8a7a85d71a7451286d085d307dc21242e7834e0aec3d7882c80ff01fc26b8a7c85b729dc08d83bf02b50b6651386d085ab171c0d142d3856e0acc0d2415d82ba29da166ca79106620d435986bb13fa27e454586f305931bc415d42c790522cdc41642c1922a245c0d142bb906e20c40d342a588f220dc40242a1864e0f9a14ec8bf05390a7e14b8887053b230c0d3429b865a0d1c50982998f4625e4498429794fa220c0a48886852b3c5c7934237846e35ca140c2371ae109fe11b8d6e84fb08dc6b6427b846e35aa103c207190509e61038c8084ef081c63f4275840e31f2139c20718f508361068c7484e30834639426b841a31c2134c20d18dd099e1068c6c8423084462a42658422314a131c21118a109861088c4e84bf0844626425d8016311212cc22917e5095e1148bf084ab08a45f7425384522fb2126c20f1799087610e8bbc848f08745dd422184422eba117c2211759082e5cf822f04162e42122c22f1719090e53785b2845729c4115421b94da086a082ca6d0209016e538805a8483288c3dd8966847b16042c18a8a84771e844bc87d2847336143de8d86846f359c0008d6882b7056c53b423580f601d2112cbc5178e086626a8a78842331240d68c4a841b31a42e58c6a8413315c55f8c58840f31dc0f48c78840730dc61a8ab91819036606c8c208017002c6188c21040a002c11382291862080c5f18bf3180a002c114820f1862080c6198c19183630346008bf1046a2f7a102cbf7156e2fe2101cc2117aa2aa45eb400b846e081c1148bf5044e2f9c1128bd3043a2f0c10c820504120834108820300163c947918b528017002c5b0420384062dba108c21116f108361068b86841308245cb4205840a2e9a10cc2191769081e1148227041e08741108c0918162fe45f98be317ca2f5c5e78bbd175e08e41058207171e2e445c58b7f01062df211ccb9f0aaa2e6a11bc229044e083c60e8c1f181a08cc6028bf317ca08d65e68bc5154a2f1a119cc0d17ee2ac45fc422f845e2dec0d48b7c845f081c5bf422997d2076c5f54227841e08945e8420f844e08a4107820b040e2e845d18b9b171e2e445c58b7f01022df2114c2211761089e10e8bbe844b089411082191765089610e8bc084432ea40018baa843b2edc0d58bb8843308141078ba4840b08241028b94841308341048b84841b08441068b768423084410c8f231e422d4210cc00b16bd08461018b6c841f08141058b92840b08241028b82841308341048b74841b08341078f211e3e2d3a107c00b16b908361018b6a841708141038b80840b08241028b72841308241058f1f1e3a2d32105c00b16b508261018b68840f08145b8820704123c6c78c8b488413002c5ab420784062d92102c205040e3c7478d8b4a840f002c5ac420596ce080e5388b62801729b45aa400980122bd4005420180122bcc00541f780122bc400541f180122bbc00541ef80122b94005400780122b3c0054005800a2a6c00341e9800a2a6400341db800a2a5c0034003800a2a54003400180022a4c00141ad80022a4400141ab80022a3c00141a980022a3400141a794e629bc54341a594e229b454241a394de29cc54141a194da29c4540419d801629ac004419b801629a400441998016299c004418f8016299400441878016298c00441858016298400441838016297c004418180162974004417f946e002a0beca35001505ee4e0800a82eb26fc00541599376002a0abc9b90015055647f800a82a723f400541518fa2001a0a7c7cf000d05363e6800682971f2c00341498f92001a0a3c7c7000d050e3e2800682831e3c00141378f16000a09ac787000504ce3c0800282631dec005412d8ef2002a095c5df000d04962ee80068247176c00341218bb2001a08fc5d7000d04762ea80068223174c003410d8ba2001a084c5cf000d03d62e6800681e7165c00140f18b26000a077c591000503b6280800681d713fc00340e989fa001a073c4fb000d039627c800681c713dc00340e189ea001a06ac4f3000d034e278800681a313bc00340c7896a000a05fc4a9000d02be25380068147129400340a18942001a04fc49f000d027624e80068137126c00340998932001a04bc4670005023622f8002810f1174001408388b6000a040c459000501ce0038457000901c60038455000901be0038453000901b60038451000901ae003844f000901a6003844d0009019e001844b0001019600184490001018e00184470001018600184450001016600184430001015e00184410001015621c800880a710cc004404f88460022024c3cf0011010e119800480830834000403f840e002201ec205001100ee10180088073049400240378246001201ac0f3000100ce0788000806303bc000402f81d60002016c09f000900ae0388000805301bc000402780da0002012c06b0001008e034800080430194002401f80c2001200ec02d0001006e0028023000d00660028021000d005e002801d000d0056002801b000d004e00080170005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x11860d58460878306b41e044318356024c03a442f92ea25dc218842e875f06b408b80f6801300241d7453983560d321b2c00906c907f63b881fc8477001411d453785522b5c1554535855a2a9c15345338a7e2c142a2453194f21aec58386b8862f0c5c53d452f8d6e29e2296c6b514f114ae35d8a788a53001c3be4283850629f2293c0010f21148e0fb8a38886b00143e94201840210d2290c72d14f5140e3948a7a83b7076c281451f910a29f228ec88714f912b600184ac8a3707bc4824519835a03da142c28514f90a1e1438a7c85170a2c53e4289851229f20f4c1e90bc114460d5807482bf057c53b413b827629d209ec13d14e904fe09f8a748a0b06b42ce45018c3229d2279c61b14e912fe1008a4e89031cbc53d443d8d6629e20e1c1c314f507060e08a7a84c706ac25f42558e6229ea110c72714f50816004843c808f011c2408a748153098c0548c3f186a15ec61b40a989e60954610820504aa308427980a90442304c5fd825309420894123822f096e09145c48a9f171508166068c11040a0882054cbf701522fe21fdce2b07f638b209cc13914e913fe512869d089113f605d80b7034113ee39e84d30a8113e653b811502b50dce23d837289ef0cc40d044b7896e2e7212ac255185112a62548eea89eb12a477444f384aa30aa112c225179112862508bd889e329f43d288e7110513be53c84d109bb29e437186b685df29f417787a51115136e68786e71a2113661d389af064a0e6226bca7915160b6437286b689ab38ac4628e2c898b11fc40344c39a9a1dc46a544c19a3a343c5668d10897b375c41c8dd88977233c54544b989da024c3684257877e095a234c2bb0936069a0b0c16114ed0b664fe89f91515097616b8ad884af0e6456d424d89d60b62119ca7b039606fa114c197032a0682113c4eb0ac908460d48468841f29e435d8b170d6d083653c8a010413169c35942078b821b8436a40d9856a0ac4544400b841212e4103820d043a319c1088257049a002c10782270452311461a8c4717ee08cc06c8bf9186e146c5e340d9979a2f9406c8bf9186e15245eb40d997e62f7c5f88c0718320364616424d849a300412e82031829095e12e820304ae3064617800b188d12e66428c8e8413329465184b91922082464944b9843a318c138827904cb3214646421d84ca12e412a8c2f043a095c60d44b9988609546148c21188230dc55d8c3484ab087460b8c15046608861058bfc843b082c1268c028417095425c84bb043a088425b820a897708945e544b989422f6a25bcb99092e2e6a25acd59000e356a259cd93000a3652258c7d91b4512be72d88fb1cb912ae75e899f1d7512a677384451dc9129e78382011e11096678780091e21095e1268c0704b212841138be2849b095c25382250499129e2508bde894b29e450084a38b5e1aca028ca7702d601440ae44a197aa13b45eb449f9ba237946f38dd71bb2372c5708dc2809711fc536804a893b280434589f089371e7c404449991c6237c54544958dc61b8415d449390862a2a247c825105e122c23181a7107a2a2a246c14f034d122641788290286121624581a688c720ec231447d94f216bc53c8a010ea21ae223ac4cd0d79119e35c8a7888cb16bc35c44639082069a230c85b099212fa22fc5050a0e068a22ec4df0ace03a436b445b94f2280c35a43879d3e0e1c750445994f2043407a86b488af29f42298b3f1111115622786f305f9114e4408a7c88a31ac453c444f8dee1bec15d444d9a1e344437f8a78889738ac716839711ae29f2224c9e9167e27c2021c2a300860aa2223c61d14e9111650a8a78888715a406984418aea069a21fc3450686068221dc3a107522a2221cc84b10a2069a069c56901a6159221bc88314f910ce1f8832d07cd10c62c5858d151510be4bd897712ea25e40d385850b0e2a2a216ce9f12fa3a82215c8d311b2069a212c39915bd108e53d81eb0381108633d86771515107e33c867f151500de01b81a4882b0dd44b844118576069c3c98806881729ec3b0869d0e590fee46588c9034d0fe62d5893887e72b040af43e58dde2a2a1f1c2bb10050f866608cd687bf15dc2bc837487b7137c36b43d78b8e0f321eacaff0add0f464458a7c879f04cc09b8800837f06fc53d43cd944a0b041e5c96b166e25ba1e4c3b91511048e0918a74878f17a41e0c5a50b390e4e4238392877b152c2aa8544876f288c160896a876b0344071856a83e33b3c0f88ed0875f28f452a439d959206fa1cdca7b03ca0c3a1cbce2b057238b21cace9f1d42261c4c481a6872715e4482438b834e1e7c445438593da2cb44f943799bfa384a1b0ce6703de39a21a8cef106f10d1e1a3831d12d90c8e190832306c20d441a381a6863f0c7c77d4379863e3be2199c33314f90dde4bb897515150dd650f8a1715150dce3a185090a7d0da653b837106d2057a1b6c6e10db50d9e40c881310050d9651e8a1f0ece29521b1c35112ce261450f8a8a823b29d430e811d0c350d1e1a38a7486c31ec40a5835192d22d1c4b641238246047c30c431d863a29d21a6c505097d0d1e09281210c310cce1438ad305110ca60d382bb0faa1e4c40243279d3e0e147504323901e2054401432190022cec3ff431f9dea07dc77b431d81ea042430c43198d4e1a940d1430d90be0c3218bc72b165a)) (q (ReplayFast.packedGroup 6 0x2a22332c6e3034d076e37181da8cc70b5c56e466199de340a32fc67d0a0119764018b2f1009196e37186d68cb316a421e46578dc6138c36b4655898e098a329c0b305ca0b5a328c92f024224da236c46d04210e2e37086d8814720040518808853f29f414f829d09a20e2a327c4770aea150a212c3a7084919362b984e10ad5192e53e87a5142610da324c47b133a2002323c8e508f6190a322c5750601190e269874f0a79190621e80e508cd18fe300861a8c7b1fc43f48936816302b405881a0878b26bc1e288248327064c0c885de8c7728943068495057618e62e086d88c6f06340bb463589da02442b245fd87e217f210aca7d042a0acc14545b585761bb42da463384422c84290463188e20842317c7970f56149a316c75b0ece0dda315c0d30ad202fc30046298bd617a40d1462788e60842311c1170a31188606a80e90ad5187e50987a512610f062f483c086db17041b6461d834e0aec3d8882e8c3724dc49a87a10b5a069a30cc935029624ba30bc495057618562d6852c8c27242448581a28c231e6c293460f94fa134429780ed0a39183626f86e30c131b6c58e86d682ef02cc2f1417182e205dc1694607831203da300c97912f6069a2ffc77103ca14821f9ca7707e605722fec44513d513de19784f68bf7064c0c881a08bf31d6c39a85208bdf059c0b582d28bdb045428c433f86820cfc0d045e782ce05ac0d245e587e20f9a2f1c1e5039607122f0c51304c50bd617a88e714f9177e12782510341177648789110345176e3458a788b6b0bf437482ba8b27243c0a0c7b50a4d04d60a0813512cd162671b8e39072e161670f8e011c15160e7408e948b033a04748427d9cee394c13e455d9c5e39022adce071c4115567038e1a8aa737746f8454f9b66371a25acdb31b9912c625a84b08a9b345469544c39a2a34c225dc39319fd12ce6758cfe895733ac682427384e6335a0f7c1ef196512a664b8cb284f707bc6564269992e32b2123c2470b1238c2123c2390b0a387211cc2390b06382211cc2390b0237ca11cc2390986377a11cc2390966372211cc239048e09a413d8d7c847308e46da42478952091c2ae8d42895312a42ad8d2c8953129c2aa8d16894f0e4c2a98d0087270e4c2a78cec872709cc2a68cd884e7097c25d8cc284bf07bc1398cae846b06ac11a41ef84ce097c64c40ab91c207bc1c94075835602ac03d818b00e90d3642f84c703561a5c273834c87af018c02c83d6878f06b448886a5078d10a64db85f8884f2914341431b948616d2118c31b0461087e18d821e83ff10a40ff405f8852017a1d9c4270765076621381d8820f109c083420b8416164a117c20b184a08bc2558c3c84cf082c13384a7184d07c60f884a88b1f07c42c744b7896e163a2ecce9d1d59175e74d8eac8bab3a7475545d39d363aaa2e8ce7d1d19173e73e8e8a8b9b392c14045c99c5238f22e2ce271c79170e7148e3a8b7f389c71d45bd9bfa38522ddcdd31bd116de6ea8de88b6737546f545b184ee36fa11bcd37046d167e69c82368b3b3434690459b9a1634822cccd0d1a45165e6708cf68017002c6674595801633322c9cc2504cd082e2c9820b17fd164e5fd8c1284b33bfc12c42799dfa0962138ceff1e05099677e8f02815302a465b4245815232d2005c0a9001632e210ec245193502a62c9826504f209c4054821d18c9164e1228ca08b23091464e42599e02096218fcef3063d12a677184a88b1f3b8425444f59dbe13d22c5cedd09e907c675c81f0896f3adc0f844af9d6612da250ceb109410a0672c828084ff395c13f43619caa0d842578e6086c30d8473645899c32161670285839bde16066ed84c39b8a12ce11c8db084ef360c13b42759b0209d2135cd7f04d512c66bd8268847309ec25884b31af208e46c444b38966365a258c4b11b4908de6a4823684c3351c13042539a8a094a25acd41048d09ee2ae827b096a34fc2618d4e896b12d46ae455d9a52156e689855599fa154e674854f99aa153665f84bb995609ce12f8c9484cf30ec117425f895612ec139826718b630e412f44bb990a321a255cc23094f2fec60742259716089214acb890449096614a8259094e3c3212cc2591e290a5614a84ab094e3c2a255c2591e2507c60f88ecd09563b0a0f8c1f11dad12de25b8ecb09563b0225bc1f11da912862508ec909563afa250c1f11da50a0614084af1cc90a061b08e7084ff09fc2578e6284ff0d84737427d84fa12bc72f427d86c239aa13bc27704fa08e46c8427d8966367a13bc4b11b5909d613a82770472363a13bc4b31b3909d62588daa84d709ac13a82391b1909d62598d9a84d712c46d4426984d209ac11c8d8a84d712cc6cc42698962369a11bc23704d2130c6ab4269896a3592130c28104c2130c6aa4261896a358a129c27f04a6130c6a94253896a3582123c27d048e130c6a84247896a357a122c24504ee02a462f826a848b3214645422f845e09d4134826118b908be6428c88844b094c2508225048e08bc12284b6893716c453c44939d8a26bc763448f9222169c34a850488c71b7c37186e50dc2123c3d881a7091620a42318492891b1b7c37186e50dc2069c24c849a891324ec49e8489104a027c24640f7835a045407b444b9c5638b422584ba85df0b9453e89ff05dd152647d82d6865706b419580fd01ed) (q (ReplayFast.packedGroup 6 0x10f23e2c49b02791f0e34984a48f830b94331414d9012028c0a681a68f7f29ec059863a888315cc2204039827200e409d47b58ad22c242b647ad8a1615023afc5150bd61244313475791c223a454546678f521da4293449389263a642ec87770ccd19ae24987570ebe379c6fc8de10cd5087614a8ca914ee29d464986f7043a32c466247ab8926199a2e6c7570b9909f63af875704f9128624984a086c31d5c1b04591852a1642258c383096109ae1c1826a84eb0e0c13a45b1870616c2122c29504891e9e14a821c83df089414a81ee81530a540544239844a0e0c14a82391c3512ee14a82250975129e14a8225094d09ee112829504f509ce14a822504e5097e14a822504bd099e14a822504cd080e14a822504050e4e14a8225072634122cbc00b0b2d12de24984b683e3124c0f8458f8926163a257c493095d17463af85d08b9f1d7c2e7427f8eae09fa140c7571c9a0a023ccc75f1cf110663af8e7a877723a425f41f988320eec18981f904091e5e08c8518804304e4010813e8dfb29f40d1878f0f3210da37cc6fd0df2069a3caca790d0a1b8c1074791834e18043d8896c8db729d40e581388a3f1edc36d451d8a3e2cbc28e478f90b2216c0d1478d877e045c0ad478b944a1c964ff87248f1329f416983328f0f1a7451389e88f0b0b9416b478394fa0b94199457b986e15ec61a478197ee142c5fc470594fa380c1cb87048eff180448383ca8e4f29ec34e8a7b08161d8459087268efb241c30089348ef729ec3bcc1e503851dde2168ea68eeb1d3c27947539d3e1d4c7504773844a0a541398ca88edb29dc0f2876b82360582369c6d3164a1b42105c7610d36082a3b4c7d50fae068a346c68d14f11aee37184df0da9165639d8a7880170a542ca8769194e1d9435d800a8ed3091400547658dee32423afce73121a39d214acc5709363162112c22508fe0a523abce5111d6393a35dc21d0151029653d80a503d61aea3a9c9951326069a068ca790dc603441ed445d94f21b8c26e80d181a21b5a16ac4df08ba1b4424882d480fb01f410a81a48ea313b427582a68e9b088c15985348e971e4c3a0c7ad0a4d1cc63cd892e815f027405785668107020c04085648e5f15ac04d85648e5b29e42d6852d025624c2395c57508ee193c377cb030a7d196e26f865a8d6f15dc2bc8a8a8d5b15cc26f856e8d4b086426983328913116458184888887069c24584428cb315cc26f856a8c2b0c1447d82bb0d66187229cc4e50a710bee3a7847b05f5122653c86e10c29116653c86e10b5a119a210c5770e9615121e4c74b0ea60bf20a3c803028e20021c5c75505e1047e21e811f0a5d0e0653c874f0cb10ba653c8459071501fe275831080ab29ec059872b00aa1c5c53b405580aa280453c4055847e1cac03f8a7b016608cc53a8479049220dc359865314fa19744d182d705ea0c5436481bd0732122c02a82c7079207dc0e8c8f9047a23c421084ac80ef022403b407f847e29ec059872b046629d412481bf0d4a29e417488fb05fe0c1c2448a7b0e5602cc0df823314ea01fc35281d109de069c11f87310d4a074427782bb060e0bfc0e481cf0732269432e84730dde0e041cf86b708061cba03fc72d05960c1c17f86a50732269403f81d10d5a19040d389070c3112262448a250c1a27b430e89af0732269431f839f0d6e0fa61ff83e885d31a940e880b30ca60b5c53e82f509de1ac203fca7d14f207240e78381073e1adc06c840307ea0ccc174807f0dce0f6a398c3bf14ed0fa61f483e68ddf29e40e886ad094a1bbc17b457f8afe15f4545472b8e56280453c463b94f6072c17844898e42289447d860d0c761874244849112a2082c1e6472f94f211f41ac86e705d20b0c3d8823a8e5b0efc53b466d857619b40d346b185761ac231dc63b058d19ae6fa8e111c4619aa395ca7b049e09441148a25120e27b2394c2bb034e1e844044725920e27b2390ca250c711abe35788088d9320dc364471f881e0f9a38dc39f15111c5e53d81e503791c4e7498ea28e1732a4134470994f21b8c26883da8e0b382c381ce1f1c650f6e53c852d162614ba117c2bb092a0f6a105c4e50da1080e1058203045d1ab60e586ad14f11bfe6db8dca8df732ec33a8cbc80fb29f403e82b706651bde65d816f19790b1671582c51c59039653c8a7d01ca134422d46f384ca09e2378cce719dd1bbe26585dc885738ac2158e2c81cb03b4072851c8ddb1b5c08686d08dd30f4407384368db71e6429346cf8312062c0d046cd90522cd441546cb891620a2364c479134a1972360c5a303451aee53d81cb05e11a9653c86e10d490e0e6ba87a91aed0e061c183808d731e9449c46b7839e072454446b5944e13ac126810d0dad0f26034806b14f602cc15d86b305ae0b7c17682f5046629d423c8803134a29dc53d81bf03920f241cc46b391f6122c163466b8b9216242e68e470b9e09fc335467b8dbe19ea358c1a708d21e7c357cafb100d18e637086388d5b16bc53a46a7839629d40e8846514f11a9653c81d10396119c2d48a748d4714140d146838242119a33fc1a7053a1ebc45d467b8dca2a2a33cce231c6d01de03b85108cef29ec0f581bc861f079c187466f8576069c3d7882e8cdb1e84402466b8ba639ec3338e870cd33a5c7534667896e12bc18f858b04ca0d4413c43818702) (ReplayFast.packedGroup 6 0x1a2634485388e8b077417842258aba0894379c3971c011b1636286c312cd176618f83510de5162e7478e930e890e0e2c58350852b1464410427d89a6191c4c18138848f24b42ec42259bda1e0448b88a704fa0e0c1128295048e3902249c92d092519ae6f6892d0cd51dce48b87810ee51eae49687aa8aa737b42a945bd9bda16f21bccded06f107be3c081ee847337b43c08917114e08e225dc781122e12ea253c781122e129a13dc78104f509ce3c0891704e5080e3c0820287c3245c1f04393922e1e041c94597922e165a005c9170016338467c431f925a0c7a1a8c92d06a1262e6f68df49313245c66e4987922e336a4c2cded1bf1260e472847f0a79192e472864a92ff1ec430e8aff105525963b0844112af0f542b5495591ea1244412495188ee12b241ec4630f622bfc478882b107a19ea22ac7bb12e10b2622a82c905f9251e28484410a8d19963708664928b03f428c493f893610f249ec50911ea193422144838d9e05da20bc73d0815100e201841702d911b6241846c8987130c129493b9402211a087c35906ba0a0a07cc10f01f21462400c8011b8524b67768a311ddd249668484c0924329e441888370576133448fc3010d8105ce3b881b90a4105c60b8817301b117f61f884450bfa2d1c4f746c18a822be42a2468382561a0a237c46f0d810c0621e83010a5d247607e85ec923329f43cf88f2922f33443468cd291b7239446d49138fea3a5a2a6c979126d12c62a684b080eb024c03a490f8aaa1572482c9790fb9240e3d8882a920322bc2b248ff94f6079c05e81bc91fb040c09e425f8f0230842bd825e84cf1e0413348f78f32373a479ca7d11ca134c22948ed814e0b5a46ec1a101260a8a348c68f0d22068a133c57b04cd236e2388806867f0cfc1d7484592da2ce44b74045808e0114403483f856e022c29b46f99bca127c6eb8dd9108a36dc41f86f911b3094c68c8d2e91ab205c74148c9919227a2465c705102d1d36169874d0552022c0d2488789ba221a016c283005a0a2a195ca7d09a6232a08cc1190655094e45382528963229c2584261914e09822cfc8a70b3d08de4538236919729f4501843691932ca44f948c593ee1ada131c21904c61a5c53c48c18dc21b8c0d345d99d1e0d8474b85d90f5610b4753488b94f2134c44548bf94f607940de48bd87de08020a3c99f074e051c23d8a748f93280c42a89ec8de3347426084db0de10e76178839d0f9121ee15d846908f21972073c0e710f621dc0a648b9940229e245bca7b0ef62ab438b467d997619f465e48459bae21146ec4745885a3a8a39bc7370e8a2a2a45ac7550ee2070a459c6950d2e068a21ccdd708723762282c5c70a0922c653b81e505b522ae04a83090545229e69e87551a7502a60548ca91961229653c8a010879228e28786308d47177435148a194f21a4c50184d309361cf421e489d8b5e1e9444dc92d168624ba44cc4eb0e5d225e4988b31126922462898515034505b60b681691511223e2648262911729e4501874f0d2a20e219ac229066a1462444ca7b0166072c1ceca7b073a0bc2187c30f14f5221e08f81a6910b1d84284856a91071dc40f286d689ab38cc71a84d51c2e1552324c79b0c91220626785730a8521fe19d833d104105e647a807e82e705cc0bc82d290e70b4c29b486f94f606fc55981c290cf1d84110459d9412148a2ccc59d0b32343c6888d07159a33ea316ca01125d18ae53c8a010c81038e29f80e30a79185e610878104051746316862a8b9f0ddc5458a091261074624581d08833185c53c428185021062135c2810b9d094e129826a848b091466440a98152332a20cc4190ba10d8620c8e8884ef0d847178e4484eb09d41c182771b81219613a8dbc8f3309d46dd436186c21e6213fce4904fd208606088208eab1d5453c481d80d62072307c60f14f120ee472883a8a3f1f5428f4489891229e21c5c73d07151ace18286b290c714243ad85770ad117e62fc8a7a8b2721742c943898d22132c2f043879d3e3a841c383888ff31fe453d4623867a188a28ec51d14f921860c580c1086118ce3198a7a90a31a3c2d185e90a0912a62c884a883831dc43b081c0909f02f416b484b944e27ba424c33b067a0682423c69313d520ee269883a90870aec420c477100d20ee3d28a13111920e62d1843c905321545118724904f391c13f48218186068240ec6010b5a24c219bc5a70a090cd619a83370341114653c8451087902e605a80b9034117362e685ce84371ea410d481b9c66205e3cc8e4306c120562a08af70a85203e3b08732901b1a6c34c81a28eef1ddc25748019bae2b846ec455d8aba09f23acca7b0eb21ce429046558d1213a432a4451964a11423ffccfb09b6340c68c477594ea11ec3ba47fd8182177a3fdca010ef91c6e1d1871a8983347c2608cfb1a0510ce20984328ff3070c55681bc87130e2454446f99a1e1be468847f7812214423fac4191d0d1fbe39f87e7933612fa080c8fb055903fe53c80fd020229d439d843c806f03f407f8930804304fc01080368fcb1d8436847e3812a0aa23f0c73d14f11f7e39e84d30a791f764988b15126d1f4e34e8a2513e91f4646c8601057f000c15f81a48f9f280c21e47cd940227d23e5ca7702be2a840b047318346177439847c98ee21b623e1c7c314f11f1e53c80ff1402)))) (q (q (ReplayFast.packedGroup 6 0x297e34587c893630c2405382d684e333ec138432b91ca0caa455c24f115522f645e8a788deb23d437a48438a161d54360483b806e03da22dc907144a26c44218992883329dc20c8a7914ea29dc1df87d9049e094422888aa883329e441d823f14f2134c4728a13077e1e944d787d9071a093c128845114f608a44838a250d16116c20c8992915729ec1148a2a913f13942b243d194260f42261c4db09851f8e39e820e8dd31ef43dd88aa855b1ef444f82ac8a3b0c243f143d189a214720a6c6e9029a0f42228c8e5135e08fc22844198832210222dc68b09a6239437184ef01d6116c3aa849b037e142c40a4a05849e28142ef4a5d8576297430e44518d0a284c3d284d30e7a12242288795125a0aec48d8807085611dc4434a5d89160b1a1cdca7b10420e6a52dc99712ea24da52cc4d504fd295e4328dce917b134c39e811e83ab075445e4a558fee10fa529c00715151eae1bc89890f551f8e20987e294a308a40e581c4949f134c39e84508f2312ac30746bd8d0a199435e4455944a10ac3b089b1058909e6511845484cb099413c442b88561e42264c4c9086d29063ff825293b311c40d1498591ca11c43ef479d94f21a3c39e879c92fb080c13447799b9e16066f28988811f023c28843278ef229ea138ca7919ca136c4ec42599d0a3a4c75484af03e209c412c89db09423a8c75283271cfe16023c0cdaf0969167e50c8e228a1b389471b44b5896a12f44c543519d460d42274c50d09d10cd674f897d1d41004e009801106690cfe0ca8011067d141e3eb85070f0109d62cf8274846f08dc13a45b18b3e16c218fc2370b6109c618f827084cb0c7c13245bd930a16f250cc9851c2126264c28e0e848b09144c440a981522622130cd3504c1261e663898687030a5c1c0486790ce29ea4dfca1914f526b64d68a7c90a726fc53e414190a605021d2c3ab133e1e941904147874a051a40ec06f1039199e03280670ccd075e3aa81d6869324341a446178c2e29ea4dcc90b13711a2626386888bb3176453e41738a2e05ca3afc7d70ebd1e363c68a7687831a6448585c70781016e24b805a820b126c08242438936090a26ac4d50e09046608c8a410f2d29362e387e589d61f92426c84d0a35292e2178601099e1b02104c20914f121163b0893c8ea33464261472f853a18043a881a68dab24a421e46878b8e1a1c36a46f589d628bc32c856b0e5e180442289710b821ecc220408d811a068a226cd0f1a22113437a47ab8b7e388c2e68e37104e3a3c73f842d0f5519a62e9866894930f842554a4591661f224f4c82713d1110e25784a10885290e3fa8e831d2e3a4c7538ea30f4712bc1a847518f661e8c21a47038e0609fa34ac13f153a04f210ec21d130d185e28487611431183e26d8d188a6b29e414b8695023e183a27ac61704ce029460643118a6a0ab43a888fb06210d460f884a1063e13d4138835104b1290624d8934945b0bfc54443ed82761f1451643ad875a0fb417681d50401219e342889110cd0e26272838894731e7c4188806946f183431c81a6840f2c24103439d873a1d54297486f8d6e1b02211ca7b084621bc0ca80b882871ec40a189708f5b06f43aa87ac946b25e43d889708f2301cc03680710f2128ce078843c91db0c2447649bb82d226ea518c3611d2d071e0e381c488c719ec4788462945b1d5422849b98d0e26e23dac48b0f690286050853c9423324c53a8a7719521bdc5084a2b94f602cc1194a299b96262a505c30914150b0e7158e2d057b0af41618a888cd7370c25e866a944303641564143829e050a50ecd3304c1286e74f897d1d412866342873d0a410f56162844107a928566628986931737844c5423d847a1802508c26907c116162c28e3294170244151492d91ca24b2446c0eb1119097618484fd04b907a62e0897b0b5a1b840f44a0589fa1fda4fbc3e119e1010e02182a304571ef411549f3984215ec1c949e98502205c12349e587c212ca4cac4df1329276e27a835093b312cc25849d39bc2262c70549ad93fe26b2335cdcb0cd5094e697825293873034610857b09750aae04482aa84fb1cf413e47ab8ba61fd4334c6690f5524b615d892c938311dc40149bf8f4a27fc37446f38b063a8a26ace0d1c3e13543798e32937b05b44ddc1d3027526e62e38336936f22440d184910421113e39a852e8593113c164455389ce0e222a7c54f0aa51476461851c908f280c42344a394f2284c251403b837a00ec0df438194f21d3c1c0860f8c1e069a4dac8f509d615aa0f3c1e7017a06f24d9c9b1136519de53d80bd0ced1bd637a8a8a88a71e9422944e98d3613a2187c0bd061d10ae58e842a936710ac16240a181421502447ca7909a608323cec4d30413284c10444e989d2223a325c8fb06120b120a0c79d02811766269864a819723e447883768193032c064444383e213d42ec442b80da01c44c942c58cb2110a064c0c902710afe7158e2d058a0afc21549b180d601bc4c94539899214e24d6c7a5086d26a63aa81c2934b01ac03785ad0ef926863d1854c8287050c48b499580e201bc220856f15fe19624c9c60112e20f2c3d885c1034d25fe2e083ca925b197423b84688dfb239437e4815902a150c23f81388d2f25fc0d346958d2a1a5c37e48a7914e29ea48bc82b15fe20ba453c1c703ba070a3c0c4910c61) (q (ReplayFast.packedGroup 6 0x32a4658870a811733bc68486f0802b006400a808b05a60aa215ec0590b710ab613385911962285467883930c1e29e20eac33d067602c20a9c9bb14e905361018a1082631d8435a4083920e020c54f8b2d147a28ec53c87d9047e134c42d88590f4a223c29781a30592236a041ca9f165a020c51289ec81af1adc4424083847e1f641d280d70f4a2a7c5968a3d14762754041899f125e24dc090813109de0aec40488df10fa29e429789750cf504c63d287d9047e0484472814c81071f64124823f03aa09443d28a7514ee1b5452d851f0db6239c17282df155e0b2c17784f110a6086433582bb008a201c0418a75135e0ee41e18a35057a069c04c882b055a0ffc455408387320f7421f8a55035610c428884ed0ec20bac30485c702fe22440d18081010615bc0a981308db729dc36a84ef0492147c3ec824f04a20a641cc8418826304c454546d5877e0ce41cc42998f4a19ac15d8345087e02c40d582d711f61acc16381a70efe124414c80ef034519ae035897b06aa1dfa0eac7a514ea0ea417681d5065629e2298c601047a122c2b442bd919e0af446b8a52874b142459683a50a621e2a2c2c92f126e04842344531965a14c4238888f0f1d14c647287df14f1120e6e188650cd51146549824f09f90e9647287a5153e277c1d2850908a10e964ef89d513ba035c54f8a77147a28ec2c2850911ca29d4298899f074a268423b84828a63147c36a88e50f4a26bc1cc87d9047e094421f81ab0a0a14c236ac8e5146a261424145858f4a0efc19c87d9047e0e644cf892f126e0484496453194961dfc2418931106203bc46d81a28a0b20dc42044838f4a292c3bf81a706ab03d449840d781ae0d5476c4451899e22342a0435593be29d41d3832d07321062073c3d70345035e28480d7047e2cb454f87d911ca1e9453c88bd1242134c36a880881af29dc53a83a7120e093c54f8b2d147a28ec3ff80d71a4a1c8c38a80e712520944241850508a228943ec8a75074e0d5427b8aa10db606ac42c8047136d11461cc845081cf08fc53a83a7049e1f641288483144a29e422e84590576197402389230db5035e53a83a714ee08fc6d7824f04c21e6470b80e714ea0e9c53b86f719261e9c6548cb1142a29e43c88a110406308445084d30a5e10f416489290a62011c09c80d711d914c6472880b0fb1039e54d8249097a370c71f8eaf19261e9c054800b0dee32a46588a1519ea166412982371b6e16ec24f8dcb0b7a262c50c8e230b9216244138281048e205c07389290b09039e3ec89070f4a039c49c8a790b5a14c447288089247134c49f458594f2134c21e4531857629e416484d10a5d039e3d2892712f629e4298843d0592039c4048e2d10fa16123ffca75074e2a6c483824910aa288c3dd8aa1047e0e643ec89af154a09e44918601106e197404c882a898301b423b894684c329d453b8c930f4e02a437b8ca91962285467a8a7919ca33bc68484c1143a098469287ff0906003400785de8987129c2614aa58f7626bc3ec8a7909a214bc1648916954723d427088ba8d2b1a5453a4aa1921a0cb44f64a9f940629e254ec313060605b2375c6eb0b692a6e1928a99877e0e6254bcdaf0a9d18463db861091fb29d416985ef11f91b7651284df0db92a5653c8a010a5920e616c883895270c2416b4a9191ca11ec29d4a8585821412265c7711509081618c89ea83f707ec10241658bce0592251c4cb09452a3e37d867d034d13e60f984f8853f280c14f489d9426227201ec1170f1a00f40af489d933a2272281c6931406140a546c56901a608f22b3c56d1622159a543c8e508f60c82488c99d0b4a244417b484b8d3a212a085c7430a120c5a009c0fb0216004a41cc52315151a3e3478838950b172c0ad470b8e162a0e3b28a1494873abc257440988122a2211ec97512ee08f2385c4a90e16261a113c761044d09fe70b84d50b12205c13f8a4295031a4c39d848087f318041fc46b3906e1aca3c8cce519de1e4453c49ef922a147a281c9ef168e27aa240c5031622120204bc09701e21e3a527ca4f14f129fe48384fe94e73464130496d92e22c744b64a71906e245a526ca2f14991de63cc87788cd7373c33545b98b7216843514135826a068a537c06b0b5a1af24c2c4770aea14fa335ce170cd5143e287898494db0f5c3c74a6b8ec20b124dec2df05fe0b5a455c9bd1511114653b87d914f226bc12d83bf08a1096e53b83bf04b51c9659e88f288b70944455425b84b629e420c845b1372141c3c7425b8e4a3b6453b8eaf04b608fa534cde50b791c965128a790d161c924f4c9c3047122062858994847312c426d8a78844b08e4112425b90aa349c53a84f5142209c453c86f719261e9c6548cb1142a339467787ff04a636e471f8cfb015233d468386f1143a219424f800b0b3209d46e885b30b7a12d412d459f8eba0bf222dca790d1629a453c8a77077e167c3b88a75047e1efc2698a1308b6239426e86e3071614b428580f11102021c3c7466b9b5e12f46db8de50b7a19aa2cfca77077e183411f845b8f4a1f64472845a896b385c6d789e9096a167c2e249e99b5e12d42a78a1909aa388c2c489e894d310643c5868b14f1202e3d2880a884b0cb421240b594f6065c05a81bc8a9f370c25e854e94cf228409c4a6591ca11c41904a6399de1ffa530c69d13d9) (ReplayFast.packedGroup 6 0x29d41d3891d144a24ec3d140218e7a1b042bc85770aea15cc3428a7d0bfa08540d68021005a199c34481a28043041c39e802105f623a453b8157093603ec017852b059a069444688c1135e01cc34b41578a3217b41d785cb144a26ec10583cd09ae19940ab883c856f0b3c3428a7d0bfa08540dd81b30432131c352897305060adc0d6866703461d7c010ca75074e03f401089448ccf24543db866693771d8451286d892e703042ef496f8182177a4b4c143118124fe26686c0927726bc1cc477594ea18a44ce85af0ee9244624b878c85430fc415047b98f7225aa362c7b70d8918b64a2891d144a18b21a3c3f108260f9a194c7b7068e0ca246bca750bd2235a46fc47b09e51a3e3478a7889cf139c3b08a2f0d361bb2086c0f5021901f653e83f100f922f65988802821b043423340bf81a615a405f81a69177185c53c4847864a0e620acc82502b220b2407c8fb05ad04e647a8226808b29d40228809133e04e2150c40d0541035636c80d50da11fde05980c50c8d1f5e3a784d30b5e176c45247d18c8e1d3c2698b0f15211f0e483893a89c7138c46188ba8f47183431c822f0d2d1e5651787bb12d11dae34e880e8ecf08a41f3474794f233945314201839e0802291ca130dca23444c785228e5b29e450184d30a5d1c664cf89af07311c2e2668a79041e0b24507899b07751b2e2ee8a0110ad021603c80850a211afe4cf86d48c1f26743074681800a179a31ecb31100d18d61d38a9a8bff0ee41e18a8886070c0c16e82d68b9f29e426687948adf20dc163451585aa0e644d7896689e3172c36944cf834213dc4a244bf906e1b2a243c7230e32215a108c487042112e649f81a682f306f43b8817888af0aec30084518b8225ca204c817072e38ca1ffc5cb02361b421b2ca750c5213ca1a0ca0712ee225a17ac8e5141a266c3a384be85ab0efc19c839885331a4c39e85fe845b107446e41079356041a0aac4c70d81041e47c8364820b29dc1df876a820722f440440eb87fe1022070ca750206059c34a40cf8f1e211a066c509099e23942b980a388f61d0c2a34039865a24341a283dd068602c401c80a30fb2177c0d584f90346244453a823306321a044ea8a3d14761c2c3d289ff14b6086403d89ad14f2083446f85a70e6a173a051c0cd035210fc1a2834301620f74196890d047e28943d180a2819b06a421f8039068a0d0c058832d0f4a27fc486821900f629e44d684f1103a152433182d70fb20c240668491068201de15d82c680730d141a180b1065a1e944ff833907ba0f64486885513ce275c11f824900ee06a421f80a304321afc0118a790e5a22740668451061200e203bc34500ee177a066c3dd065a06a421f8a79113a29d41198023043209243eb87a513fe0f6448684910a2a0334124834506860ce419688fb00720b5a066c2c710660aec02180d308ae1d6c3b3863d11c60dda021c0eb01c2159a01cc043071e0334067822d007204e4083810481471e944ff8a5b0fee0a6424884310a2213b43eb87a504661d8428a86d70c6a15bc2a488f902aa03a4051899b0cf629e214cca75113a29e203bc32d07ba0d141a180b10f1e244453a82330fb221541ee8345068602c403b832d0f1e24444eb89e70f4a0ce41ec838f05ea2434196833907ba0d141a180b1049200343c789d710b2279c4ff88fb05960c2435982d5053210c453c82190b4e1b8c54a42f585ae1e1417a8a6d0b8e12e410c80cd0046033c22b80390fa20aa225cc4b90a211c2e28885c709731d8425c42d590b2216c536876105aa1802340c9ff0fa516163aa873d037d09161228cbb01521e9c6498c91158a32f2261ca7714ea05bc34043b1933e0ec2051c0a30b09123e2618a78855b1a7c247427384e60ab202cc05915091bae139870a898301ac260403d807a29da308c07314dd16562ca87c28307060c37544f992121842277ca8114f50f4627c8a768027003c009410b821629ea195c32b14f90d061e88a7c84b309642774191868206443cb485793e22d044f5425b935e096a40ac85913dd13a642b84e88aa7215c2a9433f801e0cfa2a4c8eb0a9115065168a20890329ec349873d0901106e2a087551029101653d86cf0e2d0ed631083b5152905b620d840502d90d564bd835512dd16862d08896936f241c500863e918b27ec4624951906e12b2315ca79140218ac1d282bb12a10236079808c93430b8c16e816c8fe71fcc15d87f101c524fe2d5877c924f11040d384e10ad9248e3498a0113e1239e53c8a010911137626e8a788d7f01ec2ef448f94f2280424785a70d7e119a0daca770f1a06d431148d794ea168c3ba48cf94fa0b9403d8282917b2be440244dd899a1372455c7a9051122360b0801f02b522162e5815a909716bc50086188f0f212c5a2878690fb1a4c429ca0113d9210653c869314f216bc39d862a9017289453047c384321f0a3ffc5af140224d23e7c67b0d0a18222a2c3971c6d128e2518a788a6714cc2a2853f043223ac14147cd8eae200a3d1c68b14f11c2e15682528db7174c13f46b58d261f32335c7cf14f116e62dc8a788c5b172c105411394ee179c0d281130f9506be08d81f3035d183e2d7862c810f021c40345b98d261cec252458b893616bc09f44ef9d1e3a14749858b1d521e8a1d2c6410d06069a177c755039614f216fc59114ee))) (q (ReplayFast.packedGroup 6 0x40a06cc2bb0d9221ec0d38b2f086a21a43a088b2807b0da42a684d914ea11ec11f87d9049229dc1b483250a9a1c6415d880311d619743d4893b077e0b1c24b85df022e057c0248961007a1e340d685a501b213943cd81a281b329f41d187710da2067c0fa862301b20d5c145454d8fb2092452e43698fb2092415d836508d60da42a645a592be258c41745a18c7a0d9a2a6c897140229e22a1c287050a23ac3d4880689271e8421a88d3057229f21b4c7d904920aec1638369103e29721b4c7d904920aec163848b04921f6415d849314ee0efc2358365058e125c12881a7000a1e8448284350a9a29d44cf839906de0dac1b488490bce16840d380050f42124c3ec8249057611ac4828a7514ee0b1c24b83bf0a9a267c1cc83690bce0944424836b06de0ae42a1825114ee0efc3ec824908d61e842a6899f0732212416381ab0b2629e42d384910345168653e872f11a6150a2bec5a50fba1e6c0d1454381120a9a249cb1714f111ae4ac8953105d0d964a68943105d044e4bd85a0803739fc7418492803327fc52d40178036006400b83bf022508462358210833b1bbc2a1419b8b4e187a02bca7500c2015c4ce847306c906060cd818f030206743ab884c88cb29e43a784648af31b3c047441994fa10622b8c08b143915be4618aa283bf23ac33141c783be071a2b5c72b06f510561bb84148ad3241c35a45658b6616dc4008dce8a7f099c134452789d623d42b843e58e7a134c5098610830720d4419818307ca16d224ac6e1092a149a295c2bb0a4f270439445078f4225e407f44fb917a1312279c505106e11dc45e44e79962285222ac891113e068a223c07b0a2104963e28a791426293a084c109024a0f2a187c30f14f510866838d1c87ff26344c88a8a858b370c25e8a2880ef1a7403b8517017a1d843d888e705890f7e31486a281f736bc3cc80fa86e3134c2a34129825229da1b1ca790d261f8a03bc07710fe02f448681b90a2e28943b0865908aa0d8c1b8896b07ae04d42e08565057613943b4824910590f3e220821481f739fc6e184bd1b9e16ec07d4371921a172c1b8896a830b06142be823c82c31d842b4407794ee09240dc8517017a1d8432c807702c206ec0dc83cf077e1ff41cc812882c329d43a18517017a1d8432c81bb03720efc3ec87fd0732045c1d78911133e11ec24d882d0a02058415d407786b62894483836312d61f642e585c1026a01da0b0c15702c104a608b8128879f145c05e876106c6241c51281bb03720d6c4b589af1276172c09487fc86c725e41b1412982c204a428c438d822a17b4094816086f726dc2b9821486c725ec162435b920e1152197c48b0add085639e893e829f053c081401d8a2e0854513801d017a06e409c849714ee1d8427583ff077e056a18ac7a10205051646f8a74803b241c18a8145144e08540dc8517017a1f942e5801d0f6625b409a8138862b25e400e409f813e20ba0a2c145003b007405e8844828b289c3d7807100da06e428b80bd0272125c16d877f120e25e40a242cd920e28d215bc73d0b9d08563428a7881eb1d8427586ec803b00740dc8517017a04e424b8491042a1a64406800110421e342e080f4842b13ac3b08a2f0dd903d64bd84e7145e184c3dc81a2803b22e407a801d037606e453b8105077e055c1cc899f0182177c3cb849b0fc204a4105ca7508f6140207ac021003a25ec037806b1446241c3bf827901ea1c643be417d94f21a4c233415782de19d453a414592e2172c09a401d803a29e209fc57911de15aa09ac497135e056a07fc937162e24ca07ec5af0c4901064cf863e806b0cdc442401d8722007402087d9121a06e428b80c1104210fc0d6803502b628045118497090e0e14318830c81f737943d5402f87be13ea016c041003a0682010c021065e0cc4410402181660b3c060801d0fb206ec28b81b300421c7439187150e1a141c083823f049e1ff412481ad026a11ec016849b01fa13cc53c899f0e32266407d84c7005e03fc53b402d820e14642e5813f0a32172c0d683a712760e641bd8a770bda2894316802c827f04fc4d3871914ee047422383af0bda289410580d50db20f3415d812d02fa1f3209fc5190b9606b453b83af0bda2894105802c826b29d41d384cf01fa0e6409f814514ed03ee53c86c1084210f42bc82d8805f0b040d187b70a4e1fac48b402d8da21b6416086c50345008601082cf016606ec0dc85170492055c3af87fd035a00b428c85cb005e267c38c839906f629dc2f68a25041604d2017c1bb02ae1ff428b81b901660b3c0108249005a08fc3ec8a790a32172c3af81ad0d2629dc2f68a25041626ec0d184950266040a016c75f035a1e3c11f87d9005e03ec53b80ff06ae0d6c1c68215005a22340d240ff94f203ec07e875f035a1e3c23d874312762a6c15b8a790d261d7c0d6847b0e86041c2b985750aee15e407f84c70a4a0b040d183150f6e0f3c20882d9134604341b140ff94f21a4c24d80ff0a5627144e68968856f1b0429f8219099a131c3c482c10346000c3db83290fe2245a0abca7502ae03f44b7415794ea0e9c0dd81b3027e25bc53a894514ee05141cc4021849202cc53c873d0a2e06cc01087f709a629d44c183a714cd008653c80b30e7a1a1416787d9037606e428b81b3056e1b042ba87fd0042141c3af871114ee) (q (ReplayFast.packedGroup 6 0x96a177c8e508e20bba1d5c78f13ce2cfc1d543d394f2134c33543ab94f606340d48a77064e1c5c3aa80c114f210fc269843d093603dc3fe434b8756267c3d28a648617222c07489e7167e216c42c878f06161d7c22d430b91ca117c1e940e981d2222c53a430187d20d2a074c78f10b61da442c845f01d10846253823881d329d423989e7167e239411f8a39061629e439684d30a8e047c21e80e9060224b4302821087a729e43a784d30c8611bc21e43bd9066161c28d439f822209e21cec67b0a510e5617e8a8b134e20ba1c2c3f90cd90da64d7821a801326ac0044365857618f4295434b8bfe1c6c1cc40458d5e01121a4c3090f090cde17288ec85bf20540d142ab8ee20794319429b8e9214a20c2c18506ed0a1e5098452850b2154513838484ff0c143c242698042145c18b422b9c2e1c1210dc3a7073108365008907136e069c598881c828324240a081370a3d027e04f882481c711ec07142098d0a1d8430642058dee29da0cfc3bf108d057e19c83e681b3217c3c340818d4214e203cc24f0bbe02c403d84308023004406c8249166e00f43ec823f05760b1c483808113ae274403c8a7d0f4a0814248822b01321e3c40486010efe267c077893b065a225a040c01104922cdc4d7803d0fb208fc53b82bb058e125c104821b02be1f6427c81ab010202640d1860107ad057e512815f0fb2092424582c682bf069c146866d0efe001411d8a75133e172c15c893b04d2057a03cca7713a201e411f82bb0fb208344e889d7120e2cdc4d78a77092e08fc15d87d9010202640d386010efe001411d87a107ae29b42e582b9061a0a6c0af819f126e29d438c85e707b20f4c04482a905960a1a106c20509162cdc11f82bb0fb2069c336823b0e320ae41e9854280f3269c4d5823f0fb2086403c85b914f20d8c53a82bb0dbe1b943ab85a10a56026423f899f034e1a041f640278432009c106858514f109a61e985e700f2150a118c719126d086e3ec823f09f206ac15d8205010202640d1860107ad08263ec823f09f206ac15d8a7d040a020404c81a30c020f5a102c8e50b41004606c8249134e26ac3ec823f05760b1c483820501b2092401e87d905760b1c10d8010840b29f44ff8815040a08fc40a87a503562cdc4d389ab05761f6424881a3063208ac40488070132069c11d88cd11a221ac4cd8a8b041229e2102c38512ba285c11889ff120e06ac04081a3063208141e380830e0e0cdc53c42318b42197424c899d14f2140c39a808284131cd4104422b857621a411d8484843f288c43e421b84921f6424582c68023241c59b89a7135608fc15d87d9034e08ec3d0801113fe205443688cd11a221e423486af1472266c0408a8b040a1ce40414011847e092415d8b37034e08ec15c87a1000a18040088907135e29dc24b824f0fb2067c53a8a2507ae1dfc2e5815f0bce01e4134827f0fb2087c118821b04560a14144844511d60b2c405880701020c34155427f86960d2438c810284d30e9c49d8353069e0a120cfc99d020503660d5801104923abc4d7803d0fb208fc6548245001629dc15d82c7097a370c6d7824f04a229ec69387fd080a33ec06c8a7d1c06122c248819f1842080c16f8cf50b32341c18f86f10b7628741bc87991b9e37944c4826904a636dc6e5898b1c1638942e4854514f21804309827f1db228943458a0107ae27b471f830d104e385c14083579196091a13fc6130c02069c11f87a114f2380c7058a7d049212f46e18daf05be33ec654824519ea341c3788a1d0f32373c6f289891c4a15140058599063e16ec1bc85c9072a3abc74787d9053639fc283826b133a174c50882710a9e0f5c0d1874b0b2638fc4ef827e853729f411f82bb166e069c11d82b90fb20cb41f8893b0e320d7439488eb0515052e0a583d6851b2674336426984060b7c3a3419f94ee093c1288a7b0ffa101424b85630abe07ac53c815b144a13c206cc7d904920aec163848b0fb208fc15d81a70f3e236c0d387d9049208fc53b824f04a2004453d87fd080a349c0d58eaf007a32a4122800b097a370c6d780d9047e1f6447286b081b329d4649821d0dee13d41348cf50e8e0f8453c8ce50b32094c138808b063e36dc50e85bb0f32127c2de88e508d21c6448680d90536169c0d1881481b33b645128a5f1c7e12d201ec7d9049208fc15d82c706ca11ac2d28369064a00f4008828d033e29ec3fe8a5d12c226ac4d38b3712761c6426c865d14ea020404c86b1034e2cbc53c843501b2123443a88770739067e146803d03560da43ec8249057611ac1b282c70916297424881a71356269c59b879f086a067c0d388d1119a08fc3ec86b10e6e21a443a88770a3e1a3c0d1428d8bb600f40088a7d06d20c943ec82490576169453b83bf06ca0b1c24b828d06ae16ca146ca7b0ffa22c42458a5d034e258459b893b09b20e7c1d18a75051a086403d802714f206f423d874f0ee20ef4368428d8a9a29dc53e8333057210d43d4828307ea0b5c149828d051e0c1c2a0817103ba05722d9c7d904920aec16385b30916069a2d9c03d06d20c943ec8249047e0aec235806d0c3a258438c84d914ea040c0d587930346214453c454d91d6051a1abc2bb04921f6424882c6833f136453a403d8fb2092415d82c7092200f453c868a807b0da42a687d9047e0c9438c82bb007a) (ReplayFast.packedGroup 6 0x279c09b813313a2277c48a800111f203540c18195068a289401b806f09be08c428586ad12ca1dc403281c2830729d432488e903061192032c75509b900de300803700c9035630b8a78813f0d1411f8101026e04cc3db8837091620ac38c810280831d8c4df403b868a08fc080813702661edc01d8837013e20b438c828a807708fc08089e7026e04cc4e889df122a1edc01d8497104a0b1c4d58041068a26ac062897707921802020ca750c9223a40c18464807700ec1a2823f0202279c09b813313a2289448a87b70002010453a828f0202277c06a80bd0c2e29e206ac101047e00ec0208a7514ee279c51280d5036a07342e581150d7629e20e6c101047e00ec0208a7501aa01c41a289e713a2000453c8665039a146424d83a516062a520dac345020204cc4e889150f6e00dc062896d036a12cc53d428f84621804062845114b90a2e04c880484b729e426e87550e7a108a121c0c512d908c653c84dd0b0a073600784aa81ab29dc1a281010266274451289150c0200dc0328a7b096603161b4823080cb065419f85190b961dfa020c137026627444ef89150f6e2674254864908f6040c47588e111d220d416b80bd018a0e1426f89950ae615b43b8876f0eba204c3c68414807729dc08089e713a2277c51282ff060e0b4401d810113be019453b810105a20c2418382ff068a279c09b813313a2289448a8195037a010425983690e3224bc49b849b0c02250430380d4808306541a288a70e2e06fc53c81cd0c1a1e8c180804080cb12a4080806700c20c241a289e7026627444ef891514f614243b0840b07da17c42fa831b09660da438c892f126e194412186a90c02250436e403b94ea12a40ca81bd0076018408089df095206541a2804714fa04dc4e889150f6e019416588410c0212d412d893b06b217941ae828a80771c5c01d80d10202277c254819514ee0d140238a7d00c204dc4e889150f6e019430084b504b624ec1d1830085170a3c14544b5933a289448b883113260a8425c4041808224ea0dec7710ec206f2259c7610a1229dc1a2810113ce04dc09989d1144a24543db8917106212cc1df86bf043629e44db89370cca253c36e44b38ec226ca255c5fb032a082453d44a994f6142439344a7935213721e4ca7907921c2a011c34500020f641ee8a0509fa0c242ef802305ae0aa440a826d14f9127e1f8876689331d8444c44958a5e10f432286c0891f1e6c2c9448d91ca26b2242ce1709a91206534847306a90eb62c083ad08e720046e5446f94f229f42698a0308ee11c429a446b88e20f82234ca7d10b6132222dc18d0865007e3b6801f1161051653a899d0289099e1338987195214fa229ca7b017a07ac0de444f94f2136c46c444b8f42241220bcc210af609ea209ca150eca080a17dc2e511d60bea139c9e50eca09ca202c99d0d710fe64ff80470fa50fd63f8882e82cb0efc0b243ed94f6142434e822087d3340c53943e18dfa29f2101c203130e32a44be43bd877a29f2102c27113ee081464843bd8f4a284c39285d8816b165c05a40c9857a0bb42cc8063019100d6485803487570eac53d43b98dc612520f7c08703dd0eb66f38988871b379c50c43559bce16f21a5cde514310d064328dd086171e642b242f78f323742122c24519e9002e122800a815302a467942ed815233d215ec0a900150a1e3b984aa84e71dcc25942718ee633c2133c2670951098613385908407080c2544027871a29da012c025004d0036006857884b715f444b425388261ba211bc273091d07de34f82bc83a723841de4009943e00220c0c28714f9044e485811282d3283c3f741538b1a0602040c85b0101005e00b8a76829b139434d85e082031f5427c40eb920e202a074c85f0ca902d62cc80b48193287411b40b58ae208da043c2030b21018e67d84db0841016634280630bd2168c02c404f94f602d433b81950bbd011e53c8b3f13be096c42d885513ce278c4eb80e906160f843c78a7706960fa411f80c907da0b541248769007224ec3d2835514b610b473f824f097a36bc74781070922370c757850919261e9c054800b1c7e385c6728cf30b32011c05980a7016234942fc8c21043a098418f844b029a33bc3cc85bb0f2212ac6e786f904a616f46db85bf1b9617344c58a191c461b6c54b8271032620ec4bb80cb075a0b1a023cb3f13be096c42c885b10aa279c4f189d701d20c2c1f0878f14ee0d2c1f4823f01920fb412481070ed21e9452d804f000e074c0a98169008e162c1a082f70932266c17e8806809f0b5401c893b06aa0e641dc83c3049e12440d489bd07ea23ac176804f151208a40fb8867075a021a027ca8903ee03ac1d683e7009e245c16387bd02010fd659f89df04b6216c4f389e313ae03a41f0878f14ee0d2c1f480c907da0b54124803912761e941aa87690286041c248850915260b5c4078615058e02fc0218833075a0b243ad83770b390fb639f88e30fcd0eb615d82fd0592134422740c98616277c074825b0a120f843c781a9069629dc1f483ad00720e641e1824f11421a540648169137a0c04114841714f10fa62878a7887c31e7412d43ab94f21204269873d1465096e53d825b035a279c128824f0ffa08a40df8755111d096e0748a7b07561e3c18588590696096c1a183dd068a29e441084d308be0bbc0df425b8732))))) (q (q (q (ReplayFast.packedGroup 6 0x349412a8a1d11ee16042e18ce51492113c6db8dcb1316382c7128e370c02209c1408247102e08ac3dd814701e60eda01acc2113e60aa447b85810b860ca4701800b04c21bdc6588a1505da166429f89f7124a16c42dd837913e60aa447b85810b8630843498ed90e7a079467282371b6e372c4c58e0b1c4a38dc500890707a2209c3008281048e205c1158147090e09e44d780348653349412a86eb1b6e372c4c58e0b1c4a0c8e71b88270502091c40b822b05d7288c326814701e61dfa15bc6cf022a133a0bfc5510d82086400685de811b02ac2458aff0ec21a4c129808d0e4208240d38907067e10aa05dc33f06b502363b08a7d0e7a122c12980ab049e2bfc04682690c0602ec39e84970aa2037c27e83730d820454475822902c502ee4ca835b03d20cfa046c761091612440838aff011a02ea0a3c90702fd02ee4ce828b0b5e241c50086930e7a0f442dc8531098e02de49c87a10f360adc1ef40ab8e7a1d843498a75015608fc53e82e5136211ec2458aff0fb228044ce83d1028e1192055ca75020e122c57f873d0ec21a4c1298371049201dc13485210bd228ec19185510abe02dc05d80ab14ea1d8424582530e7a0dc413485e915fe092423d8491092e154405b837300ce085411f82c10ed2068c1ae87b707ea0ca2055c0670c120bac11f84f70ed20b243328b1d01561e8a191c73d0d261d8457f837100ee148451d848b14ea041c5008907133a16bc105823f073e29d423d806f063a19cc3388109064623841ba432386ce0c8a1cfc21d034e14c43d0893886e3380c25e8a7d0012124453a82491b8632a40058c910f4e303413382ed0b3208fc6d7857b011a308413889250b6216ec1bc8e3f1d5e3b641cb83710bd20e7c3918a2502a90e7e6928a1d11ee16042e1839f0af63244606826704e2113c6728286873f36dc6e5898b1c16389471b8907104e0a04123881702fe08aa1b8c73d0135094e4ce837a82ff0c3410f41498ed210440d1408d8aa20c240468372828f048c1464011944a1e8a004c50900122bfc2458209028e0aec0d387a1047e241c215837104a210fc00841478ec20024342872081572bfc24889ab134e20641b483710e3224ec0a4879311ae051c05581a311d213943e7408d91d60b5a004c685120e0f3c2458aff092209241cf8a7d0ec21cf45008253011a1cf431b8313132e2cc44cd881d0fe6087430081a7112e1ec421a85a7000200240d184c7041e05fc437408d8a42095404643d1899a1884107408d95fe1cf404689df0d11094e24584910e7a094c2a88337042a0c4c03386011662225c40e85a70576069c0d1876904761d2c24988950a390f3e245839f0e7a29d44ce85af1402141c1d289348793292422743bb898e1dd21cfca7d04850e6e67289e4870b3abc124823f01f50dc640c8719020504de035813686bb26bc1e885de86b332c42094347873e145219fc369066200442ef42cb8f7624f42848831047628d44638893134e0b2a18dca2f0c710c4e283891f099a18fa10ec071079d06d667d84db1952002c2cd8c93043a1e9c17680630b6216ec1bc85bf0b9a19a43fa88271c6e388c0da8a731a06339467742d19116068a14fc665053d0236248848b000228044ea808d03461dfc078862108e90b2e35b8956856f043432081a68553136c53942178f52085c081429f88ea069a147c98b07190a2e39e8a3b13fa0eea12dc8e11066200a04fca7d10aa027a0dac813104606d20fdc407062607ea0e9cdb703a502762bd82708133027404c850081db26742d7873d1476280448389b701da1ffa0e9c341075903b623a80ed03a60dda12bc99d108226da121c32d039908c60bb80750312177a114c5ef0d4908863c78502839b064c1a341c1858213fa0b5c7190c39026e04d8a74828b0ce412b409b8b5e0512030c09b013201820b3c16702d6100c3a641b59bb2370c3bc41838b5a225a0aac907124504f6035806f026f01cc10641338c0224e2080c7d5091d035648383f914fd0346224804713e9027e14f8a7c811329d41d380e080cf1cf40aa406580c6339c04540618e7a0dc201dc2b714f100de4cf8a9a805329e434983d2801f003c2fd80f68047038c1f14001847e04044f381370266277c01b8023106e01ac3db800100c2019c2458917058e269c014882101a100a653d84a90a121d8411085f10bee109c23b85750eb2130c2564023806e04044f389d10002008c014806514f6208404f81c10eaa1372014ca77020200dc11f8137026627440338061061a289448a87b70076180451289150f6e00a42e0896b06721afc06289390b5629d2014c2bb034e00142498029133a040a014ca75018a0f6419688970936177c1c7801111f60aa401480890a92179c262813c81a31524282409f820204dc01187b7000224544e8813313ce29dc032839b01aa29ec4108a25013e289453c86bb0c1a25844a081bd07ba090a04fca75013e06f406840d5944a1e8c53c409f84520942032c4df00e201bc28489648077115c48b4023847e04040338061061a279c09b813313a229dc48a87b7000213f418482d7004623ac3248a750912096c300852b018a1afc4b6403780762bfc04f803b14ee0d1411f8101026e04cc06a8065006d03563db882b0e32040a032c7b7122a2894408845713ce2744000825a806f08fc4188a770202) (ReplayFast.packedGroup 6 0x36c27e8537022e0acc0b2405f91d60b843ea8648809b045c1be837f14160682025ca7d0bb2143c3ce878e800f001c11f40418a121cf4323808280233abc53e8e3f0486092476c82c506ad001e0038ed9056e3034130873d1a4a0104284876119523abc18b8249196203cc008821d0c0611ec00487d903d20aec025828c8023324429f8a7d072e385c70184bd1b8636bc6068261057a0bb42cc831f0b760de42df821d08f61f6400886fb0cfa0a32025c575095901060038ed9056e349453a8c9314fa0e5c70b8e03049212f46d78c0d04c20af413382ed0b320c7c6e185bb06f216fc75786f7002214fc654401194fa0e5c7018e3f13ee249450e88f70b02388c71b88270502091c40b87051316372c6db8ce50791001e00485090082001c4838a010022016423d860f0b5e26743cd8897051610bc033819d0c521cc43ed86268023001c2168e7f056e36bc7478c0d04c20af46928e1714ea324c37b826705da166418f821d026e3abc21c82491b8632a429f8a7d072e380c71f89f7124a287418583790b7e17342e988f70b02388c71b88270fea3a5c75384af03e209944ed84a11d463a4c74188170e0a262c6e58db719ca0f22003c5090e7a001c205876113be0c5c1248689000218a2003c2b714fa0fc41968509144a0024349873d14ea0e9c12483690fb2086c12182510786102c10e8761020e28ec3908011045e297400184770e5615d448b88f111d61b0425685330d4a05bc10b88fd057205d402584630f9e013436c856100be07fc2e5894b00b620e40b1800703f9010651e8040856f1cf4284864701aa020a10ec50900de087213cce1704f1092e182824b11b90a6e6498c0d0a7e29d437b839a84f316241348e2283a7385c2e285bf1c460e5c70081d284d30d2c239838c84570f243b28286845308541a488eb08f6008a110c2bb1206069a10fc8fb08a90856184884e822320ac4b8896702221fca107c85b0711070638288d4836b0a4c056417f94fa0b942ca878302fd02b63c280ad0bbd066e1a9834f119d031e483821e816f241c4ce85b91082031c30080b682ff1654455860e82b7043c54d41458bba0a1206cc69301b21b2a092c3bf064a086a07eca2502a903ce541826681e32a5c2aa40ed890a205a066ca7d1c060e5c48740c589622a5a05dc81d0c020aec06287d90d2d02ae39d899d0b5e0182051c73b133a03f2046c40107cd02064cf82d480e7188c2ef4061912e18641d24035892e26bc0ad402f863a069a006c00d09a6002439e814511ca1a4c16a87d9133e0ee4107400d8a1229f4004876105aa267c39e800d06721a141248001049e09441df840d0e7a086c24f8a75062e148431489df0d1100364838a010b9e122c31f40098a120022005ca230f910026004873d001620542488081011a020c0e0400b8ec200bc00488e500c21cf457f8209001a22743d283e514ea069c15d87b1047623344688035001200bc00688e500c20824300800b0ed2020201ac23f0a561314124899f132e266c092861d02de26ac35b839d0729003600488e515fe00bc10487610d0a0184269873d047e092419680730d0a239403084d3014600d4006407394ea0da43ec861d0f4601cc4e38886806b152c1b6402f8012134c3b0873d01561a1400488e500c21d8401a802e81571a4c5018815092202340418733044203c421e408d8d26002447284d30146152c23082d0805f227453a8a130f4a2394269873d008e241c00c8083086e148417a8569046200ba01ac4d30e7a0cb411f8a030d0a047c0068a750436090c20c8046801b239406686b10fb1002e485819a8013142425e80090d263b6453e83971c063a3c3b08eaf0916041c00682e5006a39fc2168a01120e023401a800d01561bdc654800b09162bfc248873d0ec200243498a7d1db20e5c70183371842021c6588a1505da166471f82311a4a148412a80bb020e1a4c07686030c1615dc14d8621136d02ee649897d13ee249450e82eb04ea385c1c2408d8e420824512849d1326202c0d38e3f049226c451d82cb0896370c11f8e171b5e06d201ac00d01562bfc3b0873d0d2629f419b83d111ce02ea006cc0d04c202ac37b8ca919622854176808d192614fc4fb89250016166453e8e0300123b64757800d0922241c500848b06f62cc440e821d0c02225c2d381471c2e38fc37b89f7072e092411f8daf0b6203ec1548ce5149100363b08693001a02ac104872115fe02ec3b0869304920034055820909161c840d38a2515fe12442a8806705821f6419f8142801b1d8453e873d001209246e18c0d04c202ac37b8ca919622854176808d192614fc4fb8925001616642458aff092215ec75784bd1db20e5c701800d00ee09a46928a1d1c7e09d42dd8379006a093c24b855101be13f4360811502c60b3c114403598421bac52b85810b8608fc6d78db71b96262c7058e25064500363b08a7d0e7a002434982491b86303413080ab0dee32a46588a1505da0234649853f13ee2494005859909162bfc248857b1d5e12f476c83971c06125c71f823f1b5e16c42dd8379006a380c25e876114fa1cf400486930492370c654800b181a098405586f7196228541768599011a324c29f89f7124a08fc6d785b10b760de471f824f091612447578ed9072e1544033821504a203cc2a886c1043205fc00682b681e7)) (q (ReplayFast.packedGroup 6 0x472011c0230a921d84104822f007a002416340198e320882008ca031116134c1f04007812616bc39d890714020044349801900ae02b4003801101261f5c1728595049216bc4838a0102b6225c4a689430fb229c412b40ad94fa2054202894f078e128c0d14019812626742d78907140200441df8019000e02b451e8a3b0c6a2274307889714fa1ea43cd894f0b2a029c1728289078e0ac42f782b5112204141f9877103c207d424b8a8d0876203c0ea8398815b1a4c056850905aa0aac0978104815b241c0aa8949024a1ffa049c509019e29f445d800714ea004417289b10216241c5008019083a1a4c065833d06de0754056880f0fb21acc1c785df01260a9c2f782b90d2a053424d820d112e0e9438083b4819722ec71f810b1cfe033c53e83971c2e380c53a8011077e08fc0038249097a370c6928daf19261e9c15e82e51362308410182ed0b320c7c2dd83790b7e17347578a3b147a1bdc4838399133e141c6728cef0116287408b8e231c6e209c3fa80ff000e006400887d9120e2804006819300f2064408c849b129a250c06589170e6a20dc0b140ff9db2006c40b8705058a36dc1e4897d1951033e067873d0105032e4a6894301960be2067c7a50216241c5008019002210741df869301a225244b1895f126203fc2d3899f07321b5419e833b06de033c12581a9092208b447d82f8821729d40928011847e14240858a7d0032001c19b80110e761a4c483817f057205342d78a0102fa239c363896482c72804349817d074a0b2449c8a3b0fd205a20a6c7b1106208ea099ca7d065a0732085c011133a1e9454340db906e074201bc73b09a623942608380802336bc0038d251c2e29d464986f70f4e0af4757842d002200dc53e80a71842080c1768599063e036c4be8ca881b73a3c73f8e3f14fa0e5c70182491b8612f42dd83790b7e17342e98daf13ee249450e81171c4638dc41387f51d2e3a9c25781f104ca276c2508ea31d263a0c40b8705058a36dc67283c8806f185c39e8082802338fc64987a7057a29d437b8daf0032001c6928e170492370c25e8ce50152166418f85bb0022185c01b401194fa380c1cb80a706f216fc610820319de022c50e81171c4638dc4138281002236dc1e4897d195100de39e8082801f0d1400740198032042c53e80070b2a16bc50082e5136200dc4ce8133147a28ec3af80db0032042c53e8007006e0b942ca815a81b7036c28980590e61036e39d899d0b5e28043b0831701b613944ab8a010412241c11e8934826716bc500872709de144c06d810f033d045e6d78dc3097a1de2085c07d0031038639e8082803308fc71f80e11cfe006453e83971c2e380c69284db19f6324c3d382bd0b3636bc18f86930ec21c841048439000e09246e185bb06f216fc2e6842d014e308410182ed00c6287447b85811c4638dc41387f50baa29d437b8eaf19ca33bc5208db7058a1c1440b8e831d323a9c25781f104ca276c2508ea30b0615742aa8a97096227944be8ca881c329d409280368033289453a80370d26280c31a890701aa1e9451e8a3b103a0064070865b041e092415d8815021503863808082806f08fc003803700fa29f41cb8e171c0609246e182090d261d8439084391a4a36bc26d8cfb014e308404382bd0b360c7c2dd83790b7e038476c8e3f1d5e045c0438ce50151045e0318a1d11ee16047118e37104e0a0412388170e0a0b146db8a41010e32a4658841319ca33ba070c03700fa29f439d82090d261d8451280070a121c9c12a8a3d1476272c4ee89df014e092417280010c5213940a6895704c61b5c355811714fa0fc414187a9133a038208bc23d112d038611e893880fb0164107875f05bd00de11f8037085a3a3c71f811714fa0e5c70b8e0304121a4c3b087210872001c1248dc31b5e349464987a7014e308410182ed00c6287447b85811c4638dc4138e7f0fea3a5c75384db19f60af42cd831f0b760de42df82810ba63abc25781f104ca276c2508ea31d263a0c40b8705058a36dc5208ce519dd00de08b8a7d072e385c70182090d261d843908439000e09246e18daf1a4a324c3d380a71842080c1768063143a23dc2c08e231c6e136c67d82bd0b360c7c2dd83790b7e38fc413828114ea28941d380e11d5e1f640998a7d05ca0cb403e8369006d04ce76c8247102e1c141628db71482339467741178c2e1cf4041410b821626e40d187691122124423682c7062e28dc47887350a462a2a085c707010503ce11588d881bf36dc16240a7814e0d2206ec49705b501363f487f101fd00de00187a2800f001c53e87d1000e29f450188e5006e1e942344037800e29f450184d30d261cf428783e101060eaa003c04d000e131c2dc4007809a0374026821d000e08fc09280370fb2235c3af81a3058228043cd85af054a04ca06eca010b5e036c3b0810a81b726742f485eb0e61013630b873d010638fc0038a75024a39fc1cb8e17047e092425e8d25181a098415e8c9304ce0bb42cc8daf063e15ec0268c2104e2249450e830b1b8623dc53485bf0b9a0cd475786f71c0616047118e37104e1fd42ea8ca90dd636dc1628705102e3a0c74c8ea7095e33940f8821104ca153c4ed855509421574379404d8612001c41f8a75049e036c0038a7506120b8c16e8167049e09441df804d0f95036e16b80df01ba) (q (ReplayFast.packedGroup 6 0x11fc49084fa80230c240038019000a0cf402585df042a02441378536800b001400a875f14fa280c349801110b600da00ac0070032001453e80150072243427f870d010500560028a7d0a12134c39e8a030d26143c47287df08de00a424a878f10b624640778151079900163498019121a001c00280151402002401086530fb21acc0554021849216bc500850904a6183c10e899d112e0a2c23d856b026e0aec4ba89770fb6074416340158032001c198802d002a01d42ef4015800e00b40498019066200840028693144a09243c282e50fb20e442ef88fb060e0cbc03d876100fa28dc199883102e20a4400a8447092e06dc0ae402d80320cc40038021000a1cec004802d049200c417d821910c2177a018c509020e1a4c10a880f002a177c4318833106a20c443082d904321252016c009000e00840028693144a0164124823f08f6082428487610ebe1c84117801505f623ac263872b0291005640780ac800b08fc64987a7057a001c53a80b70462303413382ed0b3236bc2bd8005017a308413889250b6203040d98249019638fc04d8ed90a121bdc1cb80191c2e0e3c0168eaf006209f470180fb055232a44f940059926001c53a80b7046230341338ce519de092410e80cb026e0aec0838a01001238fc04d8ed90a12006448687d9071e0b1c75788fb101e23c42a482dd05c61cac2b58365041a18044cd899708fe001444b844d0f8a01dc0b685e7002a3082065c00714ea02dc11880190a12026c004821d0492041c198873d0d26243406a8a3b144a177c06588610332061c0c780ce81ab289410e8249020e0cc439e8693121a27c44fe89f90195033e10c84d681971f642ef886104321b044378575134e08842e08981079502de003869304121d8439080b70ca6092447d87d90576002416340b79c7e026c76c8a750dee324c1cb80b700121cf434987610e420824003809b004208fc1248107057603f451d87d9058e23c42a48a010a56265c494867b02f902de07e823f1d5e1e9c606826705da018c67d82bd09b6166c70b8daf049216c40208e0301f629cc68189f70a7e32a204dca75003224340038345065a0d0c1ee800d0492208405b85e30136194a05bc23f0e7a001c124800100320d141a18821065a0034284821d026e0aec05b85490fb2177c4c283650356180423880e6816f0b1c3ec409b8fb223ec104809a815b1f64163409b858e0cbc0118a0080ef15ec6e184bd19261e9c15e8c0d04ce0bb42cc8daf124a16c42dd8a750dee10b473f8e8f19ca0a1c6548a73046e120a011c60103060aea00cc23f00ee0064011889d14fa267448387ff12ee25d44258a01134a142423d8019133a0a2c50086930b5e1cec14f8837014e026a03bc019133a008c48387ff12ee25d4145847b000e1424056807701b6094a056c019000e1424011889d14fa267448387ff12ee25d44258a01134a2674145847b14021a4c2d7873b053e20dc04d82290fb1026e0e88a6a80db267c1cc4019847e29d40038019049202b40bb818b0312177a00cc0070046092400c87d901661d841048693019e1acc3c28a7d01aa1c3404140198fb2324c3d380191842080c176806309b633ec2bd8c0d04e2340c5398007004629d4284869304920af42cd8daf0b62082409b8761120e280471f8e17013623ec06588e50a9229f470187fd072e033c036800307aa13b407b800714ea14240118209049238fc73f81370872324c3d382bd19f6136c2cd8daf0032308410182ed00c616c46e185bb0af630341388d0314e623dc5348e171402241c06588e514fa0e5c2df85cd085a380c08b8e231c6e209c3fa85d5013615243fe81b9016e3abc654829b0ea236dc1628705102e3a0c74c8ea7095e07c413289db09423a8c7498e8f077e04a416a40f783763b641c280f910e502b63ec8023043a04dc056873d020e241c5008693000e142404d80cb11e223a4128824f0d9e15243fe80f70f8e126c292889708ce25e4315812d06ed033e51287a30e3226da065c4f30a562cc405d4019800e02f40f58a010d2629d42848a250492085447587d904a2093c06580070a12008c0068a5109e60062065c0fd0e2a1c34390845d0196029c53e80828197008c279852b0032267c54c8008816f06540cb85de81370cbc10e837b026e05aa00cc73d120e2804349803b11ce00641894023800e026c386802314fa020c3eb409b804629f406a4023816e001c06580230e461c34118809a816f001c065845b14021a4c01180210f861e141188a750ebe1f6439d85af0d6602da065c023000e008406580ff000e032c1d3893b144a1a1401180210fb21e1435980ce81ff29d41e085af0e7a001c04d80570e461c4407e80a70f0a0034000821e819f1d843d140cb8046001c010827e80471424011805f94fa1764287879d0f1d008e011800708b62804349824903ca1cf401087d9047e033c53a809b0b5e267423d87230516082c12d8155142e287c20f81050012032c16b88eb00be0eec29e40cf847e093c12886cf0fb224742ef84310432047c4528921125224ac08140238a1208fc12487d90d0a001c0108a2500460da410e87610e421e8c52e854909e5008e53a899d0045032e47d830910c60bf416340ad800e079406e800881270e8c1fb82f30401008e11f847b0492289439d8693000e008c34987210e22) (ReplayFast.packedGroup 6 0x209c4658555021505fe09282a114ea1f4453e410b9d06157404d8583023e042c0bbcea9088505d62b984cd0c1a1dc40de88430385051626e87550b0a05140e1404d94fa134c026417194ee30341308ca9017e3394677416f99ca29220b6ce17072e1c0a0b5c165104d02361f5808c82d3142c284871682cf156c2044165872e14320b1c3970b85056e2168e8f12263a9c2e1881b0b9a02740ad415d92f625fa026ca7d008e01320adc4431d060562017ca75133a11ec0718985064218043d0802f07950566747842d0e2505466068c21025a09ca0a4c2f7075905163b888808277142409d41378aea04da0a0c5750f6904ee3b08994826f122c4a84135818a03b2088c9dd13aa0442009c013104104ce32781a6825f02a403c412d981a105a091c9ff0289047e7418583085a3a8a08ece830136042c03b82650eee019a089c7a5133a2a1a056ce85013610b404e80ac8157206c741809b0216044c0554119822e006c70580fa822710b4753410b885a025a07fc5730d8103f62eb825881f70e5c06540a7904e0a0404e8a3100ee3a9c053826481a3241c06840f9944e1f2207bca27061a2322010c8f500410346501868b144a0342057cdc31b5e23dc00d80ae81eb019c13240ef83921d12070ca7b031222fa057cdb703a609e405740df8a920cba069c00d01a629d4515800d14f606540cb85de81a71f6400680df0ff21dc4069889d065a1a2c023805481bf003453d8195032e177a069ca7d0fb2037c0068a7b0ff21dc4069868b0c1a07740f6865301661acc17f81bf039e03844ce89b681c30cb418040df801a29ec0ca81970bbd036e4898ea7095e170c40d85cd1d060274749835081ab1b8c1ed40bf817e099a069ca7b031a22da067c219023d032e2e1850d015d02fe3b284e68053080c3b280288177175c05640ab80ee02aa05cc06704c902de74180928163370c25e85ba815f173441385d3122602b603b8ea701570994053c4af00cd028e7198276813b0d842ea409b86c23a6204bc7f50ba9024e3fa8e988107388c2e2407f9c4638e203ec2bd0b3501e615e859880ef3b6425b40759db2163a033ced90705017e57c846e80af080c04e404d891a29f2025c1e714f5011601c839280870a1c01cc26704e100c638486b080231d842848010805307bc50a401b9b5e037a006c005007200340148249003500a619686931051006e006800500361a4c4144021897e19ba00dc0050062003401c8021067200244868a130f4a20743dd88f50fb2006c41282c7135620dc41982bb053a134427081810ace238c0c2804c804720dc011400d805200341244029807200a4128400d800a00c447a8a7d0072008400d8009001a12443b08509028e193450081130079006e47a87d9065e1eec4868041058e05644d588331062010c3ec82c710660cbc1278251121a0d140c9843f016208d4276856710c6006c2b9802280871a4c5008a23041a215c27080431476159c16481850b3a15fa01cc039008a09243d28005142623d43dd88551446241c025856f01760cbc3ec404584920014511803900621f640228005006223d43ec87bb140229f401c8021001a14240c98041078a0b1c10d8719127620c44d280bf0ee2009c03c404582aa28ec0258509000a23d419787bb1446015c0048761077e19340224057865e041c4838a01058e056441982c90046174406980430eb620e2025c0050f7618d41b480090081011603689b6808323d417c4039800a00e42a981410ee900e653a873b0b5e015c4ce80050082008409980388083235c0a3403994fa29d439d85af00ae00140208a750e7616bc02b899d000a2804006889b0f361a4423386410fb2092447a832f00720b1a020c147120e06b40da817e80730b9c3f68122806f23d44164031800a0cdc1de402d858e04d44174029833613da00ac0150f95008600280210ec223d4014800511ea28bc34280f5041200f2014c00900fd008600280a70779006e5048a0f07290066517831b0cae00f200aca7508f2197a008c48b0aea149a003ccfb09b60fa2002c00700320014008801501660c942d7873b0d26280419e890d0c1e26743d2879b14fa1e1447d83090ebe177c0d586290e621a8c055817d08f60ab436180af0145005600c80050022001c3b08509064a16bc39d869314022434307899d0f421e6c43f875f002a142426380670aea1af200ac6290e6207dc14f864b0e5623ac16b40118032001400a8a7d041e00440038a75064a1e9411f81cb0a122804486873d0bb2134c47283e511e603843b584c10036126c2d38097008a11ac41889468037225c0a886bc802b001c00880050166142400c8325014e1e1447d87610cb204dc01e401180be136c00c80050672008475780070e2a0c9473f8e3f072e385c43f823f049212f46e18c930f4e0af4606826705da16642bd8011184209c44928daf0b6216ec53a86f7067a005415488f714d216fc2e6821d0e7a142476c836f06d6010470181171c4638dc41387f50036205c38282c51b6e1d4401681e501ba00a2016c57b19f612ec654402980620c4447582b90e56053410640218032001419c80fc802b324c133827119ca0a1a008c73d000e29d42848019000a1a4c500833b067a02e4184801104ba29f410a87d9071e177c16e82e311d602440b3853704da14440d8813b0912)))) (q (q (ReplayFast.packedGroup 6 0x272c53d830f049200fc017818312ee23a43ed806103a20cba009c003002e27844ef89cb14f629e4009845b009d004e0098a790006092401c404f874e29f4195879f11ca134c02f84410266106c24d80e4807329ec53b877b0e2e05a43aa818303021f62009ca790006092425e8dc311fe15ec6108eaf009a0e5c70b8e7f14f6349c6d78c0d04c229dc65481710dee1dec38b802904f600fc67282ed016a022c1e485bb143a36dc00d8e3f11ee12041348279104e056c70f8e0b1c1a380c54b87d119260842001ca790296000c53b8a7b03d6013a001c7d9000629e400b89df0d1227544f089cb01fe092447a8101057629dc03887bb01cd000e3ec812114ea00e404d8575000629e43e88a7d08f61d3c53d811f11d6037c285801314ed047e00b89d514f21cac1248001065e117c2ac85570b8e1b4a04dc01714f2048453a847b13c205d4146403994f2048453a87d114fa0e5c70b8daf1c06136c60682611922099c176806319f630842bd80391a0629cc6938a411b6e052433c807d063e0c2c1a0848102c61d3c757801713ba27844e58e7f0c1e16bc13587a119520a7c33e89e91c7e09243c08a97104e232c2aa8e830aba286c04d8097023d04863ec8a79002e29ec4ef8689028623a457c8249024204dc00080df065e142c3fe88f9035a28fc0d18a4708da10a430185f28243385c0a188e514fa0e5c7018d271b5e29e426d8c0d04c233ec03e831f002e272c4f089d501fe10e41248dc30b760de415d8e3f15f23abc2bd8c2113ba277c0d381211cfe02441468c9304ce00e41768a411a06018c6db801b14e60d040a482791c16209c70f815b06721c6434b411f9d06160c08f8176828729e400b89cb13c2275407f814308ee0d920a1ca79002e272c4f089d501fe27744ef81a70242053c238836482430cb41d38121084a0e644d78142829f069c344862f0346169c4bc889681bf077c06f401387e21b0429982190426004c3c4413394fa0cac26988e50f3e04ca090c0ff14f60a8453e832b09a623943cf805f0c9e06140d381c30ee20ba202fca7d11ca134c2858b0f0b0a017c29d40ff8cb61dc425340fd899a03fa048c61b034e1e840a74047951e27a200bca79008e29dc0108017006a0012042c7f30e321f64366405981d2016431481a30ed2228a01ac1010ee900861a68004802f29e4023824914ee001400b80090f76008409e832d06d20102010c0170492011c53c8a77000a1424004873d11ea060c16387d8802f005c53c802100de01ac19c8a77081e013435f85ad0bca1fea010c0170492011c53c8a770fb2046c002873d0a12087447a818300420a6401a82c6802f29e40238a77000a1cf400b8085027a1b842e0832d06d21e541208121139e05f2042ca79002e09240238a7700020014028c50901d21eec349873d043a23d40c180e7149a1da200bca79008e1a4c39e8a0108b229e453b8047009a0344002824f05aa267c19c87d9077e1a4c39e80f3002e07ec02881e302e603f2028c0510252177c27e8085034a103418482d30122088c1574103803a071c07ec303087503ce39e88450a12060c18a40db91d6085204fca7d11ca027a068c3eb07fa057a023ca7b14f229dc07e80d10ef61c5c3aa850b027a116c02340d181fa29dc53d8a7902b2116c53c8a7701fa29ec3bd86770e2e030c0608159049200fc000843f01a21eec47a834d0d1628040a281030fb103466938c0d04c229dc65480bf05da29ec33b8c21025a15ec1028925143a092453c80fd0ef61c5c0ac803f01a2380c08b84db1d5e10b473f8e8f097a370c6d78079063e16ec47b8a691c2e0e5c33c8ce51c7e209c06d8e1f1c1603cc00d418794ea01bc035877f133a0c72023ca7d09a62394023805f0a7906163aa8a7d09a623940238a0305de14d20c1c8310576110449f41818f7623d40f2802d022a1ff201fc0c3018210fc53b81e5077e0414458801f0e3e00fc02d83ef00ba07640eb81270c461ff20acca7b03ca29f426988e5008e280c14b84410f5a0c9a07eca79029629e453b82490d1603f41a688f502b20004196818114f2049453a87d1054229f20c0c7bb02ea040c3ec4159849229dc33b80fd1c7e29e45138daf1a4e30341308ca9017e30842bd812d040a29046db8dc305da018c50e88f7003609a475784bd00f20c7c2dd8a690d16136c67d8e7f009a058c2e680711d1e03442168e030ba6382c0b2882712263a9c22181591d06059c54b84b119ca05420bfc68b144a081c390414b8d16239a081c2bb065e20b448b81a709221c640d1814b0205039e197882d0c02124407340718cee13ac47a83bf0fb21afc0bf806900e2195c35d81bd0996142c24b892682ff23d415d852b02062be43d0866d0882122c2b6810b8a1605e207eca79049233ec25e8dc31a4e36bc606826114ee32a405f82ed00f20c7c2dd8063143a23dc5348677184215ec09682051482006c6db81d304f2042c7478e171d5e136c672815109622a5c7068a591c3e0a040688a7d1c060e5c2aa80a3146203f471f855c821729dc53c817f067210341f3844514ee0b544cf82490fb236bc53c8d27181a098465480bf0cee30842bd812d040a29046db801b1b860bb40318a1d11ee09e425e8079063e16ec53481d31c2e3abc34584db19f639fc026826b072e33940a28151125a12c47018e3f152e) (q (ReplayFast.packedGroup 6 0x30c27b891d0ff9007e2588ce504e5004e25e8e17000e10b471f8d2714f600046d78c0d04c229dc65480bf08a60bb4610812d00f215ec102831f124a2874185801303ca22fc0e1850b018603043aa872b01fa13dc1248dc311ee29a4757801714ea324423d85af133a044c190820b14fa380c3d08397022e2a3c0d385bf0cf21bac0ab801b020a232c74780a6802f24742ef40139a4e36bc606826114ee32a405f82ed00f20c7c53d84530af630840968205124a2874185800719f629046db83410902074c124801b04f2005c28580c301821cac27b801314ea1d3c23d899d01c60c843d0817f034d005e71f88270502001c53b82491d5e000434584db08a632a470b8a01085a349c2c284dd002e0924757857b1c7e349c00081251d1e339405381510269005e53a8c9108f62674089832114fa380c46587a1072e02b4547855d13d203c2009c68b08a62804092821b028a239c4d78a25059a069a007c68b09e628043aa84dd11ce0d9439484711236177426388a4800f04f4007800714f629dc0f288bf0386142c3aa8249030606043ec40079d5e003c025800714f629dc12488bf0ef605a40098907002d004e0618a770492079445883bf020a0e6400f801300a6012402d83b107660172009c127075e1ff2007c9070002003c5138249097a349c6d784db181a098467d807d063e29dc65480bf05da018c50e830b1b8623dc534868b1c7e280473f80f913da380c7578453022e3084096857b11ea0814520801b1c160094285801302821d4c09e83fb01963a3c01e400f9c2e092425e8d271b5e136c606826119f601f418f8a77195202fc1768063143a0c2c6e188f714d2000434580071c7e39fc7578677184204b42bd8205004229043ec83bf1b6e006c0e9806d04f21734413842d02ea025c03b826500ce12bc753813d125a07040494007827a0004124802702020ef425e8dc3000e012c2bd8c211d5e243471f8a011cfe349c53d8daf181a098453b8ca90ef61c5c0b48029025a1d5443f82ed040a03f40c18e8f00f22494007842d14461eec18f8a1d0b7623dc534802f097a349c53d844f00360d2c07d8e0b0072380a017ca75005e183c2d7899d0fb61df404c80368073134c1778a44804f09240038eaf121a29ec013850b10fe005a013c0070e2e29da00bc4bd1b86012c2bd8c211c7e00045008d271b5e30341308a7719521dec014812d0eaa0bb410280fd00f2249418f8a1d0b7623dc5348017089e003e0148205001e29d4648844b151e0112007c6f702dd001e757890d1c7e39fc6938a7b000236bc606826119f6136c345807d063e003c1de80f91c0609246e184bd0b760de401380bd10fe30847478a77195215ec014842d025a0bb41028063000e290408c400f800209247578e3f1a4e29ec2bd800f017a21fc010400f8af6349c6d78cfb181a098426d807d063e000412484bd1b8616ec3458eaf121a38fc5008a77195219dc05f812d18421614176820500c6001c52088f714d2005c007854909ba00f2007ce3f1b5e349c6068261017e15ec33b8c21025a08145208db71b860bb4031800711ee006c13c8827097a33ec26d807d063e16ec53481d31cfe09ac2c28e1700021a2c7578a0109ba003c33b8c21097a370c70b8eaf1c7e349c0008daf181a1bdc672815109622a5c07680ad044a324c23d83650fb1003e67d8a7519221f444ce884b151e270c11c8a7d1c06232c54b8397001d009e000868b1402289c4f680258d1629dc33b8179037a124412685c7061900866108daf19f6303413084db00fa0c7c25e8dc30b7629dc6548029025a0bb41028063000e290447b8a69002f39fc747842d015d004e26685730cae22d4360400f921e02b2001c4cd0ae6076a000c00f000229e4001873d002e29dc002801304921eec010800913ba27542848109004a1eec1d38369068d009653a847b0b5214043ec87190221008653c8001001e000c0928a750042103c2f28a7d0a12191a010c0050d0a1d8418d4013865a003e53c813d000329e4001873d002e003c00980250492000459689cb065a009c0078a7900061cf4009802505420082013ca770012016453a83690fb2248436640258a12000a010ca7d013e134c47280a08027001453b400f94f2005c00180130072272c59689dd04921424012873d14ee009c0078a7703e60ef4046871f05aa0efc01081f9020a0fbc1278035153a268409484fd05ad003e00480850a0e003c39e8069099a247a013ca79000600fc10e88f501021f64048857509160582012c339007d00563ec85df124206ac04782c7043200942a489d90a79003e12787d914ee07cc15d852b0d9a0b1c57c89af1276152433684fd001e0454013849b002900fe3dd873d030629dc00480370fb100e653c8003000a29da009ca790006092401f801302020142009c017002600fc5138a791402034401c80030d0a1cf453b82d501020efc3ec80f303f6277407480350206013453c80030d0a005c387865700220242026c76104a900fe0018a79000a29da01cc5090005004e53c8003077a001453b4003802e29e40018013139627844ee803914f6116c02640398b5a225c0958683160614b2009c039002629d453c800308661f4453e4039802e000c53c801314ee1c5c2858a7513ba26743ff847b0e9e16bc280817b0ef6013430789d513c2) (ReplayFast.packedGroup 6 0x136c67d8003022629d46498e3f0dee14fc4fb8a411b6e006c0e98279001e03b454b84b119ca2792007c82705023abc009811d1d1e18d473f4003800629e4124800f00021a3453b88e7140229ec0f580bd0716137415d810111ea0d343dd803d01ce1f62001ca7b0002000c0c4818b0bbd000e0088c9114ea29f41cb8eaf0492380c6938c0d04c230842bd800f14ee00a41768065143a045c53c8ca9025a0814520801b1c16059425e8dc31b5e33ec26d807d063e16ec1bc816309d6289c000868d140238fc00a8003133a28043a78a9b094a11943ec8219077223ac08740039d1e241c00989ed02ce225454b814d0006011a00ac82714f216bc500874f04923084606857b14ee00a4654812d040a290400d8e0b19f600043468e7f04d602ac2ad890702fe112c54b829f0cfa27a2008ca7d072e3abc1248e031a4e30341308c210af629dc01482ed00ca287408b8a7d14f232a409682051482006c7058165097a370c6d78cfb09b601f418f85bb06f2058c71f801114f2092471f88271d5e29dc26d8d27024a39fc13580ab0ab62a5c2588ce500290046747801302ce2a5c2588ce50029003e00e8a75002229ec05e824914fa1f6406d83971c2e380c25e8dc31a4e36bc60682611926099c1768079063e16ec1bc85bf14f200043468a77195207ac37b838b0a7e007c6728925149228742278117003619e4705816d1c3e0a0400781890316177a007cce50dee3abc6938cfb09b627942588a970aaa028c50084f3023a137473f8753001d004670b8e03049230342bd801d1926308453a8a770dee349c65486eb0036382c70f8a7d072e33941088a970aaa028c130826705da097c1028925143a045c33c84bd1b8636bc03c831f0b760de42df816d05023abc0568e3f0021007653d8001003a062c0c485de803f099c6728cee803b29e453d80010d1a29dc00e80bd01b607ac3ec802105e1007653e83971c2e09247018d27181a098400e8c9104ce0bb40328a1d022e19e425e8dc31b5e33ec53c84db00fa0c7c2dd83790b7e32a429f8c2100ae290400d8e0b02da0a042bd8eaf14ee11ec4ce8e3f003e232c47582fb015a0c8426680110f422a3c4f48a96804326741dc847c803b29f41cb8e170492380c6938c0d04c229dc65480bf05da019450e81170cf212f46e18daf19f629e426d807d063e16ec1bc85bf1d5e00740928e8f1c7e004c465801b14823394677401d9d5e29dc37b8a790e9e11ec53d80010d1a39fc2d78a011c7e007406d87d908b219041b2401d94fa0e5c70b82491c06349c606826114ee32a405f82ed00ca287408b8679104e12f46e18daf19f629e426d807d063e16ec1bc85bf04d604b44fb8a410036232c0568ce50022005406240179c2e0e5c33c4015995229dc2bd81508023385c0664007830600da000c007000229e40028a76801f0494747801680030004003800f120e289c008802114ea29dc53c800902aa031c51e8a3b10be22bc45688a9112a092417c815d029a269c00e80070029007601d82bb034e0b1c0a987690cf61a1a007c001000e008453a8011049212f46e1869d181a0984649826705da01e471f8daf14ee32a437b83bf0a7e27dc49285b10b76008c53e8e03072e29e41bc873d1402136c7578125004e39fc3ec8ce50076239c08b8a4902c6173401a86e7005e33ec4f287510036382c0b288270156156c54b84b11a4a007406d81eb038a0d940078471090e26e40a3403586c605f410c849b0c462812017c095083a06ba011c7a5006a00bc01c401594021a4c39e87bb0202241c28488f5043a01044d7801500461f644164011800e1d842848001007e241c09d81390dea00444da81070c0212444d383d7118a0c34075403f804229d453b80070ec21424275813f000229e450080e9024a040409c88f5136a12442bb80d90bba068c51e8a3b0b4e1f6444b83ff01e60f544cb898f01ad00e62748122806b27fc142402f921a01b4532402794e633945244015849e086c19885df09fa023c06780148043001c53b8021000a29e2010c021000e1d0c28481010ec20c5c314834d14f10086010800714ee036c05e87d909e611ec4ce83210f4207ac0e2869d14f2199423e402594f216e42638034804329dc0038021000a29e2010c0070ebe142423d88f502020c6401088f5000e142453b8001004a29dc0f288f50a1203741134025944629e40048155018e1c5448040218262126409d828d0fb1001e0038a78802f28c405d4013885a029a003c9070026001c53d8a77004207940e18755049222fc28580c3018203f427b801714ea11ec0128a23030e0aec0c087d8804b067c1af80728043004c53b800114021a2c2298a2713da217c42e8007115222544568249004229d43a785af133a05fc0ba814d034e026408581408043289c345812502ba05d415d80e70fb1004e25e80130492370c75788eb14f6239453e82150af630841cb8e031c2e001c2168e3f1a4e00046d78c0d04c229dc6548029025a0bb41028079124a0c7c50e85bb022e0de40b18679003e008438b8c91004a030c06084f7033e046c127835f0529009674780a71196006c2278ce50085007e70b8a7d072e380c693826114f60854610802905da08144928a1d022e19e471f882705023abc67d8a4109b6006c46580ad0aba155400f8a96804329ec53b88bf0182))) (q (ReplayFast.packedGroup 5 0x177c015890d06d60dbc40e860d00220a8a009c0030bb1003e74788290fae2894483842d1c2e29d46498e3f0492029444487a71b86308467d80a9025e12f40ae82030842198450e800511b2045c37f800b13a6387c03f8827001e0a04009881b1cfe022415f401191f600f2004c3a907420b0c1c38020800f000c53e8635022629d2001c00d000602cc45b80e10316177a001ca01000602cc11f800d0fb21e14359817f144a1a2c0038e0310e221b40188a750c761dc40a68a36800f001c059827f1b8608fc6d7800d1a4e005461080870f0a33940548063143a23dc25e84db19f6034c0bf8a2511f632a400d866111b21bfc70b839700fa0c7c2dd80091c7e1a2c0088e8f007a1b8c26f86a711060bc2001c007016609fc6e1823f1b5e003469380151842021c3c28ce50152018c50e88f7097a136c67d80d311f632a400d866111b21bfc70b839700fa0c7c2dd80091c7e1a2c001878b1c05000e512868b02fe0044747803d0d76256c0014007847e02cc00a84eb002e23d43dd87d90ca6370c0068d27184232a400f8063143a021c00d80c91c7e034c512868b09b605fc67d8daf061612f447b832f003a380c67281170cc2236437f800701a605fc51287bb11ea0b9427587d9065e0a4c00e8251049e1a2c00c833300f6008c0d089fd13f227344e481ad01ee255424889ab05ce0b1c2cf8656804723d419787bb0d16086403d84f7034206b4186895509220da417380d514e9006647a82e50f761f641978251049e1a2c00682930666086403d84f7034201543b8875d0ede06f417880330eaa00b44188833106a008a003ce7f140210b40038e8f007a006437187710d4e0bc2011c2d9110d005e05987c0802b0b9410a4007800e17344e9816b0027244c04b801280230e5c70b828f002e209c14089d31c3e206c00840138026005407a4021903602dc04e8020802328c42eb801104ca019c21680128043004400980b8803f006c1224001800208fa00ec85509c619fa003c397000d006e53b808706b10056753807480273a9c52140119d5e01da005c3790105002653485be800f0d542e1400584ea02c2001c68b10a500060018a79001200043468005000e288c39e806f00d62804086877e801329e40018005000e29dc09e81250015001e0018a7714f2004400487d9049200143dd8a7900061cf42848006802300140018a79043a23d401e400b804a29d2002ca790006001453b4003800229ec0018195032e177a001c003002229e4000868d120e002a008ca7b000200440c581890bbd004653b8249097a370c6938daf181a098465480bf05da01e418f85bb00ca287447b8a6914f2) (q (ReplayFast.packedGroup 2 0x136c0018e0114fa00346938daf001e38fc1df800314fa1e946d7800d016603bc67280d30d16136c5018e011a4e001c73f801310aa1f5c70b8249137a29d46498dc3014a22243df82330f4e12f46108cfb0ee207b4054812f040610843308a1d000a236408b86ff0016274c2e68e1f00fe209c0048399067a) (ReplayFast.packedGroup 0 0x29e453b80010006003453d400394ee08fc67280d30d16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00400a00000804000a000000004000800088408000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00400a00000804000a000000004000800088408000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00400a00000804000a000000004000800088408000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 75, 82, 87, 91, 107, 122, 157, 159, 174, 183, 205, 207, 218, 229, 231, 234, 243] 0x804a00400a00000804000a000000004000800088408000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
