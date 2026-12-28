import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2781f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c434851) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbbd702de)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c69853)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd9dac248)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3346284d)) (.fork (leaf 0xda19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x15222414809)) (.fork (leaf 0x16a2b452825) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21d439855) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xda1ac3282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1de2bc5582f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619431843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x6704e)) (.fork (leaf 0x13e25c4781f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f2fc)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61b43584b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0x1ce1bc33827) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x15a29416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd259d338)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc3382f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a8a4)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b232463889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7)) (.fork (leaf 0x1b626c4581b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61d439833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbfd782ee)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21e434865) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2c4568a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0x2022043c841) (leaf 0x14267d284))) (.fork (.fork (leaf 0x107151) (leaf 0xdcdb224a)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xced96242)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a228448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x129822)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [69, 109, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d636c6584b)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc5382f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15626c45883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe35bf24e)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba36c6989b)) (.fork (leaf 0xde19c2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6d66234)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12b8a6)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x10d1c7)) (.fork (leaf 0x1021842f85d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdbdb024a)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba3344684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ea1d439865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b43284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1de2bc5382f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16224447889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f80e)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc558a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x139842))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb4d62234)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xee5d5254)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232462889)) (.fork (leaf 0xce19431823) (leaf 0x12e82c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x5a034)) (.fork (leaf 0x17e27c4d897) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61d439833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e80c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235462855)) (.fork (leaf 0x1d61b435863) (leaf 0x110619430))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b44682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14624c41803) (leaf 0x143856))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12689c)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ce1dc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd0d9a244)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b42682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a625449883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea5cd252)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da374688cd)) (.fork (leaf 0xda1a432825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14620c11803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x120810)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622bc4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe45c124e)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd7da8248)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb8d6a236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b22644b889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xf1ddc256)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae31c61847)) (.fork (leaf 0x1be17c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10a17b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12589a)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3746688d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d439855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x72064)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61cc31833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4581300)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023c4688b1)) (.fork (leaf 0x15226444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe05b9370)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x132834))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43b869) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x123816)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xed5d3254)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232462889)) (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x4e01c)) (.fork (leaf 0x14227c4d81f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b45282d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc34867) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x122814)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1942682d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x10f1f5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe95cb252)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a32c4684d)) (.fork (leaf 0xd219431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11620c05803)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc7d8830e)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61ac2582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1de2fc588af) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e638c59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689510))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe3dc024e)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635469893)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x124818)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be36c6589b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb7d68236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148860))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf0dda256)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19231c62889)) (.fork (leaf 0x1021842e851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x5)) (.fork (leaf 0x1b626c4981b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11d88a)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd219c32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdc5b124a)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcdd94242)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1b235c6a8d3)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [73, 109, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xc658523e)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13623445883) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x10e1d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb5d64234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeedd63aa)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d234464889)) (.fork (leaf 0xd619431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x5d03a)) (.fork (leaf 0x13e26c4781f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b23544a855)) (.fork (leaf 0xf61b43582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023c4778d1)) (.fork (leaf 0x18628c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466891)) (.fork (leaf 0x1ce1bc33863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1408d0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd1d9c244)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16626c49883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeb5cf252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da374668c5)) (.fork (leaf 0xea1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c71867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc9d8c240)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x128820)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba15426845)) (.fork (leaf 0x1762bc5588b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd8daa248)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x125643274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb9d6c236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x10ea1b)) (.fork (leaf 0x1b22e44c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10815d) (leaf 0x12c828)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b627c4d893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c434831) (leaf 0x126645274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbc5712e0)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x104a07) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12581a)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x19222424809)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1d439865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2bc5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe619431823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x6a054)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61b43582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c4768b1)) (.fork (leaf 0x19224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xe21bc2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb355f2bc)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xecdd2254)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d232463889)) (.fork (leaf 0xd619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x87)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc05792f0)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2c45682d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb2362)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x104139) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xcf597242)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1a22c448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1298a2)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19a32c6288d)) (.fork (leaf 0xe61ac31823) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc758730c)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2c45788f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e638c69873)) (.fork (leaf 0x19626c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd65a5348)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11b806)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf05d9256)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1101c7)) (.fork (leaf 0x1021842e859) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1d439833) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21c434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10e1ed)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcd593242)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224447889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe75c738c)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f891) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x11f88e)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021e434859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd4da2246)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb5563234)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee5d53a8)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x5b036)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11e88c)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61b43584b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4778ed)) (.fork (leaf 0x18624c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xdedb624c)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233464851)) (.fork (leaf 0x1ce1a433847) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac718cb)) (.fork (leaf 0xee1cc33837) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd159b244)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc35867) (leaf 0x138840))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13625c49883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeadce252)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0xea1a432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x18620c21803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x120890)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1de2c45782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe45c1380)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb956b236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf25dd256)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x10aa13) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc3a873) (leaf 0x13b846))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e635c69853)) (.fork (leaf 0xe21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021f43d85d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdb5af24a)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3746684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ce38c63867)) (.fork (leaf 0xea1cc32855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10d18f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d636c668cb)) (.fork (leaf 0xd619c31843) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x79072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4d82302)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61bc3582b) (leaf 0x13583a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19226444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe0dba24c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e43b839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x123896)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4561234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xeddd4254)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232462889)) (.fork (leaf 0xce19431843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x5602c)) (.fork (leaf 0x14227c4781f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61d439853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc157b2f4)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x110619268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f45682d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xdd5b3364)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x122894)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738e3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13625449883) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0xea1b434865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc8589310)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2c45782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b635469853)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62b45588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124898)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b634c6589b)) (.fork (leaf 0x108a0f) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb8569236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e47a8d9)) (.fork (leaf 0x110197) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf15db256)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1021842c851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x85)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61d439853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbf57723a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2b4558a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xdc5b1360)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de39c53867)) (.fork (leaf 0x1ea1d432855) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xce595242)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1c43684d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe7dc838e)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc6d8623e)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61ac2582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622bc5388f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae35469853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb6565234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12b826)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x6604c)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6b85f)) (.fork (leaf 0xee1cc29833) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10313d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023c4778b1)) (.fork (leaf 0x13224444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466851)) (.fork (leaf 0x1ce1dc37867) (leaf 0x106605262))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xda19416825)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd1d9c336)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb255d2b8)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12a824)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3346288d)) (.fork (leaf 0xd219422825) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21d439865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1ac3284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1288a0)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd95ab248)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c436851) (leaf 0x125643484))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba56d236)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x110a1f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10915d) (leaf 0x12c8a8)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18da15dc803117d0ade4638ac711890abe4e2898714090aa64e389cb079d0a96497893103590a6e21282998ab614c214bc917123628ca14ac55f13e6286a148c8cf052109b613688ab0523234c0d8428f864606aa043c0870e810a2e50d855b012608ca143c64f126218da142c6db155e1b52141c55b0aba1d9a140ca1b144e14c402f823284ff179450a80e104fb043408781ae84ef27444e3853884eb21a443681ac84e3286c11e8a65047109be04989e7143509b651188a7030a22aa135c395072606aa134c40510ce23fa133c37706fa06ba132cebb1d9507960f28cf484bf0794679425b83ca33c212cc1e519dd095e0f28cec81e703cc604425581e6301a125c0f3180908d60798c02846303cc60041c7838e2fea117c1c717f108b60e38bf68457071c5fa4229838e2fca0e4c1c917b9089e0e48bda844b07245ec422383922f5a110c1c917a908760ef8b7e8437077c5be421983be2dea10bc1df16f108160998b5c83af075c5a6420383ae2d2a0ecc1d9167d07860ec8b3c839b2cbc0f081cd164108060f08b1c83ff284c40341fd941e1fda0fdca130be9051e506814683f30be451241f78c921b620fac6df0c7e1a8a0f8c1b50bc221d42ef41e599d2000467541e397be19045f041dd8ede1dc43b98775036221744308a3283ab021403f41d3926624d40d641cf942e1a94351884b068a011450a41cb943e0d1c01f834e83932f440db8bd2838f2fbc5f8815f8caa057c50d41c59816303409ac66b142d03ce5fe81bb17fd039e0738ba88017002c5dc8ba9026a002c0e881df177203cc5b78b7f1722002c5dd8b99174504d65c18a5b170903ce5d48b6514a62d9a005c1e301e6077c5c081d116e607745b181d716a604d40e381c90396073c0e2800b1d923b1c571400b80162bc20e2c1c515fd073e0e98b088397073c58b41c983962c9a0e3c1c7166d04d60ea8b4481e7077c0e8813303ae07645ca8b9717062e145bf8b6f16e22d945af8b4d167e03cc0e681c9163e2c8458d8b0f026a2c32079cb2f01e62ca20f1cb99174d07860f08b0b03662c320f0c1c9161d077e5ba81b916ed074609981dd16c104ce0ef81e103a207340e48b3116662cac58f8b2116362c3c0998b0c83c307645a041df83ae2d3a0eec1dd03b207545a141dd83ae2d420eccb3900062cea0ebcb47036a2d220eac1c703a22cd20e3c1cb038e2c920e5c1cf03962c520e7c1d3039e2c1a0e9c1d303aa3b1c7628ae083ab002c57741d3838a2bf20e8c1c7039a2c8a0e3c1cb038e2c4a0e5c1cf03962c120e7c1cf03a23b147618ade83a3002c57641cf838a2bea0e6c1c703922c420e3c1cb038e2c0a0e5c1cb039a3b0c7608adc839b002c57541cb838a2be20e4c1c7160207240e58ebf1d7a2b620e5c00b15cd07260e28af4838f071c0e48ec11d7e2b6a0e4c00b15d1071e57b81c594222bca005ca0d15c900260048a9b0015070e0048a99001507060048a97001506fe0048a95001506f60048a8b0015001e0048a7b001500160028a43000d06ee0028a41000d06e60028a3f000d000e0028a3d000d00060008a3b000506de0008a39000506d60008a37000506ce0008a35000506c65098a0f145d06be5088a0d145906b65078a13145506ae5068a11145106a60058a0b0011069e500800a834b27e400541a393ee002a0ccc9a50015063e4d0800a831b2674005418b924e002a0c4c9250015061e40d8006830b205c00341839022001a0c0c80f000d05fe406800682fb1fa4001417b8fca000a0bcc7e3000505de3f0800282eb1f7c00141738fb2002a0b8c65f000d05be32e800682db196c003416b8cae001a0b4c6330005059e317800282cb17f400341638bf2001a0b0c5d3000d05162e880068287173c003413f8b9a001a09dc5c9000d04de2d98002826b16b400141338b56000a098c0070b520012097c0070b4e0012096c0070b460012095c0070b420012094c0070b3e0012093c0030b3a0002092c0030b360002091c0030b320002090c0030b2e000208fc0030b2a000208ec0030b26000208dc56f001104662b68008822f15ac004410b8a02002207ec4ff001103ee27e800881ef103c00440f186320012077c317000903b618a800481d70c4c00240e38622001206bc30f00090356186800481a70c2c00240d186120012061c307000903061718000817f0b7c00040bd85b6000205cc2d7000102b616a800081570b4c00040a9859a0022053c2cb00110296163800881470b1400440a182ee001204fc175000902760b98004813705c4002409982de001204bc16d0009023e0b58004810705a4002408182ca001203ec137000101ee09a800080f304cc00040778262000203ac0ad000901ce055800480df02a4002406d814e0012035c0a1000901a604f800480cf0274002406581360012031c07d0001018603d800080bf01e4000405d80ea0002024c06f0009010e0368004808301ac002403f80d2001201dc067000900e60328004806b018c002402f80c20012016c05d000900ae0178000805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x157e4548a2283f702540fd42e580020b922aec855143d152e4298a1e888b11145124549836e04e21e6c3cd14450f461e88a2287a70f4c51143d787ae288a2a2c1b500fd03860708a1481b3036450a40db81b6285206fc0df14290d1e1a38a1e8a8306cc0184345868a287a18dc005063514de2268a248887110c512444988922892223c4471449112e2258a2480e3000c0384533836e18da11bc237143508e611c8a1a85a3001c168423b8476286a1b5c36b14410d3e1a78a1e869b0d3450f43498692287a296c6a1142d14963518a168a471a7450b451f909a287a288c1c31409142e4288a1e86e70dcc510436986d22882283c9bd144d14160048a088a0726dc51345018e82286227fc9bf144d13f64dd8a2689f726e451344f98a66289a277c1b50bbd0896004858e8433285c334897f0d4101160228a1f0b7a285a0ecc22503b22f1c5df8bbd022a28520ecc219142a2e645ce81d909d72e0c05b8b8489cb36b41ea8dae89c71e6c55c879e89bf0c9c19481aa89bb23e456488fe89b730fc3738c4086a712fc1fc899506a5107e20f81aa860700242be858e850b012401a830283ef1b7c0fb416b850a05ac37181b089b326544b88acb12d511f623e8b2c865b0cb474744d7865a3a3210cc2191765115e22b8b58889f113c5b444d5931a25c2269c84f143d133e73484f31cd5133627784df14610dfe6ad837f1ab9132e64887771925131e50c87710c7e1d22262cdad11aa36ba261c7cb123e189408044c1906223ea25acccf0f963332256cc9f194232446498c8514f231f2255c76114350d2e1a58a1e89531f1c3cc44a18c121e6224cc7a90f3512560ae846a8927287c1a78491948e0d2a246c2f71445122e0ad87c1143512264e289c31465121e51289c71396288c17b8444890b23444668a32853321ac4378299144d120e2f28481942a038452380dc88ff289417b854708890f86415836f8b72213210dc66f0cee06b210ac215042606aa102c6530da1077e1f088d5144507461b78a2083931a1c34481ac838f289420d84bf088904ce0d985b481e71a0c33d81ac81cf21d443881ac81cb356c1c68d5c818b23f456788f8801711fc24080f3038e075c5f681c904360814005813303a2077c5e68bbd179e2e0c5cc80e517062ef45aa80c5142903965ae8b7101ce2e0c5de80e516c9039e5bf8b6d16fa2e4c5d180e7176908161028b8d17322e8210dcb9904362e8c5db800b179d12060e28c1688ff30a460c4227838a30520ebc22708fe08645db81d704362e9223fcbcb04322ec45d48bc9177e29745de421983ae2e645d041d9839a2e220ebc1cd040a2e3a0e6c21908fe12040eb81d908fa0732240c45716b511fe2278b6a88fb2ca402d8b2a88f7336c0038cdc88f334540028d1688cb348c4188d2488bb37a448f8de6886f289472f83f91cc10cb6512832d1d1610dc744432d865a289a22cceab03863ab210eceb300123ad210dc2051726087422781d116dd081610d845908ae081222cc44f16d9115e5aa8a1916ae0b5450a4455944234241828d0688a308cc50d444f96ca02545b342e39436194c3e082e2887f1d1c50c443d82c206c20b5c6d102d61b5221dcc9119261e0c50c44378a922892218c537144d0b7e5108267035e013c16f4411944e278c49489b6881f1a7c50b40ef943e0d3c0e58a25089a1114077809b035d103625d84c31461102e0ad8232881311d423b81ae880f10cc21881aa87ff216c43281b087fb099c1a443fb8a8e106c29e42fb8a9e0bec22343f989ae260450f405b80b62882127cc91049e324a1f5c7010dfe28ca170c88b05c10f8e33687250f350f6e41181ac87b3222441188fa865b3a24745832d1392288a1eac8e511be06c21e5c825126625b2019c03314290f16496892b03590db61b68a208787311462d43bd8fe222b21ddc63d14310ee64578a2282fb10540be43b791922a9446343b3856a04221d8ce73037e39d21d5c2bd02110ea60d887f3115d0e6e5288102872f35fc6ca43919bea06f46fb43659d2a0d921c7c2b502050e16544853887031dac50d4371883614ca1b3ca2109da0db2191c3231d3d0d961918e9c867f0cfc511435d838228ca1abc6630c9e0b2a0bec5470a75059e0be816686ab0bec512416d942e1a7c0b6869c86a719cc4b843439442139c1b7431593e20c5219fc3d315020f5219ec6e10dca28ca19bc1bf066d0ce671e84791c7d0cde25c847109b61412199ca170d661afc34f432d9d12153c74543239d32070474d4319904622243f687ea862f1c9c39281ac862b194c3b04311910a0c420b2c16503610c4e33489748623220c0d6430f942e1a74559869a859b0b3450d416782ce06b2186c9d913c228ca185c4491502112a184c8c715a62302183cc91048a324a181c15d09d2076a17cc6730f4109b61368a2285d31c7c3d042e78f8e1e72171ca1b0e3e27943b042e1911206b216fca2105b62a0c1b642dd904e25ba16dc3711441025604a85f314350b3638f82cc85b314d451342d786420c740d542d58116179451142d3944a1114226809b08ea06ba147c325051d021e0428087138e288a167ca170b761b8c3524183917e060c46242cd9436279c3b042cb836e1c5c31e86368593057423142c7944e1c5c162c9c7137108f650d815104790b0637c86ff05210afe0db863d0cde) (ReplayFast.packedGroup 6 0x195e33186670359195650f85bb12fe192e2698ac50a1519262f084ee8bc7178c45844e188e2138423546458ee617a42b746378b76134c0b0840e8753286c32387710b09050e28f81430ab909b6511826d0522178c1d446358bda13ba2a7c669142d063e4e8854f144506360c6818f12dd18ce3d486318cca1e8a20fc547083d18be3cc8ab50f3d18b633e8679035918ae338866d035904ce2dc81328833106420b81aa885f24dc2178a268c5305642a44627869229fc1a646238f5219cc3d1462187022ac42b7461f8a9e151c27e40418076010406f461d840e04e230dc4131449022e0458a14883f153c27d441d883a107a0bec17d144d18663cd87a304161f0c50d46178422083c0d5461585de0b92216c42d085606aa2a7c54f1449184601b819b0a81183630084ee87eb0fd448a8a228bff20bc47c43f18bfe24341f88a228bff244450f41f983f21fd450f45fd8cca1ea43d042af8cfa183c3cc41c3921e070c3d982ae8bf728540708a4f01b517e60ad84628bef022406e45a99c82115a2d3ce191c65169670c8e2c84b738246ee825a8b4736cc6e345a19b12368a2cfcd891b3916766b08d76842f085c6a5459b9a6e352a23dcd371aa1119623d84648b33325c6564597992e32ca2cac4591901164e6358c808b2331ac64342318462316a0e2c1c5186d12d660f8c3688f30714618445d983e30c222ac4551c8616a4715445588aa16a4717445588ba11542d38e0a88bb117470d445588aa096c2d28dde88ab11542d18dc888ab11542d08db488ab095c2cf8d9e84af095c2ce8d8a84af08b42cd8d78845b08b425a8d62845b085c23c8d4c842f115410b822d04ae33fa22ac4551a71085e2c782170b3233122c7c5830b2e32ba2c1c4f70b2a326227bc4590b26320a22cc4590b2231b222cc2310b1e3172118c2290462311a114c1c5045230ca0eac1b5002609ac0ea41c584420714610419d832e067424c8a168063003c00681b300aa0b5c01844378f66070c4898987139e28121d8c9ff1015094e4ff85f6829313dc0a442018b06094a0e6c1cd175a080422c8bc4844307341108437175d0cb61d8832c8b5f16bc19645b3876216ca2fac5af0b6517ce71d8e4e8bd738e472745e59c7639322efce391c9917767088e268bb7384471245d99ba6113a2ebcdab1b8117566d48dc08ba736ac6df45d19b5236fa2e7cd7f1b2d17366ab8d6c8b9735646b645c99ab235ba2e3c2591a85079665c81e48b8b32ec0f245bf991e328a2decc8d194516de6478ca484ab318c63b400b8016314a0e6c255039a2e2a12acb87173d0876751821c845f3a8410e42279d463a9a101cea11d4d075e0eb8c3a8017075c0058c3c83b3080c61141d78b6e089c12a822f03b2075c5f545b78406309a2dac20318490876752821c86473a5c191432d9d0e0cb22d9ce850659135e74184d68b633a0426b43b19cba0ec22d7ce5b076111f672c847c8b5b395c23e44579caa115a2d5ce5308ad16a670b845d8b4e381a227cde5089d097e6f1825e872337841c8845d1bdd0e461c88dfc8b4f16942d38ddb08ba37aa2d3c3911bf116966e285a39b6216866cd859f9b0e16766ba859b9abe12d66a4847988aa34d212ccd0504b1092e681824a846b340411a446599fa08b222ac25708ca11e467d84551a1511e623c8d1888cb119469341e599960792115ccc90455088e663822288f7330c10b42578b32095c23d8cc1096a334223dc47b19bd16666558597992a165663f859398d2164662c858f988608c66178229838a3072110cbc30401071622c81c5046208a45f18bc1044107160e28c0e88b32eac21bcb871735078658d81e084cb2c640f0421d84ca087422c8eb0843b087475c426584ca10dc22c8eae886f087475b43b1876239c421b8e6687630ec473d447d88fa39bc21b8e6488fb0ec473c445788ae39b421b8e6288af0ec473b444f889e11746f9444f8722380212fc25f08ba37c212fc3911bfd096e12d845d1bd9096e1c88dfa84b3096412d84551a25096e23c8d2084b31194697424b8496096422a8d1084b311e468f424b88ca34b211ac23504961154687424b88f2347211ac4651a5508b6116823508aa343211ac4791a3508b62328d2883cb079411684b519b108b623d8ce68457097c11584b519ad08ae23d8ce48447096c11184b519a9088e23d8ce2842f096410b84b519a5085e23d8ce08407080c12581d917ce08b2101c1c51825080610082350456088c5f24201838a30420f0c217089e115c10181e1040211f22c6c045142912866ec8dd70942375c1f88dd8894324345114405880a288209cc1b70326055c09c448d8f8e1282226ca251396271c246844c8b1725c42798a2080ff06d4058809300fd11860db819102b204e218cc0010631117e4f189e713d20b2450d41f583ea285a119ca1b08be11841194287836e0a1a14dc29b144d07c6305871103e100be020802f0211162647d8aa9120114ee50c874915421d1a29aca270a7629dc29a439b8736041a185c30b14490d5e4988356815f06e405745398a72289a298c531144d161e29d8a268b0b1da450d45818eca286a2bec745143115ee3a18a188ae31d2450c456f8ece286a2b6c7631435001e00387dc8ad71a9450b43cf879e288a2b4c0010fd507060e089fa8acf070c2c440dd81ba28522b2c8ad1445))) (q (ReplayFast.packedGroup 6 0x201423147ad81c603c429b4785943e00f424cc3ef0ef90e263398a190e26126207bc4051442013c1b680f7071228c2220c7130f52138a189c99501fb209c189403f808a0c3a01ac08b0afe15cc2bc85270a3a14ac294849d0936125c3f08549142e06dc43e87e50fd2184c304860f0c1628540d68035036e15243f28a190fce182c30781ad01fa03b40d7803f0f5a1eea07ec785144900d650c8713144a12fc22084390f0a287c23587dd01da03f441189e3054a1e040d7827d07ca0aa401a88c308f21ec23f4ca170fce28643d484e28f630254083478590fa12fc2208439143e11ac41189e3054a2704154847914420db43d887848fcf1c4c50c47e5827a289207ec0f701fa28c23f1c7cb057a1cec31747e194321f5c50b47df8cca0b9a3d8c04f0f611f76401880508d91f6e1f88909079d1f66307860b07b51f5e03b87d70e261e7a3ebc75b14351f560d682a51006208c2b447d380ee06bc07180f1088d1f360a6879f14351eee30987bd01c1022e24f808a8f63034c0d7478594420744526837281170ed428985270f9a15fc28985270a3a14ac04586fd142d022e3c283b50116289422281410a0226ac4d387bd076a285c3dd808b088a28940a0857100ee286400187b08f9b28942228537027a1dd2157c7c1055d1e2e4f3878a8f7f278c4e047bd821e28523d8c4e30c261ec23ddc04f14411ec633282e70bfa1f2c3b4810902061d2404a840503051eb605380a304761e7e3e085fc8f171d6c50d47858e262862033c10300ce03fa3c1c60f05c11e064f18311138118d62ae8143030e06c2301c6030c691c06513856310fa13f2106c701041a286a3bfc2a905ee28923beca1f05ee12fc1a342f1943e0bc41a7477b8222044c518477581e206ba3b5c7c70c650dc6513854706e10c161828a2084431bc411047698f961f0411d4767943e0d14543834c88f30fc4202890085cf18241734231837606c20f0c1e3185a28540f08b9908f20f0c37b82308d2f133c34b465f899e197a2d7c4cf0b5d176625085d884b71a54250825a8b53133c2d445ab899e16aa1c8c4a1072116d60f185b488cb1a2c23242358d1608d22c1c1e30d26160c659424b8d16092a2e3c68b0b8d07660f181d8838b1a4c0f181c483af078c0eb42578d261a2c0f182571b39085e34981e30d16085a2cac1e30d26165227bc1e30d2613da116c69303c61a2c1168d768ecb1a4c0f184788b1f078c349858e8ec71a4c0f1858319591d860f18693046108a60f18693045108860f18693044107360f18693039911660f1869308b2321a12ac00b04a917d626785f4865b133c19645b3899e16ca23ec4cf08f916b626785ac8bbb1a542ee45db8d2a176a12fc4a104bd113e2508dd5089d1d7e34a8e0c8ebb1a54707435583f20d54511475b82b615223abca25035e102417a8446832b06440ca81aa8eab28940d7840905e6111a3a9c19f034206aa3a8c4ad18ca31ba3a4c7810efa06c23a3c7c70cfe1e8a3a2c9670f351d0e50f80370c4d1d0650f837d007a0d3216ac2d514311cfe513871f13ce140a39dc71f14351ce62f488c28e6f1a4c0f1822909b60f0a1a4c3490e670de41bd8a308e63099c17f83728e5f20a4396c90911f51cae6a38a211ad235ac391c37f1a9e34c469d47219aca359c1bf8d310b351bfe19185b106ca1bfa386c56d157a12aa380c70d14311bf63d48a188017078c60c86fd00151a56701842f1c09078e50b81e31431133e2678a208d27078450a468b8d161a5451144a1942a12843498a1e8dff3aa410e46fd83b2075a37dc06700ca037237cc4e7096d170e30385c302651bde26d8c1a8deb139c23141818302061c463404b809600cc2a044f589ea13a44b746f393ca24a44e046f1977e04545de46ef942a11dc23a840904fa00cc2fd466f94361a14329866f01e5086650b86e30cd20862376c1ad078a194415f4209943e242410446458c8a286a0bfc18502fe2322375c9e713e6161a374ca17035a086c31e813e8dbb289c4f384fc862725fc18946db87f2289236bc2ef0da918ee50b86690d8515f60d680f30c8618ea0b7c50102de15f236ac30105c91b4e0c3818111851b4607883e7035d14f629f853c8a97152c2ae4383870606ba367c55b0a791b0e50b86df0c7e07d454e856a897312e451846c18dbe06c235fc3391c911af63f785688d6738c472246af89a215342b3457b943215ec555857c839b2e640e64265808a03620f0c265008a0782355cd650d5334ec6a7403981ba00e406c46758cea103a31dc1d30c751a8e2b1855b09f91a862338a8308d5179e46985e711891a7e70e8e308d3b19ac296469b840608ba09dc2050ca604ea34ccc6718dd0ae64bf896c854f0a9c15c865c841307e40a14207840e08240d540af812202ba34bce290672177c71a8e490cbd1a5667b835519f11a4e6eb83f51bb11a2e67b81f919f11976239865c82c723240b188be8d130a4c1468a308c7318e429946858ca62654102813b82761b6233ec76f0cf9152e54e854a8d0714cc0d6463b835a18ec2994681856a03fa33ec775146519ee6d28dba8cef36ec6e7413f8a4604fc292467592f225f4519466f8bde12aa10cc2190cd72aac20746619c4238d472441df83be06ba32fc5f50b5a0c8c2d8820306ca08ba32ec4711461196e3b981b08cb325fc334899512dd) (q (ReplayFast.packedGroup 6 0x20b40d6484593c613fa421c4d1099228c2420c9c709f920fe4f384fc907b1c4c27d483b944e15fc27c4407880e0b9241cc63d0a01109e21386d4906f373c12f42c7944e24d4163483580ae1502410ca15006e037a40fc1d30a05207623885368dbb289c43589c70e161b72321c86b0c8514464e785108c87074c40c46398c8618e240dc4470a6e184c1fc85228d9f082c3674819938e1c2c24848178dda06b2210c421084606aa40ac9f313ce14d420a8a26902717843d7470780a60eca376c123023e1c1c37640b7816e2852408c5d90bb5202640484c51445203e0828a4d02111d7e6db83918ebe372c1c8480d8122286a405c71b0f31130618f87d309811c7602c838e8d831b8c360471b8e3a1c6c0d648099b5a0f9c6d748078f3a2b0c3cd46779b4a19dc12f45a39aba356c1c38a2087170e2c510425b8b46096a402c6650f821e823fcc88111f10f6e41483da8fef183c30583c48feb15bc5568580831f063c50c47ef88ee055435047ed8f7e06b441688f881e72654079896a8fd703b40d747e99b5a1b446d747e7943631ec26587e5990a326a3ebca1517320882330c5ad0eba19823e9c909143d0c1e0e9882d0ad1093e1278307146102be13e80ae8dbf15e42b9873281ab118c06a846a8db31b7c32386d88f9b3a4c14a8e90862b0c5450d47bf90f621fc0d647af90fe17bc27747ad87261e2e175831d0da91e1601b83468e5f18243c244b9897a12e2256cca1095a31ec64243d9921221cc39783d903591e1643e891d09b91e06202887d09b91cb6439872c8e9332443a48c928eb70a943df4641943e12fc07b4629897e287a309c641142d149e05880b303550d9e4e38366894f36ec7248dcf1c6a097c229c75d1c4110e63508a20877b056c35042cd89d2118a100c4e908d505e6307860b0359050651182f5075d040607f8a550201046e04a88be81d7064c314407d87e224241e940358c1e0802016c02d0afe046c307860b03a500b60bc85290a3a00b40db83bd0f06183c30581ad0a4e144c0a08a210a5600d44168568806b10e440187fd100a057c03b807d006a1e2c3ad84e70916286c3ee82cd0e3e03ac2f48585035e000c0d88771143105e6294851d005a06dc1de87830c1e182c0d685270a2605045108a150a560ebc22984a702f210e4401880502be01f401a875b09160b3445e890112120ff2253c5290a3a144c01681b7077a1e0c307860b035a149c0a084530ad2208c0e38a1e894b1c7c248c9e71381114e0db81ad144201dc21c882d0ad110e627387b08283183c0db860b035a28541aa83af0fe228940a0813d14420ff650f8a25097e0c7c133849101dd0ef62bf8a190882285a1d7ca2307ae293c1e8436794460d9c17b8a2486cf288c1f783d68403048408e820085d301641b342d587e223ea14fc04f0735094616a8a1484031ea4315879a83f31c4c4e389c0829f1c7c4f289c0823728642208a16805b00b42bf8a190882285a07bca1f063e0ff2016c02d1446183c30580f7054a046c50c41418fe207e40e38a1e823706dc38989c70f0103de07b857f005a144c293851d0a56046c24e81410916286438985fd142d050623585490872289208dca2310e6286438989c70236122c2fe8a16823728645128a2308d61024001814f0282285c1d7853b0c1e06dc30581ad144617f43cf86b50f96286c46a874908a21fac3f7811a829f183c0db860b035a288c22281f9142e17f43cf87cb1436235422887eb02370ee404a88ef118d03de2738a20814b271c280408b944624241de4035829e152404d8466805b15fc2b985130a4e1474295808b006a03dc25384a50f0a28543d6802d00ee114c225402d8a921ebc30781b70c1606b441186090c261e0c3de802d036e1e0c307860b035a208c052801b0006285c1d782e9053a046c50c829f0e261e7c10085fd04a21f2c3a4845111be02543fe88c3135e0c62174c665075e1da2016c7bb007200b450b84790cca0ebc1cd810314361f2c17447af942e1ebc50c80990e261ad23d7c1af01c603c429b47ad943e0fbc25747858afe28642208a16895f287c51282f701dd0e264018568814b1f9c2578479014a28641c444af8c2600e450b87af014e19943b443898d6a285a052c7bd0c12184c05380a50f7600b408140f7806a022c2bf85730af2144c293851d0a5603dc2578388875f1ea450c4389943221f450b8389036e1c4c3d483af142e0e2403b8a170f521c4c43e81b70cca11043cf85fd05ce184c307860b14361f2c50a8785035a1fac22881af04fa025400187e1143e1b0c1ea88c7080a1eb451043af8a921f7c3c587d3000611fc2228a1f075e285408784410c26183c30580df035a00b4332879f0bfa1b0c50d87e907aa1f341cd47b190061ec23b4c7690f421c7c11bca1b0476294411b47cd880a23223d6c04f02051e1607180f10a6d1ad63b485fc8713286438987cd0fca152207bca170fda03dc3d48a1881ef286433987a10f960e2430781b70c1606b450a861310fa1ad403e80790f3e1da4228811b012a111423f844b075e038c50f80a1035e1b0c001803907aa029c07b8309056e1ec235ac6730f4206dc0d681d3105a1f5c2a487e50c8228943d6878512fe149435a89748f5b1eb40d747ed8e2628623f5c803100a17e23f4c803100a122c23147e1942a00f41f780de8f63) (ReplayFast.packedGroup 6 0x22e44518d4704591bfe45e85b30dfd165e2cb822291b303c405081ae80e71f0c3828622808701cc02187ea91af16ec0d848c1944e21cc42048bd9d22206474948b99ae222046b948b7991612b23bbc15f1032254435042e985d2288220fc547144e063c20f8ad709f909363bb824d143522c662a871518ad1d4650d8c7d19121d421fac3f5143d1f962298e348f0b0fbc3c2472994321ca43f244d98cfe13621a8c3ef06a122be51282f7038d16662cc84648c83287c0d7803d0c8122b651282f70a8e14da455c2f7069d0d4601e83509153167c12d48a79922092464947e598ca324c63787e48453228c5d486f1045122964618ad1118115a60d687bf0ad11f5e3eb88a3970602dc5c2460598e2321430248a1909e354a44fc54708360dc453a85868cc320dc330482b8ef60e6a412c825105606b22e1c70f0e2206b21dcca2312120ee2106c20d1075118641485c2885b10b4230489d8d0e14ca44dca25035e0bd416948998e26138a430c223193632c227fc4ff0a051f3623a8a2480db0f3c03683d684471d7411144658eba1192115c75d045517163ae85c483cb1d740f242178eba085a116c75d04591eb65128547082a14da27fcac109fd1e1e20e84bf096d124643e84908e33206443e89c08e17355439542c5944e21cc162470380b21a0237aca270dc321f42814699993e12b426586988c2730fc3818c408c0b327463285928bc31c143cf40e59ab6357407283828ad715ac54e85248b17184c50c4373850e0dcc299457d8dc21b9414b454f8e261daa041ca1b056208e404184508a2f1bd4273808f08d913ae273846e88cf0a4430285e9056d0ff651281c7097e026e04d853686e7057c37a434b82be08da16fc091101d02e605c89e3125222041c98a23143207e2110c827121216220f0ca2106e629340e840c185be0fc413440b99432153c50c8713018214a41c98a230a4214bc13b80bd0e16288428b80b9017e000450a834b02f207845d485bf0bc220bc0d641e18eba030405e80b90a5e145c3858a21143622142948393144628546cc84c5110235cc6c18d47143e0dfc6998c5518ca09542758b99044216d40eb8c6118e616dc6168c3510c2317c63e8c890ea217142e385cd072e17446378c850de238a43e68dc303c2164c64e8cb70456213c6a98d691afa36446d28dbb106e113c2be8c9119260924126875d1442287c1bf8d3318ca351c6b98a23098a360c50b8c1909b6289470a83fd0b060ce42298e510446177c71a8d3b1c92353c2d68d6508cd15f6512875d1b320e4c51184c5110235cc6c18d471442287c1bf8d330a5e31546328255142a13ac5cc82210b6a075c6308c730b6e030405e870b143622146168c3510c2317c63e8c890ea217142e385cd072e17446378c850de207842c98c9d196e08ac4278d531ad235f46c88da51b76370c41b844f0b2e088c69d8d4f1aca35ec6c68da11b6e0e4412c8e291c6a17cc29487cd0672392450a84eb0de22e646328d73144613146c18e150f59153e06088270a5e14a41c98a230e5a153c00088810a4209dc4848179126a1a9c3f189d90c1e182c389857d04da240438c854f0f0e285c4bf863d0b151c6638c897b0e2e0a5a38cc935017a03044ba84f308c6057c1658a168e2f1e943dc87a08d4f25dc4c789748b1716ec37186a6899b1c5c38c81ac88cf0cb46bd83231b1a1a6c6d083651b6e135c1c885ab1c3a1aca1a5ca190e2619fc50f8a1b126a285c3d482bf0c7a10fc0af8463046e0d2c273858b049a00f41fc82d28697287c50d846708c608dc273858b014204641fc834b068e0de413383f7048613323d6c75d0672288450f837f1a66351c70e8e311c8a11f419683230d360d9426b85a90b4a096c2cf8a171832167426d859b0b1e1192385c3930002286438588991432288c3d6893502f122663e08633142d0ffe6ad83ff1ab9225651084f100b20da2446c64d0a65222e32885329113209c396488589e20b22441c18f0a8e141a1fcc3f914491d7665f87b51979075e3ae81d710f230d20ebc1d7189921e661f8c4114e230b243ac90907e201f407183ce8593156c164486f8a4e075238ac715143121a64b98ab712d5219610a84210a91218662484db142d21763f880e70ad1215644182ba90a713146db4605852206c440088c88b7f21f448e88f88b6f16fc2db8c911926322463e8a7918f51806300860503a5206e05b879a8bbb356c6ae837f10c6287a1a4ca1f081a0d222edc81b144917662ec85dc889f113c2ee4235889e176a111c22304691d760eb8c4e8bbb1d742ee42598eba388a125c24b0d1609646a2485184963502427c24b1a7d097e6e8825e8d4b1634352481993e6158c50d44f389e628823daca170f6a286230cc7150ce61ea430c40f38242047441780f2815f00840574603942a043c29380de8bc3219c2f086028fc721cc0fc47ad90d620621b3c18f06cd1c062ad87008ccf0ad43f145c38cce170a36bc4170dad183638885e10c191846192861087c30f8450f44958ab612520eac00d03a91bb60c789d2884f0c9c21346af824e1bb2214c42b0f5903ae21480ea8c97192c50f43ed87da1aba426c70f0c7a19b429946278c4e287a0fec35503f912d62da84b48bef17dc50a41058122041240eca2507f22072409c1b703551c2638488128e1b1c3450d484b905e)))) (q (q (ReplayFast.packedGroup 6 0x10dc41384ed12fe1ea41aa8525033208c41d383b911a20b0414b89ee84630164484886714320d5447d8901016e1014331885b0b22286c2cb83750bc608c24fbc4b9089520e638788388acb09b414885648b3b083c09c427584ea16724e9c19b13a5152e2a58a1e93eb1ea450c49ef921227ba4f9c77b14620ab440749ef904e24024f0ca1b057a27821c5c05907160e1c48f477986b21de413349ed82a611a24f5c1530401232e33984b7032e201a1f5c3eb081d15b62b685811586286a2f8c5f1052220044f888ca93d30c141b449e19436156c0ae845093bf1ea42e1879a91bb12d426d895885a3079c1684805854a0e223c3c90907b6254a061c0c311b9184615e80590c220c7c27682f30f0e09f4049880e86eb030c40240d7860a22fa061c0c301ae0dd216fc10d05bd277606180d706d5276e0a984770d41275e06180d703c10d9619685a906c91e1e176878713a7064c0d549d18e261ea440d422f98ca31bc1178a18939f13f456b84fa820b0434082481b8f362a9c3d0427b84f6206a4e6cc9b0455272e217896a8f2f1e5c4b546218c42286a114ca15173208a24e4cd690b9d26fe2cc84cb143126f62bf8873144d26ee07281b907fd1f9e63787e692cf17c446247d19442351c1bf89668a0b246c4f787d10a0924f663d893d1435089e113821c9373209c4b7460d8c1218324dbc095020126ce3ad860b11fd26c638a87130a61165e0c789c711cd0ea650d87c10e0a0ea2224c5970892088a4c0c22b0495234e6db825e8d0721446a9464793020ffa03fc21100fd0ea650d86470ee20ea22f1c8d30bc518b6316868287032a941c045918e0a196c29d422f8b22135a0b8c1710521080e101822e87530e0455283a8935b1f9c49b49ab9a6223a24d2ca9109f1268e0e6845c934335a447b499f9b32167a49eca1918ca132c49e48659a6221924cdc04f00e121be6d38dba90cb11ec4828d470b350ee648483b90acb2a842b247798122040221dcc91192610ec3bc8296885b005c00988648427084c009842c90bb004c00a886e8b8b208c093885c860f048409283068497171412541e583ca092a2e3c5c50b8d23ae0f285c6844f0c8c11342038646080a2e7c8eb0b9d26464758d9291ef23ac6c841d783ae23da115ccb7045523b662588ec8f0b1e1450f489f913e289a331ca21080a01641b6454f8c12153a057c01f015d0a763da829c806302cc01846398cc618e2352c58b0d49051e2c5814683ff0c140ff48d980ea2362232c99b08c920961e288248887110c512491f8ef6247c518429f821e0a7a349c6931c7d237613e81028ec71d8c23247ff943627c43e0899084771f0438287a280d31144034823a8c0b27ac3ff45839936165a26bc4d70c0911566cc8da085fb366422a42238b06088a16dca2104ce06bc17e82da8c1b247430648b99922324c21d88b8904b209446e81ac933b0f0c2c8499b98ca1d8a4c9c909104e24024c8c6530e1924166b3890493171f2c3d04989944e074c41e445788a6115a4c3c42f082a20f24c1c60b109522c633f88b089af112464d43658646135c1138365043926060dd80e48893132c63e425984b238d2221c449151e110a4b4cd33143e28846a3837f11d1259e6a7895692c705e444449619212209c47d495b996a08aa4accc4911d90bc61bb82f092af359448242d585aa0d1a4aac45d0785254e202890086370ddc18d44558bbe369422a4951878631c24a4c3c30b25251e2d5894589ae0d924a1cd3d1a9d24f62c985988e4335944828d8c894f1c844824455894e1152493c4531cfe249a49bccb1044524c61e18c711909249e71a8e490b5a1bfa492c3f912e1248e51384cd05891aae35589048b1f163c232492180a602cc308491f855a040a48cc00102f100c601b8030922b23a42cf49138e2a188c50c43338b720ccc09949038c9e2132306c909104e240a2f6c9cf139a28ca2cec1ad095317b4306422d8f8e12a455f879c842f085c116859d12230dfc698490d9252278c0fc48e98b36167246ec7f1071120f651389c71079201613e839a849b32441268c92857f193c15f47ff8f92141235ec71f100919d633987130f350cf650b833d0ce917063ff86bc83ef1934299416b83ee06c42e0816a917b14dc224818f11b922e63bc8a328e73234c39c48b18f821e8a451c6730f350f061d183c111cd1d7638a820b0f351aae6a38a21143e34cc1bf86aa8e6f11f437f47219a8e288469e8d4f0e411a6e4b284fa8d2f054411d453d8aa614f234ac03311d11a4e4aa895914651a2e2a185668b0f289c29f85510b0d197e2d98e45064611f434d85b18b620d92267c53f0a8628c2250c8b111461cda22bc8bd0d2d115645e865e83c722e445888a30eba133c0f1869509421a2c349845508ad167645c859c8b07228c45885828b9f22e42e7439791720e5a0e2c8a30389095e45c88a311621d7412b4217914622c410b4595914622c42ca44f7914622c427b476591461d922c7c8a31162163a3b1c8a311621d8a3b0c8a311621d820e6c8a303990f0e45883c288b322c4451845884ab22c412a400b9162002c6318c78864722f41914365917a0d92482c8b91af523de4588c6091db22c462f48eb917235f2474c0470a81239e513858714ea13e2470c7150416138a32dc7710cb523762c58500829b05342a4422d9162) (q (ReplayFast.packedGroup 6 0x332183ca1f1212286448b83bf14321c143d48a1f0c561fc40a1851f060e15722e5c637143d0d262c583488b3b26dc452459790620c7c3e989008a5b1b8c29643eb91a20faa2c6c9f10e71161e31f859086bb1ccc206834e80c30184513835d10e620c418f8a1f1212240420285890e5a02dc50a8a250826286438989c70a8a0dbc50d870102ba0af414f82df08120802162ca270e260b122a2ca270e2614f64e389ce89831974234436f944e1c7c41f435d942a0184513886b06ba278c2168a1886db024c1d5405180a20db21aec061144e21ac1ae842f107a28621aec35d09820af402c8061144e0dbc43584ed14321c4c4e3883d085a1c0422f8a2513b61de4331853d0c1e182c0e9453d8d360312260c061144e21ac304891d018a28645138713138e1a6a1f5c8cd052216ec1f5442d944e1c4c42043e183ce28c21e4c09313a506060c081b086df13b40308355143e24244bf836f00b2289c435882707c21c9439381d30ad20f244f443e1944e0f84499893512c50f861628a1887931014480436f943e20a41b743878f96203a1aec061144e286c4f3871f1182286219ac98b01fd0c1e346853b0b22216433e414b827a052c21640618cca018418f8a1f121220c44338901123a016420284ed144a106c50c8a15015a1ea419a82bd0202024c26f89d3041e055c1838138866b286450d870509da0184433831f143e24244188901080a247402c89dd1236289420d83550a9628542608437016e0664340871d0f1e025413e87ff13b60a5414186d303b90c1e0ed823d8b161b9c2b541999432178450d417384821cca067c1970f41030e25b819711450186030841b1449018633980610afe28641aa8a2502e629fc17682f3142a066411e87150e0a1c3c3888a1b0186286438887a90581030e1c58a1b057a248402c82f305da29fc433835509da033c0d583870272183c425813d018a1014061423d90ce15fc50c87a904f61e8401a881b0f361f2c3058921060e0cd41c3823d0a7618f406743078afe28642f08a1a833328940b982f305da29fc03088670afe28640cc83070e2a1c1438787110792162c09c835d12420af429380cf03550f2650c806110ce28940b98199060e1c44387870505e60bb453f857f0f5213b41e487110f520b021e4c05912420af41e482bd10ce064c4e98527019d0f261e480b1019d0f2617681ab02ae0d221dfc60b0e110e2e15e805909da02dc2938139027a212c06284050cc61de41b44387835606dc425895d035a15a41c4830511090d7650c87110f520b021a4c5250dce076a183c2f305da29fc2bf8a190f5209ec3d0881b0f361f2c3058921066a0d242c5863d019e16740d540cf80b20b7c2b985790126084440781010222044c13e8787019e0544183807e86931adc292423d81260844407827d049208f219ac5e114310666030857f1432178450d4173943e25fc0308867143e033402c8a19142a24242b9857906aa13b40b98061143215fc2f0417394360af40b987150e1e1c441ed87870aba23ec17480b70716030c2a982470d2d05ce4338a1f019a286421b8a15121215cc2bf85790f520d5413d87a10f36182c0b9863d07b61e1c2ae890105d2245c48d886307161ee41ae417394321ea42bf87a104f6287c21b8a150ae615e41aa84ed0a7605cc4338a1f019a242441389ef0aba254c33189171236218c1ae838a82e314ec292813f02e1033e50d80cf01960d2407b82470479033648e860909b9018650a8a190f5213b45128673033229fc25b819705da274c0da80cd0582018403183350c220af40a885e105150cd625b81971432178450d430788a208f428480a10132112a118c13f060d03366328255144a30640ec81d718e616dc276819914fe12dc0cb8ca705da08c469988eb13a606d40c982f71b060dfc33984c51b3228643d48355066a257470a8dc30fae0b0446e8ba9173231bc02c86f10a4e128464584ad045e256c49b884f1a76172c385839711ee17446d288111b7620dc22980cd077d0cd66328255144a30640ec81d718e616dc276819914fe12dc0cb8ca705da08c469988eb13a606d40c982f71b060dfc33984c51b3228643d483551b861f5c46e8c6f191612b44ad884f0b960e5c2e882c1175201643788527066a18f470a88111732128411789371a761c2c47b8da51b7620dc22980cd070d0cd617684ed14fe12dc0c98527032e274c17b886714320d5409f83071436165c3088093042206ec19a8544877f12dc0cb867314321ea450d83870e0a18f444e853b0e961e82066c09304220af41d58545020214f40888113019a033c06584030d160d221c3c84b096e065c6538867098a366450c87a9143624f438288cb08f600d40bc89570c86363473f8da11b6e0e4470e8e370be61afc37f847d06ea1fdc1c443759c520ce43594335852209442af430790ce286438285910a761e84467874d0e9e22944628305080a2252160c91d0c12206c062870f109508c643384ed066a198c4f741998ce60664512420990ce1ea42cb88e7092a1c4c01a879b0c161d6a0ccc4ed143e25fc484886714320d5441383e10412147c2ae80590b1a28540cc858b0c7e18f42b283c7074e0efc17a83c911f6240405b860b02f2101433180df104a27a41c683870222043413e89db060e10242c3855713ed0666433860d1432) (ReplayFast.packedGroup 6 0x18427680bd033a033c05e8009144e286438987a9144a13b450a80d10012286451380bd0e261daa068c0590cce1e04080809510d610b4324881913b6019c05a83e307b1033e50f84bf0ce612dc33a827b137a13f4131869b103223ec06289db142a0fc4202849304ce1bec2df870280cf019c081810f04fa030e20482ff08d902f650a80b70012289c50c87130f52289403084ed018602dc50c87a90012289c51284ed017a286c0ae886b085a158c22f89db01aa080418280cf0012289c50c886b0c0220f2067c059057a09f416f839b07561024202809500060c24148897f0cca07d2061ca1f097e19cc24983770c12230440c89db04fa1bfc1ac845e817b00245138a19138e02f41b7409f8126274c04f40bd801221ac5134009942a0024512841b00c213b405e80c300b228643d487050e1e1c4450d82bd021613b45128009017a030c02c8a190e0a286c15e87110e1e1ea420d806112fe10dc067887707b6242447d8901016e1e440bc840512361fc406881bb07d60ee42a38726819f1c1450d82bd0e221c3c02c841b09da033c1ed8867121223ec48080b7080a0e6c06881110226054404f81db03d2025c07f410b90ce287c25d84bf0ce6124c25b884b0af215fc08582bd00b202dc16f8267052a1c9a085c63705aa1e741b48779013e1adc352844281ff133c22340d18206034413e40c9871a0e0a061c0bd0012289420d84ed14321ea4388860d0afe19cc16040bd80121c54512841b00c2030c50f84bf09260df41bb80c901fe286438287130e1e1c4450d82bd017a02dc0bc810b05be00042878509035e274c0a88280821703fc0048a190e0a286c15e80c3143e018451284bf09260ddc1be841b016e0b7c1fe81ae817b286c15e805909da02f44258636817b064c05e40ff81920024304891d0ff228643878711109503260618a1f00c2289425f849306f212ec0cb813500121c5420d84ed0192065c004813514321c443d482c0819328643d487050e1e03fc29f8543019e1a5c267877b0f3a12cc388870514361c3c43382bd00b2124c50f89b110960b54062863709860da41cd821f0ef2032416840ff94321c1450d87110e1e1c4c02c8a1f097e124c25d871508360b6427c85590aa615cc3bd80ff06b20b944e9838b06d903fe3828a1b057a0164276836907fa1de2067c705143615e42ac89b08187242400485e300b22864382870f0e22286c1ed82bd10ce23ec48080b702f2101407f80010791002650a8a190f52002405b80b51145002633980c3001228643d48709144a106c03084ed0216030c50c87a90e120164512841b00c213b4067800910ee10144f740cf866a1bfc07480cf04fa1c9c0c785470e65042e50f84bf092612dc1bb837d0afe143c3d087cb0411033e02c84ed01a1030e0048a190f521c2402c8a2500c213b409a80cf0f96030c50f84bb097e124c1bc810b0a1e142429f8543044a13b451280c3143e12fc20d80090216150c29f85090a2a063c030849306f212ec50c819d026a065c43b87a90e121014201840d13e61dec04a805f13a600040bc863d0a0205c4241895d014e22341a5889c844b089448f410b8e12065c0618a1f00c2289425f849306fa0ddc09a8a190f52033c3e5819d08360ff40e382670216162c16f89d31436000411881790a761d2c4ae884c81872864004887709da1c2409a87a9019e1f2c02c86b3080a27ba004ca190f52289420d84ed0012287c25f867305d202dc13d80c285d3002450f8061144a12fc249837d06ee13b420d8673097628643d4870905d2002450f8061144a12fc249837906ee13b420d8673097628643d4870900b2065c06787cb091e065c1bc837d06ee106c201835905ca274c08583fd0a7e150c4f980930bc2286a247c103022209f41fe84cf0af208942ac85e114350ba625b85790afe1e843e58209052b0de402c84cf05d2099c04f81e7052a110a174c2df0bc2286a104c05909da1c9c0d782df0bc2286a085c27d035e0234407400994321ea400480b7016a138a004ca190f521c2402c8a2500c213b42478739091e286421b89090f521c2402c8a2500c213b409a80cf066a1bfc3e580950222044c433820905d20da4068818f0a8e0c1413e81bb04da002429f84cf0972042c221858b059d08260898111012a04d421b87a906d20344182827d0376002409a8197083608242c5870a8e7319cc37f8739031e151c399473980b2106c27683350dfe03a439380d104f91cce4bf89090f52219c068827d037609b42dd86e3081d1c9e04f8447012e0a5604081da801300242bc822512fe0a541f588a4891f101443389ee82e3219c0b88231118e0adc50d83050591082620d809b0f52106c36d849d097208c424782088137026c22242098412286a385c445088e123c25c40d181a20ba204fc09f011e076a340c2a511150cd634083348e131824384857f14321ea445147098c12289420d84ed1432067430646ff80b21c744c5810281a303441b4446f85fe11ba369c30506d102f61b486b3017a149a359c0ff06d2017c05e89d28c5302cc2a0460d90ce12dc30686288d2f286c15e8a1f016e05e450a80010976124c16f89d306f2099c049815108a2154c4f940738c1201ca346c26f08a11a2e1cb85d0897712ec1bd8492881b1ccc20689ef092518de20280c48c2300f43dd45e390ce))) (q (q (ReplayFast.packedGroup 6 0x144c28e852b0afe2a4c50a8081143e026412886fd011202140168a190e262894043803501460e342b889a70cca0b3c2fe84410d86182c0a381ab0e2617f43e586bd1436199413d8a2102ca110430586bd14361994389803504921fbc3b4835705d2023c17d416582ca135c24b84388293111c1d783cf022e0fa451840a7944a12741b689d28147182426e86250c5d026650a8a170afe038450d80990cca286438987a90a9e17f413d87cb05be288204cca25142a14a42bf8513142e005c0708a1b00fe028c33285730af22a4c0168a190e261ea42fe8441006a09ec3e487b90c16051c0d580a7144a286c50b86db013214943ab86e50492091c120843f097206f424440a78896102437780a70241051e5128a170cca0004177862d088a1ab436d85248243289450a81ab0066026430182e5089503862f08a1881472854294857f142e005c29585131432178450d807f0a3a120c0168713006a1ad40af84410c1618b400081ab0102287c41186650f5209ec2a7887d152605543ab801d021e00cc070847901bd02660198047093a126c314408784a21bf428040818a2622bc00bca150932020454985130a52285c43e8121143215fc3898463081a06bc001827d002e00b4293814702920a841f187a90ae60dcc1f7803d0fc2026406d8251010e0a74280857103560a3c05189a7095e08f40b24373943e005c24c802d0a4e118c2bf85130a52285c43e812107c6020450c87a90e26199435e85fd0d860b3c50d87cb07a615fc50b8a190882182c3d486bd1436199400b8499005a149c040814702920a842318a930a3a144c294887d02420f8c3898573149e01fc0d58a2109be015418381af04fa038401984790f760f6c14e83730152130a1e9c3d304a2021c2808571134e135a206c40d075e03c429b849b060d05960d7827d008e040c0b2810889af288426f8307035e09f414f880f02cb101404a88c5030605921e9c07f07a60f3c0d580e3035e00cc30144c386b201c224cc57f142e0f8c50c87a90e26285433286bd0bfa09ec50d87cb05be2882247c2bd05bd120e3d486bd101a1122231c4e7144111263d487130d7a17f43e58238887310341d780f10a6d103617a8a2487c728643d487130c12228a04cc4bf1449020628e80810afe285c50c852b01321c4c35a43d9944a0bdc1fe43c991f6182c0bc87b10ad10e2e0d589d30095038613e8a170afe00b40d781ab0066011c070839b0f6a0f22122c665010202643b487a9143104860908713143104861228a17144204843d48a18824315fc50b8a930cca12340908125024e285443e851d0f4209ec35e87cb14360b7c1c587870fe2171414f830505d2145c27381af0f9a1f721c5ca930afe285c50a8665091a09ec3d087cb0d7a286c16f8513143e0fbc18f838a87931af450d438d84a202960528a188717289425f84ae848b285c2bf82450cca1e6c3d48a18848b005c50b851d0a5615fc2b98a93016e182c0bc8a150c5606dc299815f14321ea44e387e30f4209bc3ac87cb0356286c11b84510132024421f8147048a05244f182a1053a28943778438802f005c1778a24802f2a4c00a80171442137c29486d48707005c00a84df0da90db61778444869706bc13382ff03c10c1e4eb83af01da034c0f042e990fa1f52172c3e90cb909be137885c81df01b407742e18c9e18b205ec0bd144d0b66542836a83bb2b544b640ff81fe215c0ee42d583560b5c168c195106901f641388fd142a022403e42c198de1d44645869880cb019403583d0852b285434485fa85071f5c2da8c3512b231c422c84d714310a0650b823d8cca1b0a118c71109dd089627b8448843f31f43b142098d2638f2100cba90de21d920ceca2705c213ea0ccc91d12cd064e26d8a1682e31c7c2814115944e21f4208410b80b21bfc1cd873a81a3289c4f186f4819f07cc207409f8932287a033c30508c5018650c8009085e0b1420d8a24801328640308009144e21cc2a2400980120c7c50f8a19142a1ea419384ed10ce03342cb840500b2027c004831f143e219c0668059121220c447d80b70b2e246c48b840500c2286421b8a150f521c144f880d101fe14ec31f863d02e205e419a86ff0fe2200c04a81150b1a230c31a89850d22019c242409f94360af4080809309be274c0ab820f0cca076c11e854880cf1edc003406180120c7c50f8a19142a20c4276810b0e5a21cc38989c7016e18242cb8405144a01640338009064e0c7c50f883102161cb405b8a19142a21cc2cb84050c12027c50d805909da289438984370f52018448b891b01a203fc29d858b02e21bfc3de810d019e10244ed850d088d019e460881913b6019c15e836f143505c648d868f060d042e5138a2514320024193831f143e2424418886711f602dc50a8597080a162404f8a1b0e0a016421b84ed122e246c06880ff02e21e3c381871d012a042c067417180120c9c18f8a1f121220c4513886711f602dc50a8597080a162404f819882170a0c4ed40ff8cfa21640ee40d18e0a1ea450f89090a961fc43f981790c7a164429d85bb0cfa261432540cf821a09f406482ff06d5027e02c84ed02ba0e6c14f82bd092a156c06a810d0202027c0d740bd8ab60b62004c009144e286405e842f10d620f205ec009144e286405e886b0a8902f60048a271432271c38987a9144a) (ReplayFast.packedGroup 6 0x289c2a384150179101e2ad84150fdd0fae39881ae87c70fe409084bf14490f4e20e84ae8543278c1508ac10a050f461c883c9933e36e2099c67102650ef651389a508610ee62a38a24871b0af402c81da8423083c10884de81331f5c04c438b8942285a1c2c71f11610e0e0eb81d918310d7618f835c87030fac50b4225844a2862170c11f05c10d6e1ad877886e71594511422384460a0e3b0828285a3004416840a19436055411b80a10d410db608f8680802f1d8400b43698b96285a1b3c12510090d9618f84ba8297003c0a542fb93321812175c86b12190ba651383850a610b96513850715a613ea16cc7f5143501fe1ca807e81d719e407542cd94360e042c242bb880a1b4a15cc86d0951084e007821283bf077c6d642a991ba285a150c845144d0a765128e1508ad036602280d8851f241c24442878772288a13dc97f0cd225ba0e5c4bf039509be12f8db71b7213146c2859e82e305c451342578ce6277a123c1bb09c909164e78a268483278c464423f8c56277a11ec46d14ca11a20efcdaf1012077a118ca2504a2022420488bc83bb011429141bd8f52285a0b7c10d0bed05461758426829301d4035823e828f1e7455f8798824307744b74117944213c402c82d91129042e20381aa80ff021403f40578356065402b81da81f7287c25f88aa81db0bfc44240e3943619f4382862081b719cc15c40a988aa36f204ec95909b6285a04ccc2d142e306426d8954811f236c4718a328103156c1de400980121c4c50c402d932a24a407e401d898a3612004c57f142e19942468a15144221f429485130a3a14ac5498a190f5200d42f08441015609ec50d860b0f960b7c016808f144a0204512808f0afe285c332848d1442285450c87a904f602ac3e585e114360b7c220860b006a21f429485130a3a2a4c36180e300120a943ad83570132271c00e82e88103287c18f8367097e1d6c3f7800909ce099c0708a2303c2027418081ab09661a5200ec35507a1002670a8a250afe285c0048665091a288450a8a190f5209ec05587cb0bc2286c16f802d18fa31946cc8b99185a21f4289851d194e370c2b9857915261fbc27380c3003a043c14f804f01b6203c2028359060a0c04049811b035626bc0198081013217ec038858b01520482071ca23138e24243ad826d0fde000c069c4e70187030c0d7408f9432038c1828a930a3a144c069857f142e19942468a21142a1ea413d80ab0f96178450d82df005a28940768a250afe285c332848d144228543d4827b01561f2c2f08a1b05be00b4220860b006a21f429485130ae615e454982a50eb60d5c4e38179144600040408099011e162c03f8a1f03560ba41ed805506aa0bec1548445022e11e407d882a81db1fbc18081af04fa000c14f880f080a0d8404a8093061206ac46a83d50066288c140809e81c72a4c28e85131432034c2bf8a17001219942468a21142a1ea413d80ab0f96178450d82df005a11043058c7d006a31946cc8b99185a21f42948ca71b8615cc2bc8a251c2a036c152875b06ae271c0bc8a230002020404c808f0b1601fc50f84df03560ba41ed805506aa0aa42228479092e0da206dcc19142e136c5d486f10942005c6a381d903ae30d44ac8c7518e2322c256895b10a2354c3958465094e264400585b7049617242e78da50bae204451082df1c52145c27383390bbe03940d7827d08da000c14f880f08e21004049824f09be085c0f08d8f04ce368450f8d311b7a1b0c12b883709ca36e412d84530722387c2d28e350d7e0dd406d40d381a6038c07880ed0a6e126c24b81e081d71c9414340e1944a06bc17982d2813b024c03f8a1910ba112412887130f52271c04e816f0af6162c12481c70eaa0d5400182910abd036e23e836481571c4c2fe40a7807a01c2052ca15007a043c06d4017850624da004ca171526005c51180091441027650c87a90149005e50b85290a262a4c00b8a1f011e26a44da8a1507de027451282f7079e0024510409d810e162c4574017942a005c2bf8a17013a14a4042807f14361c7c3e0862e802f286404e8529142a021403f8a1b0e3e14ac05b81d5012a09bc304860f036a21f450b85130a3a15cc2bc8a930f52070c055809d036a162c05380168157029c04084a50fc618f439a89c307b606b42b785810f1a1edc0af80ab080a23bc14b81bf144213b408583c902220d540a440ab857622fc18282cc814f183c0e9409d942e15fc04e80a70c16183c055858b03a6005a055c52b01d5029e2208a18813b02742bf80e1142d02762bf8513144213b450b80590a3a14ac5498a1b013a029c5108a150e5e02dc24785130a5213b40a384df060e2a4c0d7838b02a202ac1c141518c2a2892053c4411431027650d82bd142e1994122815113ea1da404e80a703b5051e50b8a93028d05960d7840913d5051e0048a208237046c08440a3812a08c204cc57f142e21f40478a1f142a286438980a3010218f4044802d010a1bf42c585131526288404c808f0afe285c50f887d14321c4c0e180810c7a1e0430583db12a6241c33285fd0f72051c2bf8713142e17f43e487b90cca241c31e83db0d4e12220a3c9c10d4e0c3204cc4df144a1c4c50a86650d7a110413d8a1b02f20a7c00081ab00aa0e6c0658541093a1024225408f8102162c28988ae8103005c43e8a170a52)) (q (ReplayFast.packedGroup 6 0xc4613b826c84a7071c12942e3986a064c4ac425383ca094c4ad42b392b6079212aca1718ca09542a78ba9039a16d40eb8c730b6e136c60c82a90582092c115822f04520f0a152c669053b25fc413896c84a731d43a84241858e24cc0bc421f839a16d210acc7518e222da0fecc1903b2075c0058c6518e616dc2e382c10fae0aa20fdca1b18f6132c29d41238e0a048c336863d06d907de3d487050aca0d5c3c1871f13ca05e4004892f0a0507561798492838f002c63a85b682ff2ea437881c482eb074c0fb414f88261612085c4f7029d041e70a85d3102219dc14e40eb8f5219d206ec56b142d015650a848107ea0372004ca15144a182450b860f0c160a9443e800900aa049c00a4055835a0d5c50c40158c1605e4425838880130024305860f054a0c4c50b4013863e274c26b40098c16183c152887d06aa005420d8a210012004c4f180b7143e12fc18f849306fa0ddc08584050566075410f81c707fa162c13e80eb0002200c4618095020e01541af81ab00f212da075c0eb02f1042e0ba8a21143e0d5400a831f097e124c1be887d00260fc44778347006e042c1aa8a1f097e106c4478a230a8e0852085c241060a200c0bc81b7021505d65108a1f06aa005418f84bf09260ddc1be867f10fa183c305801313c605fc10f831702ea24020bfc9e310fa05fc50f860b0c1e0a941aa841b04820adc4018179062e07540fe81c707fa1fec2c581af04a60db40dc81fa85671c4c50c421f943e12fc152835508361d6c0ea889714460fbc10a410b835602e408542159446287c1fe88ad07a61b441e6411b8206101408d41d5831e220c1598a22839320c416b80db143d053e4df821e826f287c17b8784802b24a4009850909b2265433f8831026e287c4b883f90c1621f442588f511e61c9407589b30b16289400a8421029e10d43c28a2305d628620a7c44305ee288c1758a18802b287c2438a188027004c511886b13c606d430782a503f22862009ca190392278c43e807f143624a40a7860f09aa02dc20e807f14360bac1dc8085001a004c135831106aa0f3c1f78a1f03aa24a443e814f138a270c38f8015001a085433f851883ab0b8c0ea441d883a05e228cc5c9052e1e943db87a0839301fc50d800d00261354494808504d6278c0e4809510ba146450c82eb0c1e21f40a7841d02f20c441aa8621079d072603f81b513c621540e48a1b0e3e24a443e8179029e19441b685810e6a2862310c3f11201107650d871f12521a1c3e0841c89ab24a4042800d002609ac0da89e310fa209c4258a1f0e4a0fbc4e0877f14310b0e4bc84d481c71edc07142ad855a0b0c25c44d3943e142c26983550fb5187e2d08852808f06bc13e80470735185605a82b105bd126e4b2849a86cf02d414f4311824e0c441b3460d808a148a1f5c3eb144d181650a852704fa0224410460185020dca1e4cd850b420f22298c7050f4a14c20fbc1ad0c7a07da2cdc9051a8e166a2fdc47704cd12a61808752824b0c04442411d824a0474091867f02f212a22e5ca2505ee12fc209809b05a6099c1a845c9931a25dc4ba42e3812a024c17143038562139c2018561060510b6513886b08590fae21283ea8b8b351c510857b0b9a2444427440b9436156c20545bf9032279c34645ab985a136c0d34597944a385419c86bf0b4e197a04cc0990b25164633f899512e915a64018568848f091c0ef458d8ce6285a05fc0bf015a1f6a2c2c2ff08ea08f22bdc5c91a8e354a22ec7d708b912664ca867f1249069e61a89588347256c1158499194d062e0d3818b034628ca2b3c84b078a14222b2c7c10c610c9650f83250f09158e20a86ce8abf24a426c42b393c621ac4e042a385460acc51841cb8396287a2a5c78f11f11506413884b1442287c0db84290355141e18f85068a77322464f4533944e082c1f545318f6e1e8a295c3ef14460fc443988fe85430a84513450f9a8e21446a985c90e560e5c47b8da50bae20442ef8dbb106e114c71a8e490b5a0cb410189450b5639147188e1d072236dc2878da08a5306c432d85e90ed90fae513855b05d10146510826709e201441f545179442351c07285cc8a1f34ec287451591fa2b4447d451398ca089216dc84b05b6204a287c7d11b19143605a8a1489fb270c4ec84fc8a1319fc4ca896a894325fc25043718ff203141b88a228a0f12fc37c450183da28c227dc3f9097e25c227cc03b069913be0c7854705c9135e25f84ed096d12962498a14857f1c3c49682be844731941118192829b20e450c413d827a05320fbc65703ed0936126859887a728943be8a1f097e00dc04483d2849b0934252448d8cfe1232261cd8d0c8e255a25dca2708d6206437044ad816e23e2254c7c110150786010802314420c7c13382ff09ce0782124c2490a75129626587491436000c45381ae826704741ed81328913285c46b84888943209c24e42d18f521fdc45840bb817600dc168449d8ce6048210dc4a1043612744178120894324ac4168972893b086c1e28970893720b441789228933082c50c8c650fcd0a4e1498566892f286c32687c10cb60b32244ca170cd21b0434e448389ca000c0ef446390ce264a22bc65b1431034615280d088930254386443f944e08541b8436f831e151c1b744399032187a218ca27042a0ef220eca1b0ca2222c39a8584881b) (ReplayFast.packedGroup 6 0x30640ec85ab026a30b422e8027194e0db4054895b01fa34cc69d83d3143e28841bf86ab07fa002c2db824b07861724015802501a228643d4822d013e360c6c68da70bae288c00785191cfe38546e1881108ca25a42d0861f1b7a097c1c884531c3a12cc71b85f30b2e366426288a8813f289404f8a1481fb068450b800f036628643d4831301ce1fdc388874481cf0f1418940a98ea20b042f08c66808f26843918442804f136c4a88036801f009c6c281a1194e30640ec8a17033616ac1b684db185a11744a888b712b6002c2db824b006e0fd41cb802b142a00945128a23013e03442a3800f1cfe370c25988271b32011c3e38609123a244c1b8404788ca34f46c28a23144a0ce47148e151442351c34184a71a9e36342218da7015236842eb8235106e177c2298e351c921cdc1ba8e1d07220f246db8dad1b5e202447282d10c8e26aa01bc4db194e28642f08c7d005332141c54027896630640ec8a17033616ac1b684db185a2e6422e8951116e002c2db81a1194e256c1258a15001e39fc51283391c523854012802b026a00a40d08a17004e286c2f08a188053287c699809f0786360c1cb84c51b3217445108d4706fe22844d08da51b7608d42ef8029142e136c60c81d90b5630b422e8951194e28641168347071500a63558d8d1b4236dc12f84531c6a392439b83751c3a370c1c84027804a06840148a1701a22894007803714321ea44848a15004e06cc09a82e7008e0eec0738a21080e053c13e839b080a09a43ec8900808f285c3d48a25059e288450b87a91212101c0a7897f04fa0c3c4338601073620cc02340f78b760862023c405120100de20d8a15113e0f041d680df1442101c0a7827c802f219c136400f942e06840ce8c1903b2285c0cd85ab06da136c616845d12a222dc00585b70342329c4ad824b142a03440148027004a00ac09a800f13a22862007cba90de2156c43e8b99142a289420d8a1709b6329c60c8011001e06cc00b83f5051e1f2c3e384651a7a0f4c2e48a210fde053c16f8d9904fa06bc02381090006101404a80371a7a370c43e80f701ca285451283391c5238544848a231b0a28642a382d113420a0469888651b4a120c6c685d70152368440888371b6e177c22983911c6a3874724837508fa0cb411389450b5203f42d240f7904e240201bca1f013e190425f8267144614ac23c82cb143e06d430581ab0a5600dc07b42cb83a6212c1a187890c720c141488308851f02ac50c419d9436178450c40fd84b6351c48a40d1942e06840148025005606cc09a8a270c5a0b9c35e8a1b0c5e1e843cd80d114421f2c50a82df0f721f240ce8a2710fa285450b860b144a18c40e980fd0d8a0b2c50c419d8c1606b451084e7144e21f450a8a250c62208c49986a7033a12ec14f840514320a3c4804649880a0a7a318c09f1446262450c462f944e1c4c50c414f89ce053a316ca170f522862068c0d10c161e6a116c609045909160048244808f02cc023462b9062101447c462583f6319c16046218a1a1c721dccd3b0771119650a86f117322ea46538a1709b6306450c84650bc231f202ac25100a90a0650b87a9050104e60078617027111ee69e847a80a7014c30b461f8c3e0f2214aca150ef602d414a45e78de2140c4e68c8518320d721ffc3ff143e0dfc51040e581ca28822e4c5c90839173e19085ab1835120661684808b97110c2e4cd471a9d02c6049805904fa02c41d545b5817606aa0eaca1f06ee07522c9c1a1009512de2bf841b096d16062b786c70ad912ee209814f081206bc0aa840709761c4c50c432186422564476887908b90e2e632838b143115ee4a48582871721841c584cb18fa25222b5c7050f3d05ae2f3816a8a33002444c451384ce00f431345039832073227fcc1906bd07ae0d781eb01b913de50d861713c1102e107840a830f289c108840c830b06140c3850a85570db43a842438556090c048823889af289c2bf85328957286c3e084aa88a302542f78a1b0562082c228444b889629fc22344d5915a026c3ba44cd990a273225ac15d092a12ea24bc8731325121e6538a171832178426d81d9034e0aca0e6c1cd12b223b443c89a28903087c61a88ed0b56306c4d142b386ca0db42db875105650b6e41882da838b087c0e244439ad623da21acd6b132110766b585ce87fb35a44c843f590a215ea1e9c8511aa90f0e427857a8773213c6aa422b993a08aa1c5cc9d126d0e0e1c18c7287130e0c63a400b8706002a0ebc1d718e50db60eb8c7486cb075c005435f8716164a1aec38b18e10c863eb84b485e31f5c2da41cd839a12d2170c35d143d05d6266817485a30c7c2e542838506144a154c70505a103460688a2684a71c3c24b422585060892117c12705c1085633287b90f4e1e8a0fec2f1143d05be0b78a1481770c8405d4133823e04ca0f2c4ff144d071e1b28a1e829706440a5417f97321f5c2da81d718320aa40e38215142e07f469987a903ca1c1463e87d718320aa42da81d7038e31d43a889810e5205fc3c987110e1e1e54129835e842b2ea4378838b042a08bc4c0435f87b61452129c849108e148a0f2ca170f8e1824319417f9732027450b87a90cca0b9a04ecca70fae16d40eb8ba902fe1bc404e81c704a60794382895b042a0e2c3cf8c1a868f30b450b8c1909b60c5e5d486f108b1))))) (q (q (q (ReplayFast.packedGroup 6 0x6960ee8602810f351c63d8ba9043e286c26583650e0a289419c8e290de21ea46c28e1504a2021c263857118ca0694376877303ae27540c9864703f60ec40e285c703fe31bc2e6812d097a0e5c27288a1034717444d088110cf6046e2ef8837124d041e51287a914361c1407e8a210ce6288c5138547077a041c044816f021a0cfc12e836a820f28945118a270a8e105450d86eb0f5219cc4bf8a2100b21c1407e89b9020e101419a80950a99041e5128a23144e151c20a8a1b0dd61ea4339882712fe13d451080590e0a351c6cc80fd12da0b546988b991752087c3788e511b86361426e89010c1e182c487811b144a288c5138547077a351c63d8ba9043e286c26583650f521c145cc897f0ce6209c4b683391c521bc47288d851c2a05ec0d6863d020e064c0e2836d0716068c2e385c5072e077c50d8d85144609441da85711b5a1dcc2fd41df867e130c2e482291831041e6a38a1b0e0a2ea410f86f1144a288c51385470f5236141e78251010e131c2b881a50dda1dcc4ea81930c8e0ec40e2810703fe04b4272411b917e058c04a81930c8e046c19a81c5020e10240ef836113d90dae03583870f41010e204836b08d2054c0d780430281130e1658d3b0b26353c40885df0646080c0f185ad1c921f9441b867b0aee36bc6d088e5098517ee3238106865736bc4598a1b1b5e139445a87710ad90b5602c8673104e25fc27a8a27144a10543d48a2307de0bdc12f806d0f160cac2fd86290f52289c3398a25082a25fc195882709ea288c1f7825f00da17ec331822f04a21e2c1a380590a8e1c1426380fd03a20c1430282d5103220541dd88a30f42000c305874f07aa15c40b383b685ab209c27a8059144a10542fd81d1060a1c1433182f70a8e0cc443f82d48c53286c2ad840d080e0af407684950c2e0eec139827d020611cc019807106a2100c20081ed10851816382860f0f82188a2fdca2505ee151c1be833b09a90cc602c8a2512020cc442483050bb617ec0e842d58e0a289417b8827082a151c198887b0f7e059c0db860d0ae20b5437487a107aa1d344524331944a240445f8849012a176c08d840886572894511854707de0bdc12f806d065e0cac198847f09aa162c087804d00e207cc29245f588fa078a08dc10f009a046c2f5c3b30f961e822f2c0030b7610242ed45d588a6249a2dec3230cf6089c33081e287cb0ce422943e19c3a16ca1efcdad1b5e077c1f283df07c116de2c98da1102215dc2ef883709be1f941138e490b5a0e0a2d2c5a51c8d114e22985e48b67114c71b45b19b4e36f22c9cda50ba915de6d28dbc86cb0d942de400b801616f22b4c3650b6d141e00585b689bf39f42fa43919cfa16ca1c1ce7d0b610c8e73f85f4843b39fc2d941e39cfe16c20c4c8f9031223ea0d4c1e30706076461a845d11da31bc45b895b114226846d28dbb106e114c71a8c8510c234ec6a789571b1a36846db83911c3a38c4725847d128a002c2db85c707860e5c2e888110bd60cb410e83231d510046008860481c706a4071446b8ad206b209ac70f0269072626f81c880c7018c50d406d80da288a041c08314351166209850688970d7422c44338aee10ca095c12b14310ca619485928487090c50d440b8896289205dc40b1435003600680ba8267183c0994047808e28821aec32106b9035e06b846a8c3f289c435842d130e20641dd426d975230640e68b99045209b2300c7ab12f61442083ce7f1436132c63d83650b7a0db40fd85c70b9a0e5c08389a1114212f46328c6e8237043c026811a877713c41dd45f3851a19720e2c1c512b116fe1df884a84d31f2c134442b872e174a092c42b024914063bb850080c7024c031827081af206406b823c8a9b1b24255450194361c14280423f826608fa266c609016e0b7a20cc297120e240220bc425024a0574276807f13a60e320cdc05903360ca431440158c1e1efc00a4207882e106410385be81c7038c50d44bd943631ec26584cc864b287c17b8324886712f42a683f305250a3e4e684cb051d04e62198138848320f412080ea82e705cc13345ed8cfe08b22bdc57b0d55175e63282248b0f19cc4be812082571ea409581310b0d172e33f823a8047008c01080e4825304a409583fe825f04bc09883fe8033006400d80e48b93286c2658c7b12a232142c18c65129109ce38a80b704e6228a2d4ca1b0e0a17a43b985808b2f1dec08d40078f4a1edc3b7800685fb39fc17e458d806a095a295c59b1b19140633e82cc89f31c4c513402998fa00a225dc21f055630641ae828e8093012427c41b183ea06c2253c673028d110e11584cb139908ae4a8822a87af10b46c283971cfa10b40838d8513410f264ab8434864f0c9c36b43c1816e14343cd43bb93b6030a1c5cc65058109b61a1835d190908ae63e8c8504da08aa036c2f70a8e01b21b8c5b5068f288c1f78085045d011e34180468687064c1c542cb9a760b2a187cdad1b5e091c1f283df0a010c265118a1f05ee097c07d81cb00da1faa014c95100510b3e4a8899c85970f4c2e5428f98fa3214115819304db31944a442698f8601a212fca2305ee151c1eb422f94460bdc2a383ce84331434653419d8f8a1edc2f641358c7a08ba07ec50d016e228a041c20b0105034651284210a6d027e1f88900804b12fc36d858d12d9003e0d08a170336) (q (ReplayFast.packedGroup 6 0x12f4450408780061ea46d684e5073a18fc0ee80de8057016451282f7010e0df401e810f00e21bfc06784050055021e2788a2507760b4c40c833b065e198c198402b90922402003ca27144a10545118007143e0fbc17b806d068e00ac2ad840d041e28841dd82d70e8100ae5d4821f144a001c50f8c6503ae289c51183ef045e09440bf8d33067238a47288dc30f52361470a8a1b18f607ec38284cb098e3664510837f183208a40e68c6f097a32141e183971a8e22844d085931022177c191822703c616b472487e5106e19ec2bb84e51b42184c2bd8d8c800f289c512867314461ea44bf89b9000e103410587150d9a1e82003ca250ce625fc413896d144201645118a270a8e1ea450d870501fa001c1f885150c1e00ac08686ff08f21efc0b480870bc100ae413800707e214543078a250f5219cc4bf8a2114361c146a38d9918f62ea410f84cb06ca03f44b682d51a622e6419c8e290de239446e18d851c2a064c0e2836d0716171c01580030036006408785170dfe0e5c23c87bf02d20cac2e888110bbe0c8c11381e30b5a39243f288370cf6268445084bd06ba3062015c007104e28943d48a270ce610544bf89b91442286c38280fd077600ac23c887b103225b416a8d3118f62ea410f84cb06ca2e643788193038a0db41c585c707e21454305860f1b320ce47148e511b86361470a8c650dd231bc12384bd01d1021e50d88150f1e11241d94039839a3062015c3bb1032016419a80950a99001e51287a9144e19cc413897f09ea288450d87051b3203f44b682d51a622e643788ba91b86288c2a38d85015a00ac1838193010e001c339897f1372209c4b68a2105aa34c463d8ba9043e286c2658365144a2e6437887a90e0a03f40568193038a0db41c585c71a8e366419c8e291ca2370c6c28e1504a231942638c6f097a171445083970072000c00c84e5034500e64508d99144e289420a83391c5239446c28e150776206401c8a2712fe19cc05f8a22807336b42e888110bbe0c8c11381e30b5a39243f288370cf626842d48646800f0cfc1e78355011e00e45128a23144e151c1e78355067e34c463d821f1436132c1b28b99032607141b6838b0b8e105419c8e291ca2361470a83bb1032041c413897f1b5e091c003890f0285041e07484bd18ca31ba074cd470b8a22841cb85d11022177c191822703c616b472487e5106e19ec4d085a90c8d023e63d8ba9043e286c2658365144a1bc40e2836d0716171c6a38d99067238a47288e150bce17141cb84c30b9208a460c4087944a1ea45138673104e25fc27a8a2100b2286c3828a230a8e03f4056802b060e1b5c4b682d5082a023c339897f1372209c4b68a2105aa34c450d8a2517321ea438280fd015a289c27a80590056366420a8e511b8603a45cc897f0ce6209c4b68e511b8605ec15d84dd120205e4487863d010d03a60b184050dfe0cd40878095077620642a6408f867e0f3c1aa808f00b219cc413897f09ea1ea4512830502f60aec26e8179036e18f40d2408f811e101437f8335021e09f404a83bb0376206446188e5000e243c31a408f8f521c1407e882712fe19cc48083b7121e07fc003c67312fe26e44138a250a8e06bc0dd83d50b76134c0c6814502c2001c4cb808e815b01645118089021a0cfc021c06b0bd6203a015c043144a1ea45138673104e25fc27a8a2114361c1407e89b912da0b54511854700560f3c1aa82f5015a00e402c8a25082a0eec20481af1032054c2348361066a02542a640ad8ce625fc413896d14420b546988c7b1752087c50d84cb06ca28945cc86f10086370c6cc802b032607141b6838b0b8e0cfc6a383391c5239446c28e150bce17141cb84c30b9230641144039821e00e406f8263008a228c478851e805728943d48a270ce6209c4bf8a2114361c146a38d9918f62ea410f84cb06ca26e44b682d51a622e6419c8e290de239446e18d851c2a094463284c703ae07ec2e3802b0006006c0c9801909ca145c0e2839718de174425e8811020d00ae511808510fe28943d48673104e25fc27a80590e0a03f420a8547081202fc1d78141015a06bc30281530f7e059c23481b703d60d840d586ff066a00ac07481da820f22842ef89a10b7902fe51284090f5210542a383b5088e162c35d8524808728943d48a1b0e0a03f451086731446041c021808902de043419f826306d5010e51287a9144e19cc4bf8a2100b2286c38280fd1372105402184050dfe0cd40878095077620642a64043876228943d48a270ce6209c4bf84f51442016450d870501fa10545118547060a02fc20286ff021e010a05fc97f0ce6209c4b6817b060a28943d48a2709ea28846cc82d51a622e6420a8e511b86288c2a384dd120205e448781b70c7a021c43a80bf03490ec651287a9144e19cc413897f09ea288450d870501fa25b416a8d31173210547288dc31446151c48083b702c60cfc43a81ff00b20eec20481af1032054c45f8469012a0d8419a41ff8006043c1ea80df008a05b20b1ca1b076e351c6cc8c7b1752087c2658365144e289420a83391c521bc451185471b0a385412884c718ca075c0fd85c703be36b40c981c518de12f42e288a1072e174440885df0646089c0f185ad1c921f9441b867b059626844d683ff194e20540b141df944a0ed42f283d4834b069420489ed035d) (ReplayFast.packedGroup 6 0xfa4047842707e20b4450f882712fe286c38287a901fa106c1b480cf010a0012067c5e11435021e0038a21144a288c513854705a2286c50f87a90e0a03f404382ef05ea015c0d780850bc1021e0038a21144a288c513854705a234c463d8ba9043e286c26583650de2287c5cc803906da0e2c2e387a90e0a366407e83391c52106c6e18d851c2a0ebc1e7842718ca094463784c7183212f464281df06be0f0c6d78583072e174469d82cb102219ec2ef88370fca392410e822703c611f41ba8e1d0ebe36846c688650b32329c2bf883b087e09740cd86ef010d025e31e8524800b28941dd81af103200142d481b0811f01642748a250836276c04d855109460ab43934085944e15fc194843080af25fc02c8a2514361c143d480fd09d2106c4ed815308ee20642a8855708d2014c200836106b2015c042808f0b16025c291833704ca1a242f0408f8616128c15684b903ce076a02bc15309d2274c3e087a1056a052c25b805703ce12e2029c059144a1bfc19a81130222025425c830b0b16037435884aa8057288c1f7822e800f2894511800700e6286c51386090c32247420687f9105e20b42e1876a800f28945118a270a8e1ea400384a1143e0fbc17b802b011201b408683cd110201ac510805901d21c3c38887051096286c15e83ab02021014256402b9446001c2508a1f07de289c512808f143601fc029888107262884063883101aa10840158743019e099a029c08f1436289c511807f000e128450f83ef0ce61ea4512825f1442014c1fc8121106220bc41680f1085e1262078ca1f144a288c17b83ef0e82170c50d8a251446289c2a384090ab6102c29a858b0f421adc29240e98ce603f42f5810881ab20b44178831094228941c98a1b00fe287c17b83ef0ce6151c3d484af07f2033c133834d0e86183413586170b1618f40ab85491306065412b40cf944a1ea4417882d0b86128450f80cb11461fdc24c40cb829616d2063c059057a288c03f8a250942287c17b83ef0ce6151c09086db0056014c25783cd150a0d1406380cb0a12040c3fb862a80a7289450f82f707de151c029408f944a288c00384a1143e0bdc1f78673144e151c3d487050d5e033c1ca8393144203541fc8121106220b44c180190e82163412885b5079a108c0a5808e81ab288c51287a90e0a287c17b83ef0ce6151c01584af08fe026c542858b068a073c01e84d5035e0f3400282510ae21dcc36040cf8d5e1c145128a230942287c17b83ef0ce6151c117825f068e0944510801902421b6c029408f84ce06bc1a680f1010f01142ed405380561354026c03d06fa0d12015ca1f05ee10bc211842103921e1200cc9830f5e212a003c673144a288c51385470f52001c1c9801902ba156c15e80530032289c5118007072619cc3d4802b012203a4047402b944e00642ad815d144a1054339882712fe13d406a849508ee09f4003888108120134015867312fe26e43d480b70a1a1b343ce402b873611e451187a9144e001c00c8a21144a1054339882712fe13d424a8409009a11dc072855b02ba03540c98ba9043e1bc45cc803906da15a413e82c91b32220419c8e291ca2370c6c28e15073610141ac89011a8e021c60c822906ba22dc015824b0b8a0e5c2e888110bbe0c8c11381e30b5a39243f288370cf626844508d31007a2124067807080a7287c1f782f701ea02240868091079a03a40848053029103d65128a23143e0bdc1f78a270726151c0a080b70a1a0f04074879d0e1e1c4407a884b020e006c01e805114422a141a283f90d9a25ba0a0ca251446287c17b83ef144e156c20a8a2109e2101c44280c30e820d8414f4107944a105420482d3092a0fe427a40e9816602dc286880709ed023e2478a2080570a3c632899c8033001c3398e511b8628945118a270a8e1ea450d870501fa288402c808f144228943d48a1b0e0a03f45118a27000e2204339854712fe209c06d80190372022408686ff080a11e43fc80df008a148c0b6840f0c7a05e40bd8177076e0f9c1e683410a16061421e40198ce625fc4dc88271442016451287a914361c1407e80071102289c20a801908f21bfc19a810f012a0eec40c854c80332ea410f803906da07ec413897f144231ec50d84cb06ca28943d4870501fa288c51380071b32220420a83391c5219cc7288dc30a8e361470a8d47005634c42e380e9003600640878517072e021c2e888110bbe0c8c11381e30b5a39243f288370cf6268445084bd18ca31ba074cba9043e2e6401c836d03f631ec50d84cb06ca288c3d48a25144e151c3398415000e220438280fd144225fc413802b1a62171c6a38d99067238a47288dc31b0a38541dd88190a36179c1e188a1072e03a41cc8dad0ba2204417e89a10b52191a074ca230f52289451385470ce610544bf84091372111c2c586bb01b9023e50f83ef05ee3064114808f01120434021408f944a289c20a8a23072a286c3828a1f07de0bdc05f8d331a8e36140bf837f0b9a0e5c5d4821f183207341b681fb144a288c17b8a1b0e0a289c6cc8415067238a42a38e1507761024169851b0aa2155c20584c909a20fe42c5877b027e149437f824708021744421881103de0bf461f89a112a2023a021c043079902fe50f805909e20df401e8741021e01c41a282d70dfe07b42688159080610041b084c0811f))) (q (ReplayFast.packedGroup 6 0xbc51081c7006500be0208a1e803728940038a1f003212fc002841300260ad42868a2305ee0fbc43e8a1b06de14dc04d847504fa2884168880f0112014a00cc013056a001c50f80050e26289400c815d003610bc20a86f5040e0034510401b803219cc00982b5144a14345118007143e0bdc1f780050e2621f43d48a2105be00e42788585003600ba01cc3bb08121c0422684c909a200ce16f84f100b20eec20488190aaa158403a823c8033004c5128a23000e287c002871310fa1ea450d89e706de015c51080391752087c0038a23144a001443e8a1b00ae288460c81cd06da07ec38982290026287c1bf836f13ce394428682551a66098413c83ed1a8e17346cc806502e224cc49a817900660fe46e18019021e0dfc3398e51144a1ea408684090816162c09f824707ae228425e8951032500ce6cc8ba9043e0db40fd837f00b2289450d805706de0bdc29b809b08e211d413e86210806370c0c98951097a22841eb88090fd200cc13380a68073019c27880590ce60ad45128a2305ee0fbc214803907f201541098159069100e62788059056a1c9c50d8a250a1a14dc23a827d0c42203c2028095007216040c1800308ad019e0b88933126a05e42e54055801a288c13583708033188420288ff11f2015400c406583220034511842904d60d1c0ca4057885e105439f403994460b4c11883cd07ce0f3c01c81590a42019c4644039944a14dc23a809b04fa288c11882d3079a0f3c035870704d5004e5128a23000e287c17b83ef000a1c4c43e87a90026104c2748039057a288418f858509c6072c26682d10872059201cc5e11435004e6538a25067238a45118007143e0bdc002825507de34cc5d4821f0de21c4c43e87a91b0a3854728867301fa0be400987cb173200e41b6805714420b7c60c8d9906ba22dc4ad83c3072e019420a873f18fa09b41658dc30b6e1aac6c6406589e212d42c28477005e102202bc5e1143500be05880be800f00140168a21000e13b451280050e26104c43e87a91446015c15e815d0cca0f04032819708660c0c1c68077053e07b401784050802025432e80d680cb00143d4871309c6182c33287a10d6e037431e83db0d9a25fc032407785be161402c83bb081206bc40c8555047a07a403ac3050b2d0196009897480af25fc0028a1b13ce16a43d483a9070a183c305804582ea074c24487fd0631004e389803501d6182c0e94007800a1c4c339897f053a26e41e5893502f21b3431140058f52288c5128a270a8e001c20d80050c12011450f83ef097e0f641928057144213b418f8673061212bc1ca839304d6274c009861702ae12dc3ce851b04d1015e0398a1a808b00140038a270f5201142bf87de808b01140038005144a288c44f8881019901160028073143500165138a25000e106c51185470f52288402c80751446289c0038a2100ae0014022871100ca19943d48313078a04cc35c807c80cb01143888a251446289c00380050836151c106806480eb287c1f784bf05ee22bc1ec8921063e07f418484af04fa0e541c9826b0112004c03b807b079a146c03a806b01d21c1411b40658626019449584a70d9608fa022ca271446015c0038a21000a02143328a250f52106c4bf80651146188c35b80dd081e162c022861d033609aa042ca2514461ea4513800700ae001420d854711ce15fc03284e280fb0e4c06e858b027209ac4bf819b008a103a032c7f70625015e50d800512fe209c1548590806f0d7401b4041807a0a143b3403b83c6089a002c673000900ce187800307bd00165138a25000e106c51185470f52001426b8a21024a105c2f086e7006600ec048848f016613da01dc2d1143e105c092841b0ab60eec01d80dd0336162c09c826a8067289c03f812513a6156c15e841b081a061c38a875d0c2e0f042668064800b289c5128a230a8e1ea450d8705000a00cc044810d1442016402b88810e0a010202bca1f07de0bdc074805380d60f32020c059021a288c04481b9144a289c2a387a901fa03a44bf88270dfe0254035840508f20f3406f81f506aa0bdc022850b081e05840c04033800e28945118a270a8e28841688a1f00b200141c9839513a6286c38284e90f5203f402983a1074a0bd402b827d035e03a437f80df008203e401981db02b209aa029c007144a288c513854714420b446988c7b1752087c50d84cb06ca1bc450f803906da07ec2e38b9912fe1ea402c800507260e544e98d9909d20ce4714841b1b86361470a8c1906ba12f402983c3059634ec1cb85931022177c03e82b503ea1c9c24189bb0cf620dc3f28e49043a089c0f1847d06ea38743af8da11b1a255c6a38d4e80fb178450d40658d2a0eea029cc7b190a286c26586f11752160c63284fe8057164c6d088110b62046a002ca1b0e0a001c5128a23144e151c3d480fd144201640028089021a02b401586ff01d20fc450f8405011a0194035897f104e027c1aa82ef00fa21ec28f8179008a06dc0cd81aa800b288402c8a2514361c143d480fd000e288c513854705a2287c4bf8827010e0fc428a860f000a0d5417a855d0a3e011404283e907e628942a382d1143e286c38284e908361ea400d89db02a611dc40c85510aae11a4029835908f21efc31e81eb066e0a542f0408584fa06bc06486ff00e211e40f980970f7d00165138a250a8e) (q (ReplayFast.packedGroup 6 0x166c21a40cf8b36363a065c9571b1d032606c8a14818f085c51040878e0a021a028c051144900563fb801480cb019432040bf862e2ea4378835c800b25f400240b3932e1412037ca1b0122203c0378270816313f451340258cfe13ec01286c5109a212a056c75308b1029e632858e801338a419c85df0fca3664004404d944e074c026409f86ba3212028ce290672177c028401d8ebe0074042408f944610542ad82990621023650d85e90ee60b62043c9f10ca61f0429440858b420f4203ec4550b6101ee50d81ad0e361934166407794420c0418e81d080eb21f44f3819880e30d2c5104067881211bc0d74065943e12fc18f82f306ee0d3a030c67f12ee263c4dc40598326163a028ca251c2a0ce4028405785e2173a02ac3890ea1014e1be835080a338747248375072211f41c18226809b289c4f38a2710fa0792021c2f714490106513887d12520a8201cc383044d00de2a182928067247443385f08057306419040219ca216b200fce4908f9006e0268a1e80330aac17140138c0e17fa008c87d11021032004ce491b4208743af82031c3a0022006c4151449001648587b30a21000e50b8003000a01845104003942e0014001891d0c120314416882f0b861daa001c0050006288402c800d091e185404882bd016e040431b882d105e095c50b400d94361c145108003021a001450b87a90ce603f437f8405001a00e4009400d9442001450b87a90006043450d870501fa19cc37f840508c6287c1bf817f1a662ea410f8c19039a0db40fd805901d2366404683bf0dba370c010801f0de239442628e151a8e00642e6882f1096190c0db8b9906ba12f445089c90ba2204400688370cf626846c183ef00221502006ce15144a38a419c85d4800700144338a250006289c36e82c5085a151450d842f103205742708a210c3e276c27886a1021e117c239801b080a0d9c1208a16800700145128a170f5219cc51080590006128450f802b057a00cc2028101012a024c0f88037106223d4416882f0072212c3ae85c313be0f140db863d109a0f0437f800d06ce16d40af81110226108416d82ed049208dc2ac85531086026c252837b099d00de6e18e15144200ac6cc8005098a285c00184a1143e0dfc0bf80331a8e173469986f1175230640e6886704522e6402c82bd080a04040498041097622844e485d1102231f424e86db05d639445128339130e045c17f845b060222b46c189a10cf620dc2298323044e078c2d68e490b6638743af8da11b1a1aac136803704320e3c065827c8083025402087f70a11010624e89790b0e246c48b867d13e21c1433988670c4614c40ce8297090a07044618939127e21a2019ca17000600cc020860b0fee04d44c14041800a285c0018033007219cc3d4802b10ce23fc3ae8041012a2782020c7a910ce07c415b884b1122224c0a64039905e20b41df88168067285c001800510ce031448087f710d21fdc433894b129a253c464884d111e0052009c0c50c161abc009402f944a151c257402b8006288402c8a170ce61ea40028a1b0e0a0efc4f886af078216fc2c3849d12f2004c202891712360cd433e80950ada15bc071819d052e12140e08941127621a2009c867018a240430787f702f211ac401888f076d000e5108ba91832073450b821f0de2394400284c510ce38545128e290672261c2788013110a101c076815d0ab6125418280e5035e09f46cc84e108e600ac00180590ce61ea400288670e0a0f0437f80e9080a0254463812b052100ae63e82ab1b86351c00d8405053e188405b821901d625844ad82b31a66171445089c90ba209b44088d3b0d56177c6a784350b79004e5108005144a219c4c383391c522ea410f8c19039a0db450b86730f5239442628e15143631ec0fd8705099608a41e08d991a8e370c0098a1f1a6605fc1bf85cd005e101437f810f0222044c1dd8409032615442ab8951108612f464288ad114231946c189c9129226842c186ab0a1e363428e802a805f28845128a1b0026287c1bf8d4702fe17346998dc31b3200141df84cb1752087c60c81cd06da07ec63d83391c521bc472884c51c2a0064417864317320d7425e8c85114227242e888110bbe0c8c11381e30b5a39243f288370cf60ff4355858318ca0d7a00dc2bd00b2118c50f835b007a01c40f6801b143e100c200836114620fdc313401b853e014441884ac8033287c1bf8d4702fe17346998dc31b32001450d83bf09962ea410f81cd06da07ec63d8a25067238a43788e51098a38540628b990c1e0d7432184bd190a22844e485d11022177c191822703c616b472487e5106e19ec1fe86ab0b0631941af4013942e19cc3d48a1b0e0a0f040028a2510ce261c02c8463080a1bfc19a810f012a0eec40c8a1b0e0a285c339897f0a9a26e2002c005142d00261ba85f4800f0b3432284770eed0016002854f000a1c4c43e87a9144628940038a1f07de004c20f8a21001228942098a25143e0c7c25f81d500b2288c17b83ef013612bc339827d01120f0402140098032001400981230e2621f43398929022a1bcc1618009138a270c31185310f8a0a5c2ff87ed11fe17bc0c582b6803324a408a80fd143601fc00482bd05be03ac063800d106210841a984ae802728945118007143e0bdc1f7800510fa004c28682b50032104c0cb84330036) (ReplayFast.packedGroup 6 0x1854051829f080a118a005c7a9104e2424304858908c21d1c43885c2800f287c00f8003144e00245118d831a62370c6168a1b18f6132c38287c100162e6402b802b0c4a171c04c8e29082a0ce403d8c1b08ba13142f183a9000e351c5d485cd0de2385404f89cd11422684028407b94361f04382867f143e209c511897f0c6626e44cb886700f5026600f8a1f104e002451189090a121fdc28a405998ca088c16586a90cf6016409a401f943e209c5128a27003e287c0048a231212143420d88671202162447d84050c1e182c158810514420d9c04c8a1701ce287a04cc4070ab6034a00fca250012288c433801e80b314ac02c401f943e209c513841b000630b450d84cb18f6002c3e08705143e002451189091b0634c46e1858917322ea402b802b04021bc4312809f0b8e27341e180a71c520ce46cc84c50752001c3458d471142268433d8837089e177c04c85830d521c846d0875f04b2045c11381e3003e391470a869e8133319404c407b8752182c3078a1b0f82287c5118909086e25fc06187f30fe205e403d825301fe1952061ca1f02860dca053ca1f0012288c48489010006286c3e0870507520c544f888bb050e1fcc3f8866f010d028e334897f082a1964053896e8023285c2dd86e30cd60042028c42b1022177c084822703c600843f288371b3219ea022c615018500260228041008a0024389887d143e285c0e180a300a22882051c061104e02c40bd87b9052e152a028ca1f00121cbc06383030c2a139c0018045144a1c4c2098433056234c46168ba90902058460c89a302be285c26d80d70b8e070c3d4866505021bc4286887d104e02c44bf8b9901ee351c22584e508860f0c0518a251b321c4c2098e151c5221f46e1860f0c1626240e98d850dea0a0c165868b10321aa433d88110fde20dc07280508147137410a87810312246c2be8297067a0d9c06e81bf0d4e16e404681d30aaa1a8c3bd873d0146203a063ca170f5219940228a1b0476183c305804c808b287c0048045005a285a022ca1f00121cbc3898a17008a156c5128415018e002450f872f008a28942ad807f0562082c286857f07f602e43a98289051a2884219857f082a101c30a8303029e06bc194829f02da100432e8080818f209c0bd8a2104f61e3c30a84f30f02030e1b3808c808b287c004828114361c4c4f387c10c8a285c3d485650c1e182c50b897f008902ce08580c711d2168c12740a789e602363f780c280a31c84028401182de285a004ca1f002200242508a168013060400440119a62000c6168a1f001206045cc816300ae0bc40468a1f144e00240c08a25041600440668e1509961bc45d48d990672000c6168b9902c600ac7148d311b86285c60c828109b6036405f8a211a8e171c4e684070c2a145c45089bb0202175c354408d8556171c513820b144a004406686f104022ea46cc83391c52370c50b8c190502136c141822b1442351c35488a10786101c4dd8e150201002650f80091436285c1548312800f288450d8129000d00266988003185a286c2658c7b0016287c5cc802b00ae18942e38e290f821c141d48a271b86285c60c84db00e625fc006845d12622ea407b84430de20f0c2ca85830772289470a83391b3204bc0018a1f142e25fc07b8a251b32289c70a8b9900ae30b4015862509b6306422e8c7b1262110c6988a1b099601cc5d486f10b2a160c1dc800b0b8e0f0c1d484e50f821c1400680b31b8615fc6a386a901da20440538d85086e00240018a1709b6306450d84cb18f630b4632858e8013288404680d511d2033c0658008814f286c2658c7b059619ec41b8009014e0502097ca211a8e1aa40808007825e26ec1ff865b000d0606513842509ad05ee31982a502ef182c30781d280a336843f2875f00a105c65d48481185a080404fc09f0dee24c20b7c5bb0a59005e484801680470f2401180d481ef03dc50b408d8752356c6ae85dd13760ffc42f84770a0202320b6c54704d6158a0b4ca270342067c1358327087d059e2408c2d142e306426d89a312610596262886e827f289c439853c8237078c09f811a82c700ac28341618712141a015c02b0711057e281838882bb3664065412d8cf601f4262812c8197032c03e8da104dd048e091875e82b3246c17d41579206159a01dc3c91a6625a4067803a82a720c41f141498bbe20dc0a4414b902220dc01c41498fca0424010814583c6089a091c0cb1b4104061e48101024a20446c285df098a048a01dc07d106e04046d08811003a00ea083c1071449050623d852a820f3854083413f8672391201cc7e508a600e209acda1106e1d7c083c3e107ca042409a82268073041c0108038827325c44b7882f078904d60f18339004100ee22983e10075008e011812f049904ce3e385c30c4504c66cc8da0824b0f2439080f900fa0492096cd850e4104ae722811a81f3366407c4125902220dc09241238cf6042441b8123044d04963f284530077045c010803a82471f9401081e2806704b409880328243392c10e411b9c9611f208bce4904390456724832c8043392401041139c3a169a088cd3d07a5043672889468213394419141079ca2137a081ce510b5d04064e4859281f310742c940f5872e164a078c9c90ba103b620e85d081d327242e940e3883a174a06cc35d116d035e4a888b681ab)))) (q (q (ReplayFast.packedGroup 6 0x7640d3838901ae08ac2e28e151b86366407a8811002220dc33d812d1b5a36bc47288df008e285c140897f0911011e69986a917320a0a01fc9a303b2069c1c480d70456011c5cc82828073289443e801f1446271c24d87010019007e273831f144a104c25f804305a2014c0c7801e806f18542ad8415006e02d401e808d053e100c2008361014a17cc236401b944a105401b897f07f202d451180390a8e0bdc3d6801b013611d4204827d01120f3403583dd054e203a01ec55b082a1fbc289808c8073288c17b854707de105401b83f9103a006c456809b113611cc03680890a5e14841e688d90da201ac1ee807504720a8c50d4033944610a42bf80ad072a0d1a00ace15002338a419c8038801b104c27387ef011a0a7c202847913260192005c3c901f204b40a54009811217dc06f87b5007d000650b80090f8e1824000807312261dac50d870f0e22212c48e87f9081a2892004c0070002288433f8a27085202d41f78a250a8e1054004820b00fe18542ad8533081a09e41318a1700621ea40d5815b027a289417b80a50812019c0d785db15060c6c1ce80c88013351c003817f000630b45d4815f03f6286c2658c7b0de228845cc8171139a306450b84db0b2a160c1fa8009017e38a45128d99067238541bf8dc30d0604044a18c650b1d002600380011442002c51240018002002408f8609024e04cc50b4009944600043048009105e20b413a4009923a0312000ca17144e00345128009104e288c2628d47000e05fc510837f0b9a360c00a8d990d1634cc19c80011c52370c70a88110bbe042411381e300421f9441b867b134222845cc800309b62ea42408c2d02be080406b844318ca0b3a004c339000e289c008863d0f520054019855b0cfe00f42798a210c2a02346cc80450dce0024292403d800219fc4b783391b320022008ca27001a28945118867000200cc15880b5002a289c2ad8007002213cc5108615080e1614046807b04ce09f401e829f101e025404981f1109611e402886268023000c0038a23002a36643d484db098a00045d484811c52360c0bf8c2d0022366419c80010cfe260c4b780088023172c5108d470021014616b83610bf100461bf805506721bc45d48e15173208041158c6500a23064112400992fe34cc70a8003185a001c5d484db0902288c5cc808f0402131400086f1002a38a46c1817f1b863064225844307861a2c40885df0212089c0f180210fca20dc33d82cb18ca0892000ca250066289c50b8001084a288c105857f0ab609dc3d480b5002a001c0a68a2109ce185422c8407029e02341308008800328940198a27142e1ea4212857f056202d400a855b0416288c003801100b200cc513820b0afe0a6c21280150ab6001c0bc80011442139c30a80ad08b2023402e82610c2101662e58a2100de028404340159446219c00a80130f52285a00aca1700062ea424086f1144619fc00a8a211a8e001c0bf837f0b9a13144ca8d831b8630b426d8005017e128463e8055144a3854699802b057e30640b3845d088622844d0842b1022016400a802b017e00cc1588a23144218542868a270ab6082c00381b50e2207c4319809508a2122c407808304660b5c02d40598272212c4bc80c5173210ec6cc805880b7043c038402b8c1e182c3fb8156802b288c4338015002606f200aca25144600cc5138425041615fc4338a1700b60ac42ad85390536001c01b802b0a7e288422c861501820c0c003831f097e0ac43fb8903002a05e41aa8001092602b40b980628183021c0aa8477051612a42754087863e12fc0ea80c100c9004e3048747123a0ae438780130fd9016e18987f712c100ae00186650f8200cc5118867132a1b64102813b00b600ac14889f1010e119c40082b1080a167201bc3f709a215d401b40bf8f821c14311860b0c1e1abc2b34033800e05fc0018a17183207642d58a1b099631ec61683890a76136c5cc8073017e08a422180330b060fd43788ba91c2a28946c18a231b860ea4262833914420dfc6cc868b102203647148d471446131450b84db1832360c61680470cf620dc22987e5022e089c0f1812b0d3e1d7c6d08721128631942c740d990ce1f0438286230c16183c33286850d5e0aa4043881710961702069c69f022e04ac0a240cd80360382063ca250a8e12bc09b842081871d040a9801a814f156c20a8409080e0234040826709e60b5c0d582dd0e85027e6168a171832136c22e8028802f25fc07b8016813331f46168c1902ce268c1a140519b86173402380f50cf6014200bc0171445023e0af8c65058101ee41384630c92028a022c10f008900463348a2312fe2424008863b011d015e6e18111134210ac40885df0212089c0f180210fca20dc43787211a8e250a028c8110291011601e837d1335002e18f84bf001500ce5d486f10b2900ae4f888670f9e2474019816a8017289c20d857f02d21be2004c03d04fd001e51280070e2600245118873138e287c02280070e26002451189c7143e002c5108827005501162af8827092e088444484050c1e182c4c381d30f2e1c6451084f3008a288c4e381d30922286a015c5e30c2a104c43989090e5a2404122840506ce139c00fc7010119002e50d80070012288c50f83bf1112183c3214007944a285c0038a270ab62884286801f143e209c0048a230016) (q (ReplayFast.packedGroup 6 0x22b4257861708b211cc12186de806717b4019403f9c520ce4069403d800202ac4e8803c8073289420d8a1f097e0c9423f807904d500de4698d991b41005600080151436178450b401d8f520afc01f40158002000c61685ed002a287c01c8a21173208046e1837f144a13141758ba90902087c378801d1b0605fc6998ca7142e11942f08019004e00dc23d852b1c2a256c1dc886f078603a441b82351b3225a4020cda10ebe0f841f2859f04b6044c090811b044d00c60078030807f238448c8616805b2ea46168ca7013200b201ec7cb05bd00e601c8015003a360c26280218002000c61685ed173208045d4815f090238a450f817f1a66329c50b84650152009c23d852b144a38544ad833907860b2c098842b10de234c11a87e508a600840818227021a391434f8dc30ebd00e60008003185a17b45d4815f090200542628a1f14420dfc714801d1b0605fc6998ca7142e1784054809912b60b2c1e1842b0072370c016872110de20dc2278a25067236642ef8da10ebe096408b822703c604ac70a869e8073000450b87a90bda19fc00a88671442139c50f8713138e02ac22087010c360f043e584cd144a0234006804512be260c3738096806f329c0af80a912b60b2c0138b990ec900b6232847a80531c4c33287a913a202ac1e08386803b00dc0008003005a26542f68039144e01fc6168ba902be120433f8a1f14420dfc1f7817f1a66329c50b8c1909b61ea42f0802b01520afc4d180291146289470a895b07721c4417b85470786159c09c884b018606cc1fc89cb01a2119404d87e908f603546cc80ed025a08d44b480cf019636840838dc3003900b601c802d0e2a1034512402d942e00e45138a1f144210a4000807f07de1ea42fe84e30f962894266802c807300541758015138e000438980391442009450b403985ca006c50b40258002287c1f780430156110400d87cb0c1628942668407082a151c01280cc806f000401e8715142e005401c87a9006e1034512403d8002285c510801500721ea401b8a2700fe287c18f85fd09c61f2c2668a1f07de289425f80c6807300545108001142e1ea433285e10072289c212855b143e054418f83ef045a00fc01c8a271442285c01e8715081a289201ec001143e139c18f83ef0bfa1f2c266803d144900fe0a3875d0f9602f405083c703c21d040d7809105be02ec293403980021c4c5108a1f142e110405587cb099a007a01bc7130a3204fa00dc1770881005600a8a270036000433f8a21143e288c1f78a170f5200dc4ca802b057e289445182f70a8e097c0368711018604e442583f91396135201bca23002a289c03f8a21143e0fbc2148a2500da00b6203840d04ce083c30b82d70e8500560008003185a006c2f68b9904022ea40af8481143e28841bf8d8502fe34cc6538a1708ca11040548027028211ec015895b05960ee403e83c301f225a40ae844f002a006c0008713142e00d4220860b03a600ac51080ab0f96133450f8a2300860fbc5128547082a009420380cc802b0054512401b943e288c1f78a21063e006c0168a2700fe289425f806d018d00ce2328140805b288c50f871310fa289417b84bf0826107c077401b943e288c1f78a210036289c51284250ab6139c50f831f14460bdc0e5806d0119006e50b8a1f144628840008713091a19fc3d480ab07821f2c16f801e8023250c0a089110e41002e03e823502ba0042003c04b01190006000800b000e07dc50b40078002002c00382eb1445001e50b8001001624a400d850910621264079855f000e0fbc50d8a210a9e0d5c30a8567036a031c020401b942e286c512800b000200b40038a2107de010c2a7861512521c4c25f8065082613bc04d400b8002285c3d4800b0b96183c30580370c86285c3d480010b96183c3058175105a074c332800714460fbc510801b12da00cc5124037942e002c3d485cb0c1e182c026400b944a011c50d800b0002000c50b854f144200e4262800704aa30b460c8ba91346076426d81a70712035c11585c51a8e18541bf855b016a1bc47148dc3067201ec6998e15007e001c0008a170a9e286c005855b144218540238415007202d403d84070cca0fbc021807f0a8e03341fc804f008a0a7c0248363006d013e21483ef014d00fe6c1803f085620442ef8d990cf620dc3f28021022a089c0868e450d3e1d7c6d087210d522e641414047942e002c50d80010a9e288430a855b04160ac405a80070c360c7c273857f03c20284038827d04ce013c4078077012602b45124039944a00e450b87a90006199400380010016153c5108a2307de006c0fa8c2d1832136c5d486f106fe286c6a38d85007e09544d181d9034e0e2406b822b0b8a156c7148dc30672101c2418d99085619ec41b85d90bbe38543f28021022a089c0868e450d3e1d7c6d08721008e34cc3548b990505011e000854f0c2a02d4389882702f6028c3c78781053d00e65118a1b0002285c2a78a210c2a1c4c00f80068017000c6168c190002285c2a78ba91346076426d81a70712035c115800704aa011c50d8a2110fa0b1c41e893312c634cc1e18a250e2602d430a8039067238541bf86f11c52370c6cc8d471142002c3548b990505011e0018c2d1832285c26d80010a9e2ea4378800714420dfc6c28a1b144a1c4c05a86150072351c01f82551346) (ReplayFast.packedGroup 5 0x20442ef86f109b631f45cc8c190b2a151c040815b08e201a463282d11a6211ec011812d106e351c3f280b3001d007613585270039005651188671326258420280b7099a0052007c123007d001e51284e7084a156c108861704e6003c16f8006802728942a384250ab605f40c3840d002612cc24f8273003b012c16f889a801b28942a38a21080e10942ad86f10002000c00587131a8e21f45cc8827144a366470a8dc309ce38a43e38ba90f8231f43e48ab90f9630b46538a1718320a0404c846509b61ea407581c3003603f424189bb099a1a9c00682d1011a3614698829f006623a4202859f010a240412d869f120e31942d288b90351005614f808c802710340c386d70c2d002e00a800b003a00040098a1b0bc2285a00eca270e26221c2084013942e0004001800b002638546998a1f02fe329c6168c1903b2136c0d3856b00aa256c1e187a90a320afc4ca8a2106fe19fc00a88810bda00ac0ac8ba9028e138c04c87b90e22010c1dc821b109625f46e1818904123664232803a802728946998001143e05fc6538003185a30640ec8a1709b6069c2b5805512b60f0c3d48015003e21dc2628dc3002600b404f84650772385406a80e31022156c000800b143e28843d480150062007470a84c50a3215ac1bf8021143e12fc20d831f07de0bdc07d83ad073e22b401782e906f202bc12185730af2046417040219b061c840b280371b86131400580010a3225a46cc8040803f287c51284bf1442285c000856b002a288c19280388017000400185ed175212043788021144a385450f8a2106fe05fc6998c2d194e009450d80550016285c0008021144e1c4c510867f143e1ea400d83c1058a00f400f8a228017256c1e1802518fa289c2f68d33194e285c232826d003611ec1dc82c5079236144b480f90a56002a012ca270e260abc08e804c8043008450d80010bc2285a010c001000630b42f68ba902be12046e18e29143e28841bf817f1a66329c50b85e1015202644ad83b90786289470a83390052010c02380450052288450b80251b06131401040479b320402022c001000630b469985ed194e2ea450b85e10132010c0148a250672385450f817f02be1204054895b07860ee46e18e2914420dfc5118d85004a0492021c46508f500a651283391442101c70a8d330002287c0bf8ca7000630b42f68ba902be120450b80a912b60f0c2f080990f52156c00a88811b8638a433f8031029e09f46cc80391446360c26282cb0d1600cc33d8811006e36842ef87e50ebe00fc38980b901d600a41e0805f012206ac00681b7130500e650f8a25097e0c7c20a855b07de0e4c54480fb0072))) (q (q (ReplayFast.packedGroup 4 0x2c61680071732080404e8a25144217b45d4821f194e285c14084650942178400c80271c52101c4ad83f5067226ec2418e1500ad001e00080050016285c413801b01b500160058001142e199400387a90f421c3c38883db0012285c33282811446219c48487a91202246c4b0801712fe00140bc8aa10702022a004c0070002285c33287a90f421c3c004887b001900260048001142e199400387a90f421c4400581470c1e039a006c1790f3900260008003185a002c50b8665000e1ea43d087150e261c3c3888a21144a151c20d8d990bc231f414086f1194e101c0a783eb081a120c4dd827d0f3a0b9c05b826d12fe127c70a800d1b0a1e1c1d183a7053e1114169858b001100362438ca7142e178460c81d909b6069c02a895b07ea19943d482e708ca044407883391c52370c4d0867b106e113c2ef87e5007e1d7c6d08d470021001e00380010016285c3d48ab9104e25fc18987f712560ccc12b4007884a156c3e387cb001628842738a25002a003451285471442101c212855b0f8e1f2c50b87a900260e4c00382e9096212cc24f801d0ab6003421280010f96000c3e38a21142e1ea4512840700260e4c00382e90af215cc71483391c2a370c3e08ba9043e329c24082b3185a01544ad809907ea366400582810906119408889bb01e2) (ReplayFast.packedGroup 3 0x26006800902f2285c0088a18802f002c00181c3144d00060008716802b000401a4013800211045134011800203ac513400180022852005c00b1429003e1868a26801b24cc5134009926a289a001c0031429001e40f8a26800b21f451340038002000c50d85e1142d000e0058005000e219c00184d90fee2582001cd471442289400080030016001470a800710ce242430085ed175212040308c2d1c520ce42038dc312c2118c5cc860b0c1e245c100809d1b3200242f68ba9043e329c50b828108ca178400c80271376250c4ad83f50d060402004c67f0e26074c38b830d03f1001e6c28001000600142f68ba90902)) (q (ReplayFast.packedGroup 1 0x430580070012003c00180b0801f209c3538419001d00260018008800f000c00340118006004a007c003001d00160018004801b13e4001c0031431) (ReplayFast.packedGroup 0 0x14320014006800b142e199400b80150022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008804000080080001000000000000080044000000010100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008804000080080001000000000000080044000000010100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008804000080080001000000000000080044000000010100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 52, 86, 90, 103, 156, 175, 187, 206, 215, 219, 228, 235, 250] 0x400081008804000080080001000000000000080044000000010100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
