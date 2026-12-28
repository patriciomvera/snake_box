import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1528f4)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae17c2c857) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a631c61883)) (.fork (leaf 0xd219422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15226444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5602c)) (.fork (leaf 0x10d1a7) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x63e)) (leaf 0x1111b3)) (.fork (leaf 0xc21642b819) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1a232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16629c51883) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431823) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1161ed)) (.fork (leaf 0x1a22c448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c437869) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe15c0f817)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(finish h)⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15687c)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xee15c23817) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c31827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f62f45d89b)) (.fork (leaf 0xbe15c2781f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11620c05803)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2dc59837)) (.fork (leaf 0xf616c2984b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10a163) (leaf 0xcf597242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e27c4b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1548f8)) (leaf 0x1822c457891)) (.fork (leaf 0xee15c29817) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12581a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e634c59873)) (.fork (leaf 0x13e26c4781f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822e45a839)) (.fork (leaf 0xc217c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1962ac45883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10d1d3)) (.fork (leaf 0xe21b42682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x73066)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21642a849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c61cc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a25449815) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18ff1862e)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43a839) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce33c63847)) (.fork (leaf 0xee19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f62ec5989b)) (.fork (leaf 0x10218428821) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b435863) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023045e8b1)) (.fork (leaf 0xca18c22825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x15e29c4782f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1538f6)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x1ea1d432855) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1be2844f81f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742681d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x13623445883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x6604c)) (.fork (leaf 0x1622a453889) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xf21642b819) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x10b133) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc2d83b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619c31843) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a626c49883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c434851) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15787e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1bc33863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842f851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35462895)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12222408809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e27c4b817) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc5382f) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1558fa)) (leaf 0x1822c456831)) (.fork (leaf 0x1ae17c2b847) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10e1c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f22e45a839)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d638c6586b)) (.fork (leaf 0x10e18d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235469855)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf61742d853) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021f43d86d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d452825) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1c61cc35863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e2644b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2f45682d) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b9)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf21642b855) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xce19431843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c63857)) (.fork (leaf 0x108a0f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23a472869)) (.fork (leaf 0x18628c41803) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xbe15c27847)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17aeee2a4)) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae1642b847) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d432855) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1a432825) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4d88f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba1542681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1922a444809) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5a034)) (.fork (leaf 0x1161a7) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf21642b849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a625449883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021c437831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1887092ac)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d639c71863)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x15e2b45582b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1a432863) (leaf 0x122894))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x181efc2a8)) (leaf 0x1622bc48831)) (.fork (leaf 0xee17c2b847) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x102159) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ce38c63867)) (.fork (leaf 0x104a07) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31843) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x130830))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda19416825)) (.fork (leaf 0x1da2b45282d) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b5)) (leaf 0x1762dc598a3)) (.fork (leaf 0xc21642b855) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3a472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10d1c7)) (.fork (leaf 0x1ce19c31827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f62ec5589b)) (.fork (leaf 0xd619c32863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224447889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10616f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x1d239c54869)) (.fork (leaf 0x14624c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca19431825) (leaf 0x123896))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e6f52a6)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xae14c23817) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c728e3)) (.fork (leaf 0x102175) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4d897) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10215d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15626c45883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xe21b43284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6d05a)) (.fork (leaf 0x1d22a453889) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1b21642b819) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c32849) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1121bd)) (.fork (leaf 0xe619c31843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021c428831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 29 1 2 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18bf102ae)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e43a869) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde19c31827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1021842c851) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4780f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x118a2f)) (.fork (leaf 0xea19431825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422644b889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x10e1dd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2bc5582f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1857032aa)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1131c5)) (.fork (leaf 0xee1a433863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x109145) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1be17c2d84f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x11718d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ee2e45b897)) (.fork (leaf 0xf617c2d84b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021f42e83d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d21e434867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1111a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bd)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21642b855) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14e29451883) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16228448889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b857)) (.fork (leaf 0x10c16f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4e01c)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19631461883)) (.fork (leaf 0xea1a432825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63dc79873)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x132834))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xee19c2b847)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a6ed2a4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ea1d439855) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0x124818))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19226444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5702e)) (.fork (leaf 0x1101a7) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b21842c857) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1181ed)) (.fork (leaf 0x13625449883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c437851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1171ab) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 20 1 5 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1568fc)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae15c23817) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d639c718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x16e2cc53837)) (.fork (leaf 0xf616c2581b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21c434865) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10c163) (leaf 0x122814))) (.fork (.fork (leaf 0x10813f) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1816fb2a8)) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2b81f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1141d3)) (.fork (leaf 0x1da1c43684d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x79072)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c638a7)) (.fork (leaf 0x102a03) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c619c31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45288d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b3)) (leaf 0x1e62d459893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xce18c23827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x109147) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f891) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16224447889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x109151) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742d84d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c64869)) (.fork (leaf 0x18622c41803) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c234467891)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca19431845) (leaf 0x123816))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1422644a889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba15426845)) (.fork (leaf 0x1de2bc4782f) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17def42a6)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae1642b817) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc4c839)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63b47586b)) (.fork (leaf 0x19623445883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xd619c31823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021c434831) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b45282d) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1578fe)) (leaf 0x1762d459893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde19c31847) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021842e851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45588b) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x16e29c4b837)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xda13425845) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023c4748d1)) (.fork (leaf 0x13225c4a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc4782f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x184f022aa)) (leaf 0x1622b448831)) (.fork (leaf 0xee17c2b817) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e6394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x10f1c5)) (.fork (leaf 0xde1a433863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xbe16c2781f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d638c5586b)) (.fork (leaf 0x11518d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35469895)) (.fork (leaf 0x1da1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x640a813024043084)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1722dc53837)) (.fork (leaf 0xf61742d84b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021f43683d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x16e27c4c897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b44682d) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bb)) (leaf 0x1e62dc59893)) (.fork (leaf 0xb215c2a819) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f821) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224446889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3646b897)) (.fork (leaf 0x10a16f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x420740c815)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a472869)) (.fork (leaf 0x13224444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x87)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x18e31461883)) (.fork (leaf 0xea1a432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d439865) (leaf 0x10760740c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde19c27847)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x153876)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xee1642b817) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c634c61883)) (.fork (leaf 0xda19422825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742a81d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x11e23445883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5b036)) (.fork (leaf 0x15229c52889) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1b21642b849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x101133) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc3583b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a625c49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021c436831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2b45582d) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x188f0a2ac)) (leaf 0x16e2d459833)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1a433847) (leaf 0x12689c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10aa13) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3785f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xea1a432863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15587a)) (leaf 0x1622b454831)) (.fork (leaf 0xbe15c23817) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc33837) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2d857) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235469895)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2e45b837)) (.fork (leaf 0xf617c2e85b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021f43d875) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21c434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2b452825) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31823) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e2644b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45688d) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b7)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xb215c2a849) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1151c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c48821) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c32863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10716f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba16c2a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x104139) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18624c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3786b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x85)) (.fork (leaf 0x1ce2bc53827) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x202304588a1)) (.fork (leaf 0xea1b434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1722844c889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x154878)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae15c29847) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e638c59873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19626c45883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xe21b43282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x72064)) (.fork (leaf 0x1622a452889) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc21642a849) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18c7112ae)) (leaf 0x1762d459833)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e43a859) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f899) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842c821) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x19222424809)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1d432863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1151dd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x185703604)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae17c2b817) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1181c5)) (.fork (leaf 0xd219c31847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xf617c2d81b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1171a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x105163) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bf)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xc21642b849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1d232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15629451883) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431843) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1121ed)) (.fork (leaf 0x1a228448889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1be35c69857)) (.fork (leaf 0x1021c43786d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0xea1cc32855) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xa213c2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2145958b8a8807088c418874b0e850ffe0be853a87f320c45958b1487d32e0c3b787f487cf088c3a587a90e850f861568bed054d0f4e21d843704310f1e1018b82877f25946298968877b2cac59783ea875712dc2fa439193a20e421cecb8d08f6119c1c9c3d707b207f21c8c9d3043502160428848871b1dbc3a143838da60d2c5c543818242048c10c4371970e187c04c825886df25f44c0821686db0f541e981fc86d311ec5be436597122df41a8848503fa0c241ba435d87860efc0fe435196fa12141a7c08301e50bb65c6835505d90d2e5be8485011203ca1a3c3c9078e07f21a2c397073a08621a1d03120810a4e1498e8a86830a4c744433f85263a1a19ec2931d0909361268d9a867709346cc4339849a365a19bc24d1b290cd61268d92830306046c643318302362a194c1811b110c9e0c08d86864706046c24183830635ba190c1831ad90c6e0c18d6a8633060c6b4430d8306359a15cc2b91a190c0615c8d0a85ff0ae468442fd8572341a0a4c14919d50a6e14d8cda85f70a6c66c42a18542333213ec2a1199509a665e826904fa32ba17cc26919550bde5bc833085eb2dd418d416596ea059202acb7900a90bc623e8b8c85df0c644898b8e85db11dc23342eb96fa010407942e9879e07f2171c7690ff90b263998735173d045e08b8b7e85573a844988ea2852739fc0008e80851707fc5c1427f96fe044c013811884f7020c03f404997120dd4024837c813f1ba404f8b868307358c1118d64830336046c1817f82fe1dd43bb8b8703062e420bfcb8302fe06045c387791721093e6b88bd71ae506b66ce8d9f035909366c7822f1b21002e688800b050a0ae46a4824d19fa343468f800b1a96349c698424d9a7234dc6798bc319e9002e16482e30572343c1428d01055633c414d8ce10526093c13d827f05160934005903f207a31c2005c00b18fd09361268c8c85170a2c64b427f84fe329213dc27b1969093e1278cc485270a4c66942e39a463442164cd271a6909a61348c99043a326a134c26919390ae668182251a090a160a482ab19dd052615c82c9050a09f41348cbf198232e46568caf195232740a48c9a85930a8466742b985363372155c2ab05420a4c66842ab8536337a150ccc70006332214dccd5043e335a149c24f050a330a127c27b049e32ca13dc27f04f6328a13fc28b04fe3252145c28b052640f481d8c6e8527002c63e428b849a322a142c24f04fa32c2127c27b049e328213dc27f04f6324a13fc27f050a40ec81c8c6c850b002c63d427f849a322213ec24f04d2327a127c27b049e324213dc27b04fa40e481b8c6a84fb002c63c427b849a321a134c24f191e09a413d90352066319a13dc00b18e909a61268c82849f093c1349037206a31a2134c00b18ed093e642824d96f23202005cb7518e500260048c230015092e0048c21001509260048c1f0015091e0048c1d001509160048c150015001e0048bf1001500160028baf000d08be0028bad000d08960028bab000d000e0028ba9000d00060008ba70005088e0008ba50005087e0008ba3000508760008ba10005086e5bd8b77173508665bc8b751731085e5bb8b7b172d07f65ba8b79172907ee5b7800a83ef2b9c00541f59412002a0f9ca03001507b64a4800683d3251c00341dd928a001a0e6c941000d072649f8006838b24ec00341c39272001a0e0c905000506fe4808002837b23fc00141bb8f32001a0dcc797000d06de3ca8006836b1e3400341b18f12001a0ccc73f0005065e39e8002832b1be400341938dee001a0c8c6f5000d063e3798006831b1bc4003418b8dde001a0c4c6ed000d061e3758006830b1b24001416d8d8e000a0b5c6c50005057e360800682a71afc00341518d6a001a0a7c6b3000d0536348800282971a3c00141498d0e000a0a3c0070d0a00120a2c0070d0600120a1c0070d02001209ec0070cfe001209dc0070cfa001209cc0070cf60012095c0030cf2000208ac0030cee0002087c0030cea0002086c0030ce60002081c0030ce20002080c0030cde000207fc669001103be331800881db198400440e98cb20022073c65700110386318800881bf18bc00440dd8c5a002206dc5c9001103662e2800881af170c00440d58b820022069c4b1001103462578008819f12ac00440cd868e0012065c345000903261a18004818f0d0400240c5867e0012061c33d0009030619d8004817f0ce400240bd866e001205dc335000902e617f8000816f0be400040b585ea0002059c2ef001102c61758008815f066400240ad832e0012055c195000902a60c98004814f064400240a5831e0012051c18b000902860c4800480fb054c000407b829a000203cc14b000101de0a3800080eb0514000407381660012038c0b1000901be057800480db02b4002406b81560012034c0a90009019e053800480cb0294002406381460012030c0a10009017e03a800080b701cc000405980e2001202bc06f000901360368004809301ac002404780d20012016c067000900ae03280048053018c002402780c20012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x97c5c3425b84b62e1a003c00705e509861308b8686fb0df45c4437b86f62e221bbc37717111ae65218b8e8d6f29145c746b5948e2e3a359c00916e51ac64248b848227044c5bf46af8e4a2dfa356c21f0d951a963948b7e8d3b1c7c5bf469b8e4e2dfa336c72116fd154e3918b7e8637002433642ff8aa615645ce404180822e22150c31b05fe355c6ac8d4f1a9a349c5be81291a6e34f469582a11a210bfe17f8d271a560a846884699968a20dc2cd46979722188c5c8817d05091a565bf82db0096044a349cdd51012375a348c3b507a60fd2207c0590056103a08cc11916fd1a3e5be812701e90b8e5c1880105c51a3602b82188c5b18b465d445588aa4012345c45520050bfe17f8d428c1b183467345f18be233da344cac515511a1e5c4803d00b20dda342c35506b22b5c5504683970e026c16d82588d031fdc5c1467f9fbe2b447f0439f9de60e7c77a467d844a1b4c4f486fa8cf738a44438e2a8cf33d144ea8f468cef09fc10c40c397120dd406183768ceb2054119821b0ce7001410c46719cca0b44731466f9c6e38e47148e2b1c3a2fbc70a466b90e22e1a232cb8d08c90de61bc8b888cd32df4079466782fa150a332cb8906d30df45d9837885d70da41754663862a2e2a029c0530d5a2dfa265c4bb09962e3c330cab50b9919765c583d317160ed423b83f28cb70f1423546598c920aba103c2071705195e36786d117162df423c80f28ca70ed42354651971e2cac5978b8b062a1442327c46b18021192325cad70a662a82323cb8f0622153428a463d8daa2df407d8bb301ed18e6311825885b31ea43d7821685a30b4416c8b8711ce2dfa31ac2b5054918ce15a82a50c63090c12081fc8c5f2e0c3b984f68b1b1ef43df82168a7f14fc5c842858b521632127c21d0d2509363dc87b3042d060e5c28851186e21320c0c74d109102e603e80b903f904765bf8117178204720a4c439086a2e72005c24f0c5e09340c0829b1afe060c0058d110292346c6938d2e8017349c1428d311a8e002c6b0462f835a36a2127cdbd1b7618bc1278dac8c5f0a6c6bd833106760c860d68da685370c8431782ff1a8e0a6c1428d328c5f357417f8d411a6e34e46ad8d4f17a6353217fc29b1a4e34ba150c2691a2d0a6e13481491a3909a617f862f0c620a6c150862d04d118c63068ce88c5f17c467c462d8c5a2dfc65b86ad197118b665b8053197118ae73880071ce5189e75780051d61185e5c48ebd1d7e0d645c646138c262dfc7ba84a31ee5184e7b989fd1ee9183e5c48fd50b3e3f5a22ac455200215a47ff4455971e1152180d0210496408a15cd029001240aa142c1491a420ae42f8828519f90526180860f0c1a0522307c5f119f518366718b8519ca02245be42ab9d460aac5c8832f1d41096612c8b868c172e1459486038eaa2122300c173041a081a2f9cb83042201141e345f199e6027467a42039dda3c047818ef31dea3b9c6038ede83ff2e0c0ff80a1040517be10d8225043117b65948825163517ae3b487fa8bd304b410c45e780020d4c2e845db92da17222e8c30b060517365548c551545172e4278b848b9325cc10d45c7956a2a9a2e2c5870b71170e5c781ed039a29022e0c17f013a21ac12c43ad875a2e222dfcb8716fe1b6c390819310ed16e64a984668b6f2e14595884a8b6b3eec2ab8fbc82bf2e0c3fc81b102be086a0cacb8f1486313c522418d96fe06340ca87208b5f211c5c241b1970613dc0d887f88b5b0ebc1d282188b4b2e0c471876d09ed166e5898c5716350ba61e582e884c7098c5c345959546310c555459396862c4a05fc427017e10b22c6c32d0a75161e5c6847b171115d61ed8b8c8ad32ccc5c2456397120df40248b8f0a32144406585628acf0e0401d80f48ac702a410c45518702086401d80fc8a6f05ec12c4533929e254410b40538d5e014c5c1452d8a9a153c10c418996fe1c8c0c4871e8a4b28fc5c74523956a2ae45c7831506e9141e7dd8a711f79140e4f189e9043513ee2cd8b8889f3058420844f78fea2e0a279cb8f0a9e058428a44e9971e153c0b0851689cf0b4c0cf83e089cb1f440ea8be1039d138e5c883250a9a13862a28bdb0a7d137e71482731c5513768038629201111567ff900108aa2cb45c544db8ffa30943fd44d997b2081226bc41b162513566ed8df0806300c45c444d3984e1ca208dc11b16fd13464d98b8a89932e1c47186e11076108a261cb8304122f6c1e344c194c2314c53244bf830e063c39244bd9fd2091c7f544b197d20a9221ecf45087a3d1a04fcb7f05b6047204ec09d013e2dfa257cf171e5912b67bf82451f01129680584a489572e341e68464895321ec5c3424984924052252c249202511a62348b8a893f1e743b78402893b2cf459b8b9e891b298c5c8448b8e4a30943934483967a23845b9447d8f5a2aa2211c423170d119e2338b8c88d30fbc5fb83f088c72b5c552445f9f7615447de44559ffe1824800445392d630a44b44249a01e092480844338ee6297a211cb450ee621c220dc98b083510866078466883f061410b441d8f462ab220dc989042d08261048b82882b24c45c8441388d22e32208c51517ee145a135ce2904d638aa207c17d0b46082a205c3b508d910262a08bfd0a85101e0e082168113022436a8b8a880b2e3c28885190152153410c40858106) (ReplayFast.packedGroup 6 0x14ea3ffc37717ea0dea3fec09304b91fee0c581930d5d077635b81dd0a491fe63a986f28fef22fc3d688ba8feb1b6c44187e9895230f437847e794da29bc10d47e596522c5232ec5d70fc513665c58b8f062a144435e80a90cb9098e5c38261178a098a1e3cb8309b20f1a3f1c56916291f8616382dd17391f7e5c587c30f4a021c23447dd86120c0a3ebc033034200ba3e9c32b06051f3e0b081d68f9708fc11e81fc8f8b2e2401b879c8f87083410883d28f5f05dc25947ab899e13340fe47a9839e2f7c0e847a5841a084410c47a1893211c23cecb89062a16641ba4609859a0ad40cf82ae89c313845c845698ad218245c7479b807a08440ea46618f5a19823cccb2716290d8e37e86ac86c30d841b181fc8f2f24a437542ef85de2e223cacf511ea610f479c8f1b1e491e4e5be80fb177a1b023c8c08701ed1e3e7cd8fac867b3e3c7b5833c8f1b3d247ad478b9e423cd23c4cef91e1d1e1e7678ee286533b3c77442fd85fa0ca233ace2f1c8519c67178e488cab380c70c462d9c06387a19ac3351be106b60d68dca8c5736c46e54627835a371230bcdb11b89183e2f786711c8917be2b3862d1c61159e1a3862b1c350d1e1a386271c090d1e19a86171be50cd619183351bb90c8e0d683231b8d09ee10f8013068e09ea0d6c30d035a36ca25ec01d00362df42b3407f843e020c11b807e894f0ebc4b8897b074a17ba1d9c80f045619d21a1c8ed0f850b9e4ff89ee85cb0b9c172405d85ce0172199c4a707650c76253833285f3129c18e4141894e050213bc65504ed09a61348d3d05f2183c6aa430d84d20c341a18d3e88ab12f422a46138c261152391c4bd0e451e1630987228f073ee47e447819f6e3f223bfcfb91f8d1df67db8fc68ef73e547d347799f2a3e923bbcf6306811dd67a18f568ed33d047ab475f9e863d523aecf411ea91d6e78b8f2e8eb33c6479647579dde3c123a8cef11e091d3e7778f068e8b3bc4783474385563b6a149ce4f05251d0672882928e7f389c71d473d9c4a38ea39ace271c791cce6fc8e0e8e5337ec708400b801637a2393c00b1bcd09a639382691a311c9e68a8d2c8573406415c433ba02e0ae2198d01920390c8680b901c85370a6c6e742fb85363732005c29b0016374a150c2fb1b690a6e393832106760cc4150829b1af91c9e17d8db88e4b0bec6db42b9a0360ae2124d00d049111567fe84548e473fec22a468b9ff21a2a390cff70d1512f67e984bc8c273f4425e460d9f9e18322f8cfcd0be10d067b88340867f3dbc19f44ad9eda12b43098f78895b12b47c242ab9d3a0aaa19cce9906710cde74b833686533a4c19442939cc20a4a193ce5f064d0c6672e831885fb396417e46719c5a18b670b862b9c02189e6f786179bb20cd66e18323835a36ba186cd5305f106b630781ad066a0c8c6ba8d51061906b60d68da08c1f34ec1a1cd151a5109f6654827c8603329c13e42b986860ae4180902685730ae481743438686183c18090248c1f0ae481644bd897a3f9c3078fdc897b12f47f8460d8c1a3f943078fda8c1b12f47f745f18be23f8c3078fd88be312f47f643418682184c7be4341895a3e2219fc33f0c263dea19fc4ad1f0d0cf619e86131eed0cf62568f8285570cf419f82ab1d590cfe3138eba867b185c764433986720cf41558eaa867b189c75c43398c2e3b1a19bc33706720aac75443398c4e3ada19bc6171d890ca6194833705563a9a19bc6271d690ca630b8ec285270a4c19486711cdd0ca63158e7c864f0d0419386711cd90c9e3158e7a86330cfc18c86711cd50c663158e7885fb0cf417e86711cd10bf63158e7685f70bec19c82a11af20ca217dc1ad1b490be617c8337064e0c646bb42f9835a368a13ec2fd0be2183417d827d05f218b238fc75917091c760208b7c89471d3441882f286e73da41788f6681eb27f42518b7e81e72e245be803f01ea03cc1b98bbb0b59174600089530ba22e222f5cb83100217aa38dcb8d07a21264327451996522e3c5978b2b0cc614620aac2230976056c0aa4719843e025403f46519652194238bc21f013201fa27ccb8f0a9e13e238ac21f01060eec03f4713844606bc0bc8154801300245b944838012120a388c64d15510b8616882e0871b088c1c64709885a2ff4217470780c601c4215470588622f042154703854a2f8c1544701970a2144615884e833708bc2a78173041a05840cd44bf897e2dfa208c411171d1bee3fc8b828a7714ec5c846f990f22e1a37bc875170d1bd64268b848de7212c5c246f190ee2e1a377c7fb17051bb63fe8b8287d70fac5c546eb80022422374ca41171d1b965338b908dab297c5c8465f94ca2e42125c24b0cbd03de07b8b7c88df11bc5c6446d88da2e32235c46b17191b4611286fa8d9726bc5c5430380020c0a364c9b1171514462888b8e8967088c0aa43ed87da2e2a1f7c3ef17150fce1f98b8a848b091425943f187e22e2a363c22f0f351b1610f807e81e303c45be40fb81f62df2361c0f316f91b0607a8b7c81f303e45be437586ea2e22017c21d005d08161028b828d7f0dcc5c44349800a0d2235ec519171d143e2878b8e8a2b14545c745138a262e3a28bc517171d1aee29e8b908a8b15145c845438a862e422a0c5411721173e117819a848f091c2e7420184022e0a179c2230e85097612e8b8684bf))) (q (q (ReplayFast.packedGroup 6 0x2e4410d87e7124e1232197c32f082903de07c8bb101ed260e4c28987042d25e65a28b27162d25de5c583b507a611a24b9cef3094e3bd2224cb7d08f600d43614441888211245ce496f81122e124b6c35306ae07f24aec837168e2c4a329cb8d08f2194a4acc1a70c69254e5c38b450ee61be24a6cb8b08f211a2327c64f1719244e5c58f1d087a244a4a5cb870c4605f412d42ed971a193417649498fce1ada4a3cfc31f8a141c7d58fae928b3eec4998fbc87370b3c154439987320e6c5ce494397060b340be8206928320944168b8704760b34156440b971a11e4205493f84921c84252893a927b16345504827904e2e12453c6490b3521d6538856117211c9e5c68355084311ec209c4210825002e33f8727001636fc47b400b85f6002a33fcd710cfe35c46b981628cff2e3c38f8d72860319fc5c88fe110ea229a13ec27d0e3a0c02452c8a517110dce1b98b889277407c15c493985a6233a49bcb7d056a00cc36149358d2636b2459c1a9116506160c2816d0d390a161428b90926729fc53e821a8b5716ac2d18aa48f9f08343e7481791f2205c10c4931813a1b9c2154921968a2c7a485c5ab0b462aaa482c325086e1c12481cd4f02523532364c6c90cbd239610b877107cd03ae07580e507d522ce019802e912b22545c641e9968e2c5a021c1e9039a1b2a018c031008600ba453cad717051fe65c288810ff121ee5c288810ea6172a27dc4fb171d09462a082510a891f3656b86ab12c11d8610b824d0ec222ca3e4c037005d1cbe49582168e5b023445346c983921b52308c6110bee17d2328c72f0e5a2e7a2dfc49508c9160e29d8543064a02b410c45699e2613667958f3d10f5025604a807e8117022c4534025804a0ad20c9c18b032619b21fecb2b0de9002659f800885cf0ff41fd84e083f73ed43c188731f863f1422f8fa91f5d07ce1ab835311a9063e48586ea804b24145c688e510d211ac07a84670ca21c0c15282a91706160c4288ad7154e13ec2df82cf16fe1aac4b2880b0df600942e387cd0f922e240c8818f16562e120c7cb8b0ad20c5426c803b05cd00965c688e508d603d432882a910d224143818b8310a2119c152858315ae2a9c2df82cf16fe1aac4058187031a25940fb84fb004a069c5c4835303fa1c5c0418b8517162cac36486cb03f607cc51c8abd031e27aa173c3af0d7d063e1738ac0830f063c0c3866c8b7f2e0c56b80f5170e12645bf86ab12c2202c27b862f044a16fc481817f17220cbc312853f007214b2328c905171a2394233892117120d5c1a98b8516562e2c18a86510b3124b65c881730a9e1022444ce29111238aa490cb8911422c5248ec1e31031246e5c288830da6242248cc3150d7d2456303824a92273c94486cf391e9924265c286f318661bd2134cd2704d1241615a890511ca119c38182a51706160c3dd8ad71541240e4818b7e920f2ca45c24905971222845c78b8516522c52481c6db0cda1cc43604901810e1e9247fced31dcd23f60cf88f291f73eec53f8fbc805b03dc01686c291f32e2c043843b08d123de6ea82151bad23d67a2844d1e8d23ce10c87a511e300e440c48ef9f3a3eba0a7cb830c5e1dcc0a748ed9baa20546eb48eb8c4a186c58b46ed9bfe381a0dbcb83170e1d9c37681b70951239e5c18b870ece1be40db86ec91cb2e3423d8b88911738a44458e2a8a073d142818f4680132b4c00448e1865614ea46fc5ab17050d6e1af835b03f9235611a823703f9234e16282a68ca31944595880100ea0fac02f81fc91a325946288966919f0ad40cf82a6919b37544078dd691972e447d5845f0efa3ecc7e1887290e3152c43848c9856e0acc5ce48c787021b020a7c14f0dd921ee3ba87950eee3d7c3bc833f10f522b643f88ac916322c45c848c581ea12644b288bd8d562dfa41ccb87110220e245cc0890d8504de6a78d4d026204dc10c48b585e6085a458c32b09c1091e4588b7e8443088412348b3842e1d1c17948b185a6044a456c885173d22a679e8f50914f0204362415f827a04e40a8815e914b3a341778e8e809f013c3eb48a1971a11ec233835706a618c244cc0870a59035606a8b9c912b11e4233489195622adc5cf488f85b22a8a43dc77d1f2621cc43ccfa110ef3ecc7e148759fbe16ac7f048738f0a183412487210642129419d48718a922e72273c2b509cd21ae441821a90c7218c5c84869971a11ac601846690cf381c70e48658d462b5c4b246ad8d9e1ab2431c5490b42150a430cb8d08f211aa42dc2a317c20aa242bcb870ece220437c4855837606d437c48518f7618d2427c2b305820aa2426cb7f05a60462425cb870c4605f4341484796fe0b3c0894801966a15a45c541918d6206442e547f5877e200218bc7f5170d0bbe1778317171517262e48893112e211a2e4c891112e226444985c9173d211e4bb821a90832e1c049825b00de01ac07c483f958e2abc555483d9712162c01f837490771f8410348398ed61be2359cad30d6520be11c8608903b0cbc4e584269037083425347e38bfe1f8a40cc1d317aa076240bcb8b062610dc1f9481381861ed63d281d28f631ed43d882169023243449086ea901b06242a981530fcd13062608b90901725844b281c502bd202625d84b903f9201e0ce84b290071edc56b8aa090032e440be86230d2e25a44b2832f0b56) (ReplayFast.packedGroup 6 0x305c35d4a87971211dc18a80488fb31f543ec86b088df2e341da849508dd2a0e6d6862b1bbe378447b8dbf0c2d2a0615a84b0917b2e0c16882cf117a1bea258c4b1054d0bc61788b8888df2e341a6846e89ef2e0c12684f68c5f2e0c355862e94ff3d347a786791e621e2a20ecad708391b565c88773159e1b5253dc3d1171911be23b846e94f3260c523462f9706238c31749a79dfa0e7c4e8488f964e1dea39fcab5111d1cd639f87351c5238ac7108e1517de384a41dcb8f1652149240dcb85165206423bdcb1518962c723bccd371a2209a238fc7550e3e1d4c40d81d4886b2e0c21c84350f8620ea33bcb7f05d2126405f867686830d043bd433786821de218cc319066d0bee17d8de2914b0a6c6f2477b934e1dea19cc9a71f450aae19c88a505563b7253bc3391db1297e19c8ed6867f3d8419f48df95c2237a15fc2bf16f9160e2c18b90944304ec52f4301825614cc18086ea929325245c74a0992fe2822483c801120d285e4008a16918b2e3424a834d08d9228624a88c490a32fb4450482f8f6e214240ec625103920ae324882e86c720ac36783628ccf2e4430e866684f7003413d48e5825623921b4c369171127d64b885ad12f615a23d3cfbb1f7a16d45104717846e0f3c38b400993ea00222f3c4b907960cac2f3453d972202f4065853c8daf20a43a587a705e51b3641586d70d9a0d8a3ffc7ff17110bd617782f4922f0bbc5bb89168c5717bc31547918f222df2047cb7f011e046253acb43163929ce5a38b1894df035c5ce4a6b905a2c52534cf5f067d299e35584f694bf297c5c74a658b3a092a2c7c217049a1db44108a5c8a932e3c2c785490d79298e5938b1c94c325fc59581e9904a07a252fc7e70ea61ba252ec74d05e5295640286ee94132cac4128a0894632e1451886b0946b28d45c748e5821e040c41088e494a72dfc08c8bb702351c963928778949b3b2c7694a4b8a0e2e42191c323066a135447b8dbe93533d34256c9a91eba12b2524c8d91175251e5c78f971f3a3ed43c18785049224ec2528721128e18321d6cef3075a3bd2523c90f0dd50ea677a8ef307522e223c6cef3180e3bd219ec78d067929163de8aa0948707645da81d68def1bc461c86f6900320045c24a4196fe0b3c08c4a3f834e06a40fe40f781ee2df251ecacf147309345504a358eaa2ad42924a31988e16ba1acc359171104d6438812f026a14b2517c0c9043128b65c38e130cf628ae70e8e32861b2df4693830c90f3269c43c46018c022e0a26fc21103b509ae26f826b173928a629d80c10a85289e5c28881121104260848792944b00d41ba4a23824a049c17f83808cdf38e43378e131c39122e2458b7e911707f401748899112222c10d4a218aba2e7229bcb870c4614da50fce29131a38aa50ec2b503a5286e5c4837917e60dda118c22d04622e7250cc0970d89285e5958906942b030c343821894273f0c7af8fb3067e28464d38fa0941f157c5388b90941b2e2c18983ec941720dc504cb47163d281e2168bf908550bbe1778b8882bb056c0ae86e887db2e2c1f98bbd07d928161898218920f2e2c5028315120e2e3a502cb8b090a0fca501c8d90cd527e64fc8b8e9403026c216496f92de2df24ffc933000608624fec82d16562c7a4eec9dd170527e63748c350d6927ce0018447043127c601f81d093df2cac35849ed815214fa1b4c0c501920da24f5cb29163d279e5c18205176e081a4f2c2d1040d27864ea819081f32df401d848501f1277e11682310291277602289db85b60a2a4eccb8502ba056c4ec48c396fa230c01c86c093b31ac45948b8e93af058c0ea49d5917e230c0e949d3822e018c089416382c61c7c5c7441f939609fc05f82188297052c0e0841e93a33b7c77f89cf9d961e1a413cb89007e16441ba423b904e08ec5c349cd968a2c4a4e5cb7f0242024408c49c98d8601a436049c79baa375c11582330431270e04d8426877b2ca41de8315171d27065c483150b120dd2052c1d1014a074a4ddcb7f0aa630b434d49b9824a049c5ce49b782de12ca4dac3b706561f724d9c0cd043126c604c8714935f3eac3be878504923ecc7e1860d0e42129449d49ad806e06a40e8430d84d20c344818d3690e719243cc467f970605cc10682048ad308bc10d430185de2e220fdc569060207ea2b4cb8f06023ed43c1894710e50dce18083731f1a3c0c78a8efd0ad10a8633f8dc1170636b447b82a11b92377a26cc30106e63e3426c48cb8602232a3bbc30110e5184e18086128e4b0dcc3bb433d9f1a0dcc19e45f1860217c2256c373095917be33f872485fb229417e4337914a0cda13ec67f04fa17bc7244339914a0ce23a1c8a50e850bee33f82fa935719fc15041ad84fa19fc0d6429b8cfe0a6a2b3c67f04fa159a313c27d0cfe189a307c67f04fa183a19ac67f04fa0cd2191c67f04fa0c8a186c67f04fa0c32134c67f04fa09a21a3c67f04fa0d1c70f473380161cca394c00b0e511e16180878488ab0c0422a472386021c8a306c3010c191dee7c6877a8ef33e343bc433f86e60cfa1a0c3731eca0d024d4cf8d1f21269e7c68f92934b2df4091803901f5268e0bd84b2933b07f4174899b8656109a023c1d1008e075a4ccc1af036607f24cac17d04c1264e3dd864a932319bc6fe8e06931f2abc5598b9e931b225c449821a882b)) (q (ReplayFast.packedGroup 6 0x2f32603c92712e2258a5f7c9b9023924d661e8bee90cb36fc49a8b8283032cc40c0415f9706057c4324c058f661db452e4c03806e1f240f381d497f714cc3cb49358c4e24d22c7c6a90b1d1e5e487879697f3243c3cb4bf7973e08625f9c8f504322fc67a284471e8d24d626a893506452fbe09e8145098127ce7a28f4711ea27cc2814bed971e04ec0a1875312912e5e487892b0dd5203e0e48a9e8ed7203c40a821a89832e443f386e50982249c3b5821a95ab38a47194ad1904a2d1458b4a9f92ce309c4b54a6f92e2086a49dc2b105860a9a469c2b111a51d6621e8f1a8e432e447d48faf15a10de639084a4819f0dd41bc80cf14dd17de2fb85fb173914462888b8c861b344418644dd953e13743ac48cb89ba24ea0fdc4dd067207ec4658ad486472e5c6888322928f13744a349af89ba26ba5f5c4dd03f50dce54f84dd06e5136626e84d88eef13743bb4789953e1e2213ecd11172e09f23adca9f0eb512be54f84ae835b34440d645679a222e5c2b346279a22189a307cd11172e183a19acd11172e0cd2134cd1104d113565cb84d4868f2e5c68883468e672e5c399400b972e002c6fc8e108493137412444a589ba12925f3ca9f1e252f8e5cb8df697c32e5c6fa4bd9953e3c52357c533148d134e26986ae97af27dc353896097a72e445a88bd1925e1b92435c88110d52f3e01b8af4979b058c358493f93ee1f32288c4990955035628a80d50a22037428a483d971211ec41e472389ba1c8c49f4bcb91aa1822499ca55044a24ca5e4c1630dd12f1e1dc8abc978b2bec0e949f197122bec55a89f097871d3441d4bc18d562efe0c4880a977b2e0c3558ad70df519c63388318977700fc5d74bb995f62a8a5dbcb2914d52ece57d86b6975f056c5d6c59903a12eae06680af04311fde46c881f0fed0136013804d09852ea60388057145d2e9e5c3817d04c502b605680a903b105be0b7815709652e965c485990d7d2e8e3c68ede89bb13745d18b91200e2d4c80444dd89ba2e1a5d1d0070c4a4022394cb971bee1ca2337ce230cdd2e863d888dd11752e7e4438271170d2e6e2e28b7c97331eec0d28b828f5f056c3d74b979bd608ec6f64991970e38547108990972b2e3423d846688a72e3423d845290d3013410c4453971a193c233886901ea0d642294b1d8c922c725c9ca111f6528962428a2494db2e3c53686b497031e1c5bdc67505f92de65c7831516f101fe04c83bb00fd2de62ff86bc96ef1e2c19e4b75885e2f1421847fd8c3e1ff25b9ce2904de38aa4a0c19f056a25025b8c2711bfa38ac7038a2a96df0b3c42d4b6d96fa021c24280f696d72e342368c0508d52da65c6864911292d9e30f868296cb34441864b639c12387456e4ac781362b1a5b0ca5f1dd52d7e3228b8c96bb07f404c842696b70f345c647138f561c4a5acc7bd05e52d5e595882511d515a622389e30ad109fe5bf82cf04fd2d565c78219062610125a6cb7d02462bc24e1c62313852d2602b8af0940b28141e98b4904312d2e21d80910e112d262968348967f0cbc4b34b3982c628c259acef30b5a3bd2599cf0104063bcc77a8adf1da625c450f8b2f863238cc7234b2d9de62c964fa8ef4964702ac10c4b2182b625b203dc07b04b12c662138c0908512c1e5838b12961f0f4c482842d012208624d3c16303a10ca619489a68717014c1c58960961b2e3c0b0854f0a1d2c2e0ad851080db0fac03683f2914b1d9c407868082f705ec0aa4319914a0c6217ec8a505f90c9e45283268e8322943a04293914a0a4a13fcb7f09320ed404d870904fe0f4a36acb91168a1b52463cb7d014a231a584c3b5084e10ac24b8148960f312458e4b05971608641e9830f07e114de29b8235170d0ede5c781fd02b60eda57fc62315fb024c21545698ad2086257dc59f17110ede5c788090a5a104218fc3b706070c7c1814af9959a2aaa57bc42d085603d4197896a95eb012c017490187e60fbc187890095e700e41198a1c9483026c5204af196fa00e43c94a3995ae28e2576c1bb04352bae12b825505152ba60be854695cf10c4033842695cb186c3128b1a90f32cac4bf8b168eb33b4c77682030e8a3c543ac8f290eba3cf43928f510efa29a443c8776821f04ac0878b830d5613da49dcf251e7e1dd4392877d0f0a092449d84a50e4218347e18fb3142229a4571cf510f2a2b8633c8f308ddb38dc337867b0dd929565078875043126365c186a314a9239e4c68b84836f2e1c0db8c2f11cd2b7e779897b1de92b7671a8dfd0ca92b567cb8f9c84bf21d412f4ad38d4625ec4b14ad19f7e3f042838f990f1d2b2e5c286cf10661ac2402c6a3100a1bea4ffc96f0de5097e50789fe81472e1c167825f01460962564c2bf0d612b1e167825893db2e440ba89ec958b05fc1f34ac3906220cc10b4ac18ee20bca55fc82f1705248641289208adf2a742b78aa8957b29ec5894ab9900217fc58d4aad8136126421348a59caa0afc729429b914a0a6c5528dc885370a6c6f14aa59baa375c6e08be71b7d2a7e7858a7b1e112a7646f8a9b959a2e4254ccb8516521ac239bc7310e6e086a2e9c8010ba62c6a1a7cb7d03fa0d3a54bc08701e201c41f84a95972218741ff466996fa121401f866895271bf437f82169523084c1078b9c951f2aac6208aa095172dfc24c827e95132e4414285a9065a) (ReplayFast.packedGroup 6 0x146c7dd891d1f563cc454e8b831b7e238c30b82fd1f2e3e6427a85990c9e2df415a85c508f600fc41788a1039e2ef411580f285c3017c4b6411197122e341a685be80ab2e343248055079a2a745c48b7d150211ec5cc85b91541043e4b6841281632e0c471810e80bb035c35f405580aa2e2417b8b8d195a2e1c32483cd170a2a745be82b508f600fc36080b10482090c646896d193a0f843e98827111603fc0fc805c81630f343248b7d0b8a216c41282d10049017605882e080ab2e245c68649079a19f417b84cd171a133c2958b89195a2e1c3248b85153a2df415a847b007e22e436186c10222090c3188a3f12da327445983e1104e014c01380ff03f216c402e80548cfb13645bf4111879a19242e282b5096e2e3c598861b10b62fac31a870305a20444041805b17322e0c21584270d5603d445081b11016010c39b81930cf9044624c8111084d32b63248b890cea2df2655c5f717a931b6279821897d7133451f863496e313540028b71138d13767658ed31dce2e2426e87251f763ef447d856117d51a2e6a78d4d18da04da252c4550be209243458331094a0ae2654c1630d6d30d62478b9c97ab2f545c74beb9e6227cc4b98f511dfa29a45f38a111e4a30d45f54a3183a6275c5184bd58d7a2f54289423184620862653c163039d32961978a9e9943165c2fd8ca099470b4c1574ca188fe0af412540d5971e049409380d50701327e3708362893b353c6a687390e76127264ec96d0f41321e18b883904352afe3248b15165524765958ad08cfb1b6c33e4279833e09e448e48bd8cf638522d9c0050e6d0e3e40c81d902c6149217bcb85171232745c382f714d62df401f8b8d071e31a4401882b17050e3e5c28c9d170e0bdc5358b7d171a2a7463d87b710562e0a18ec41516fd0bde5c28b2b193a2e1c5c48a9d157e16645c68b7d007e11ec15a8c69071e32145d2835706a607cc06b88bd06a60ad454e80ed163a117423085b3154218a42dd8b99063a2eec64f82f6917b2a045e582a912b22e6451f8b83117a0ba4396864f114216b40b08c86993f02644b64c0d924e3032152ca3f05492fde1378bf6957f2e3c5c88b851656327c5c68c9d170e2e2454e82390c922df401f882b157e313a64fcb1518e20fe42998b9714722e0c4a08b7c8f5f06743d745bd893211b202ec05d0b79105604d82db022504f60a3813d028a105264cce151c662b7464c8a1e8ce738a47158a1f04e209bc3394c9d97222e144904c9b80be1b0a635c49908d5313e5548c6b154130761078c1c982f1edc5cc8b831032078c1574b39856a2e6444f8b3913e119d624a834d182d13666278b8c865300fc46781e314390bf65c484d906e62f9c7798ef5065225c41d282fd05ca314c33a4a31857e28c260dc821183529be7798ef515be29ba64cc8ed09a90ca67658329171103560b080d498cf36b45c18dc111ee319a4e8c2b517591e365f3878d13a1325e0198b7c992b3b9c6394bef97de2dfa3b6c7a51522123c573410f8eda043a631c49918c5324e7a28f470886112c5ce4bad807e2eb2170c2e10b61203e1da8149086107b60f6880e992304cc09a4c8f94d215a47a849af9ea21c945348a11135d26b62cc89ac991b06a40d382e918f228fa645ce4b064d29567dd8a551f7932260d481a716b9321e11581ce990b2e2401f8c0a990712642364c818b1a2aa24cdc61b03fa0db44cd4c7f95ce28be02c8a2e98fb377c5f044e58456139263dcafb155131e64b687d298ef2bec2ca4b5d85d22d7263ac2cf0559232e7cb8f311e7a1dd43928b8f1e4a1e5479c8a691f2e232c5088fbb1f7a23ec4a3856113e626a2634c35918d131ce77e8be698e32cac4198b1498df00fc50e4421869a1082636c22f0e6d31ae1ac8afb18d3302c5c6438f87120e3c3324c678c2e13522dfc5bf17190d661ac8b8c98cb3d147a38bf30896110c1184c63812e109a630c4990c9d2c960bf837089bb3bac3a284af1d963cc476984dd1dce3d147a3837313d23bcc7758745095e3b2c5c48f311da6137477388f5164a0dca62fc24f16fd317626a8e0885ef02fc213832f05ed316e51f82ae98a7135432a4c51893218bc5bf45699e8a3d1c47a8568989f12643274c4d8be2312e34584a497032e043c44c478cea0bf4622c787165a1e222b4c9e90ad131064a78b830a661dbc27b4c3f8caa2dea3b5cefd17ce3c9234fc69f0d010b966ea8dd7138e08943b542e185c20b942de4c3b9f5e3c9461acf9d18673ce44d44c2d9c8e0c62615c43115ce26ca051c09b014530a679e87750f2a1c94534877d14223ecc7e18c238c1a1c8a610c09b0d2921de43b8b88976b1104046842e90ef0df45da837a8c1f183c17e4777812e044a2b6c77d142221dc3bb456b8ad615b410c441388262e3253fcfbb12663ef2402c80517051d667938f3914fe1d647a64c1f96fa2e242bb8726983b0aec0e94c1b8ee2297260cc09114a5093e54982170d4e093a3b2c7470eca2d623d7c23d0f5d24865958920982f0f3423d8470982b303c3c54c13842e1b8e371836298232d0c4fe4c0f8f0e1e223d0c3cd08f61e82606c971153d302e5c4847b06e92f5e5be85770e4e2e22535cb2b14d521e611d887917092e7e2998bd68c072e145988602958f38a45cf8e2a92472b1c5c3418f9246063a604c76d05e52f3635e85151002)))) (q (q (ReplayFast.packedGroup 6 0x924198432184920c823adcbd90eb52c865ec8f2a8e2b2f6479442fb85f62f8a14dc29b17c50c9e72683268c5337845f043fd8c4a2e445a98629170d02265c286c50e2a02241fe8b8a963b31845c642b185622e1a57bcacd18811e8632487a0940f281c57b476195861d82486c90d17190cce1998b8c944b31ac5c647778eee2dfa4bec97d17f128865128b888ffb1ff45c343018286288208ac1150601079e0f38b8c8f5f13143d748218c6e328218fc82118090c16182831e8adf2bec2b7440988122e420b2c16302c91d663ac8912950701cc5d5456582f632a44d140d5824a049c4dc80d50bee15945ea4a0396fe26e408c49af8ee226ba2d9cd4f1a9a16cc09b49af970e1b9c50141178702045a439c35710e51a5634a87ca830306045c2491d847a08fc4b6490d879a320a1cdc04307362e445c28c1090f306840ce81fc90e706845e7484f903e22ea1f0cb8d079a31aa18cce330ce1033e0678b6284fb09f418c439b8736067c5c88043171a0f845a18b7d056a213c5c382cd15020ab411d88a6909f29845c243e1971a2e241cd819f0c922df415a863507c2090412181f912da22cc1ce4827925e2e7a3e4cb890d0a31ec64247798ede128a316c75d1e7a1c947a88a690adb3ea45c88b8f1f2e141c2b644d589aa18b236ac65505ca1352319c3d907ae28fc319439b97062e440218b43171a1f245be82b50ef2213c49786d5170e21e41cd4779971211ec5c88b7f0ef22e445a18b1d16562e123bcc8270ef20d64209484f963a2cac5c24827861a2e223e4cb8d17222e245c18043079a19245be82f7125e171436a8779170e1f245bf47d394223e747d98faf1f863efc252c60d09491f2611c8b6e8ef324bc49f4729970e18245f48bcb05fa252c019806f00d603ea357c295053a096233ac90d067d16ee0eb8bb103a90a861508be08b632a0c5f043b19dfe2f9a199c34d0b7d010e0218b8514d62e245c68a9d06662e3c2cc8b7d190a0d64550804317120ccc5c78b7d07622e322d7cb7d007e0ad436044598702294a0a0c38102810ec601f83cd056a19244288c1687132c843cd4333971a0f345c48a9d16fa11ec1c48043171a2df419987b710562e0a1c4caa10c9216e2199c043171a2df45c48a9d170e00fc23d8b8516620f343248b95056a0d6445c8aa116722aaa17bc6490ce90ac630d8b7f0932026c5b3823d047e1a544ce42818d5e16320f3c3cd0c9213620a0c96f01ed04fe4388caa81bf12dc53540d7856a069c5dd40cf917a38ca02ac47b06fd012607380df1739010e5be82b505ee01245c2805516562e2401f80cf16fa2e2401f82b500922e145958a9d171a11ec36088b913920a040218b8d16fa0ad45c4803f08f6272436082f70092188c5c28a9d01ae2e2401f8459189e253c63b872881af2e3c2f38599174a321402b846108ba079c644852b064a31b2021ca811732067c0d381a905d216e45538afb190a1afc1a981f301ae034c02b834f16de216c4278b7f05a203fc35581b10b6216ec0a08333027e1cdc00280430761033e5c1819f171a11ec4a08a81117221cc0678b8e85032e245be847b007e0d341c4837a83cf2e242cc8c8503e611ec01f8ba5056a043c50e80a501321cb43bc40cf9712179c2cc819f019e07cc14088d5006e079c3e440cf859a067c5ed863f01da2e242f385990c4605ec15682bf05621f4c12c8ba7013225b40fe80371806033c0b185ae83cf079c0e945af84e616ba3e9cb85104a2c5c42f86f48ef328bc3844729973221cc41888330a662e2415a8941007e11ec6428a1d1706029435f846108ba1164523832f0cfb31fc21844dd971a0ed423b846c88b321cc4198831084314cc51c430d88422e3217ec2b5033e138c47942e183fa25b43e440f3864a1c12024c0f31b5a26ac14d872917c637f470587351c7e0a4c5c28b870cf6384c7108e371c960c9c1558055123a3eac41282f716ae2a745c48ecb14be01245c68b7d061a0ad423d803f15061b0436189c917c2381c5168e4706320b8416882fd1d963b4c776874504062f643ad8b89007e11ec15a8ff31e623f2c7ac841306b20d341ab8edf004a0ed41e782e91e3632345d78f291f2e3cf43ba84dc85fb2e3c2cc8ba509e632145d480570b5a08641ac83570c8e0c94271815b17060ba4450843085c3216c153805f1919043e5c48599056a32145dd896c809338fc5c28b870cf636b44d5829b17c637f47058e131c4238dc72583271d96297c5c480f30e521cd414982ab00aa209448e8ff305ee3cc47e5810f171a21cc1da846108b22e3c7cc8f591e36117c2cc84f300922fcc5b28a8317c2381c5168e4706323b4c1018eed17b21d143ad8f290221043e5c480f3170a2e1c41282f716ae2e344398b8f0b3213cc5be82b508f600fc64286c113921afc22e8ba900ae043c21841118eba3cf44d7410f864a0862079cb85170e20945c68abf171203cc1e783cb147e2df431a847b00fa043a079cb85170e2e244128b8d157e03cc03e8b7d056a11ec01f8b9505c21b0a079cb85170e20945c68abf01e6067c31a8b7c81e73b2c71f8b851bfa2e2402a8b87104a2e3455f84d90ef22a0c5f08e07145a391c18c8ed31f960bdc7f98e130cf636b44d5829b17c6382c7108e371c960c9c52f81111dbe3b9c394873505260aac776874504062f643ad8b7f1eb2) (q (ReplayFast.packedGroup 6 0x2d1458d40ed80ba0ca42d180ed171a2a842b78359190a2df21cdc01b003200744794329971a2e445c38b85104a064c5c38b850736261c5c880ed00ba0ca402e8b7d033e18d44678279007e2e22194cb8f18360ca42488b8c86532e242998aa715f60ca45be413f9e021d6a076cb8901da2e3409f83db00ba067c0c58b7c88473c6c3c5413f81da2e245c6810500ba192421140ed96fa01745c68f591fe6197c4bf8c5714f626144c3824d0ce212a4076863f170e2e1441281930aee3f2c5c888a70c4a16842d48edf0d9238fc47b8dad135637046e48c7d1c260a6c7068e210dda322c6fe8e07145a30b453b800b0e6a0aac77587451c3a3b2c5998b891f56067c15a803f08f622e43fc8527027e319c1348d391a6e1264236835915562bec63780a50d7e129c652867c8a4f0ad47cb875b0b523b7c7698ee71e62067c3c3856107623eec7de8b210a4e157450788cb0eda3c6c5218c6f1342058c57d85248d932e1c5c2882516fa2e242cc8b85033e0ad401f847b13a2043c63787cf117231a435f84f5041e0bf43fc84a70882023450344a98ce238fc02e88f71b5a26ac32f8985130e09346e08dc918fa2e1c709829b1c1a38843768c8b170a37f47038a2d185a29dc0058735055625fc7988ff31eb22d94633813f1daa080c77687450eb61b242d485a31dbe3f2c77385ed168a2e2476586d10f0e3e5c1d884a88da316641948b7c8d932e1c5c28b91168a17b2338ce3f00ba23dc6d689ab0cbe26144c3824d1b82372463e8b871c260a6c7068e210dda322c5c28dfd1c0e28b46168a77104a002c39a82ab12fe3cc47f98f59171a2e3c7cc86c90b52168c22f8edf1f963bac3a2867103263eac2b0813f16ca319a364cb87170a20945c88b45171a229c5c78b890b320ca45be45619daa080c773875b0ac22d9a338c05d171e2e242cc832916f9197e5c3865f17090e6e5eb839a8cbf20945958b148ac3273c1d844f38aee2ce4530804289533eac5908f3d0eea1e5419b8b6714d23eec7de88fb03f61584256897316dd108e5c7859916fa0ca60cf8328858b20644eb8ac880bb01745c38b85104909263268b8c80bb12a402e8b8d170e0b145c88a7b153a064c628864f1711062e5c6864910a218d20a7cb8717222d145c187730846254c0a7818b049112a602e8985130e09345c144918f2e2df223acb8d08ea1244235444388ea21c21c2c1390a050b165be88df00ba2e0c4c38985171a1e5c12687c8857311ec4624193968a229a02ec19300ba04145c785991711064e5c3819314c22e12154c929127d01765c682a900ba2df2154c193170e29845c242498cbe1b2442a821a83272f5c021413f9c26110c5c340ff8e621b4206ac6db0951020612482b880bb04145c78c1f073612dc2798a9d00862ce44108671056a2e24642838506ae0d4c01f847b01ae25b4318819300ba1afc15482c501fe04fc06a83a1074e03f404082188ce32e0c0828b8f183e0e6c25b8b85190a2e241a680430ce213cc1ac8a9d08f600fc35f84a711a21aac5bf8b3907c1046e048811a8d0320543404671970e235c40f85f0888f2fcc63288f080ab162c02a427d8ce222f413e4055807e0152082cbd7020908c62238230934f06ac540493594ee3baa459cf4f067d08fe11f87188be32e1c3b388810be10db61b68a188f631ec445a488b934e0bca42bc61f140120f640f886b0e01208e351897b11a11e5e5c4835510791d8e40f886b10a50cee5c88b4317a10c86190833a8dbb275c358413d972224d409e465995ba2b522f8c4a9185e215a273ca2d185911566a787371a990e460698b9c854b0ad40cf8ca280bb2e242c8805c836309a430b419396fe27dc15a863510b61c0c1528b9905a22e0c2e2815f0d5624fc0d8880b124a0e440c381930dba1b4439b86c087b33bac1ebcf010e290a961eb83d905490e4e7cf8faf1f8a183422a83210be20cea1c3c03f08f61b0a082c043153a2df45c4803f020a0e1c5c6847b16722e1437183e116fd07e63188658820b2e245be8a9d16722e3423d839316722df45c68385171200fc5c282b508f622e43608a9d008607e45c4803f056a11ec36084e717061e5c10f810515420d643d041f983f22dfc4fb86e7170a2cc43cb88e30d56208c33687f90e6e249408387cc83f32e0c467870303f2090c120896d0fae0e721c9cb8715022e640d381a915420e4c2dc447196fe1cdc43586a10cd9041e1ac8412820b139c5c1847b056a00fc5cc882f054e0904082810712da222c1eb8470870b2e2423d83848c6721ac379438796a6313a1c2c34d10ee0e141c38471116618ca3a4c8350e921d8c5ac4b9f98e60ec456f8787143e2dea3cbc31f0a662a843cb824c88872e146fe867b187d08c6226844304612dc67cf8faf1f8a183422a8249057217c662585f11f7e3f0422f8f970f1d2dbe3c4875881ab03545c74b67964230a209fc13f171d2d8e79f8f5096af01142964b4f865e1382359cb4f0d652d4e3de8bfb0b192b7670a8b8719322dc456e4b398c922e3212fcfbb04be3ef24a3c339128e3ecc22f8fc30f06308a255cb8d092a12aa54bc3930c9d1ca65c8872916f924065c58485120129e65be8a9717151c4e12080130e2520a6086812b14f11d9641487648e832e34326872685571d04155429385260aaa3a1c7410e850cc614987428493) (ReplayFast.packedGroup 6 0x2a2a03dc07d00f515161038029164515065c8854517ba15024d3c64d134d1e4609a879096df0c4c5ea4b67841a173a1bec92512c625c41be49b3971a193444a471d905a2ca458d45f396fa00fc38e450197060b4c2f943ed8a02058427e83ed00da26ca238c88108e104d609a8c91025a14b23c8caf10f2214b25a9cb8b08f2020c1f542a3859e23541514827959a209a033c07300ce099259ccacd151d00a6103802905152c2e1c0826d13712b765ef820087df10ec1f74ad5807e2e2250cc08314312aee34e81290e55112622481fc945f01b451783f294e72ca458b423f810608fa518cb87115a207c29346038c062e124ddcb7f152626ea27dcabb09f527be197892f08550fee1fd8f4489272dfc093849302311e263228b8c880b2e3c10c831108090cfe4b987891e621e545348fab17223e645088fb3171e1e0c22f833e819f033c5c249eb917e21524cfc96f0d6124567a784ac914f20b44f5485593de2e12426cb830f4a08640b989e68f6305f416d82648e3b2df4052871c8e43014c4b0471d87021e4a225cb7d041a1e941c0808701ed08c622582308ddb1f0c4804171841a05c4103468396162e3a2b1cb29163d046e5bf8121023512965c8820d04221e941928a7284f7025c13d448780da158a240c82d042e1d343d8447396fe2e1c04d82db0d06107a22bcfa91f3e3ebc3908fc509490da6243891485d72df40438481025e03c2038cb7d090a2722031c07100c610b2124cb83033e21520e3c5ef170637046e487308327381c4c88e230dd901865c68061172220dc0c9406192fe2e3441b8b8f18ae2b940308b7f093209244c289870b1a29ec2e6866115f62e240e38173041a279c325831f1709071e0e3801d064a318c3828c2b167205e44b6836916f9071e5bf8b8d18ae071c4bf8b8d16fe126453d80910e1201c442641c784321e9401e8a3112de2df423d838101ed01865c78249130a261c2c681c7172201840bf817308ae0c942e6866115f62e241758afb106e26144c3858d171a0a2459981d703a6058c38e8b59049d115e5c781c7172201840b9883718ae2b941248473038e2e445c6883718ae2b944c289870b1a09242e68afb1712229c22b845d018600fc5be48a797122e3453d897f0862031406488a708b61afc01f8b7c914f0da45be4473930a261c2c68a7b12fe17343308afb171211cc5c6845708ba0a24564447395ce0baa127c533049d0bae10c87a5007a0a240e941c7906e064c5c64061971e09244c289870b1a315c41b8ae516a62e3431f8643171a2e3c1248661106e261c4c2858d0b9a2bec5c48ad50422084c1068add12fe315c5728a7b038e123c2398c2b064a1e94220842d00c6018407b41c7971e09243308837130e26142c685cd15f62b541098add05fe155c3d28441171e26144c3858d049217341448b6705122e3c5c68837114e261c4c2858d049219842e68afb17122b544bf8c5714f6058c0e38bc905de267c175883716b2216447842eb8a66093c5b7806105d52dbe384845708ba0dd25b3c9f116f92d4e5a98837049226144c3858d0b9a198457d8ad5171a09244c289870b1a17341448b3296a72ce419285cd0cc22bec3d28ad496731aec2a385dd0d312cce5be89f11712071c23d89c895bf0d345c44add8b9a198457d820f15ab0a2414a81d7040e058c604864a95932df45c4803f1392204a539cc2b09c128b65728c6294572d942f78dc918fa38241a380cf1709283e2c58b8893870cac4e147238c1a1c8a503cab5154528061088582939f3ea45288faa8acf0ed4512427d8ace09f24e6cb7f02423062313cb7f1a72240c3134683970e05c434149af906e2732434c819014a21a24cac3d307d9254e216825b81ea2582050c0a10156096a4a3c599171124fe5c8880909c124562cb8914925318fc3218b9c91e32e1459486f290b70b3c46a885a91bf3eac4a38b9091a32c9c58a48cb970e05f431c41f985a607e2427c8d9109d22f604c861c911312bc3ae48559522081a301c6cf0c051fa66a787391a991f4e24a805101360b6c08f47cf905a2cac58a47c99256045234dc69b186219b23b9c83714e50e6606383988edb2e3c3b1cab50a49155e2ae855717390e6605d86ba84cf099c1cc474f86de304a398c8f718f91b2609382448c3b2e1c30e817d04b112465c3861d132907fe5158c2c822f2dfc0ff8116867f3cc43ac8795095a0cfc3e9408f96fe0484047419996fe0b6c04d8499083d05360a68199130507060e08aaa87b73b7c3ab874f1de63bd456f8eeb12e2297c44480ed9c660c9a02eca9d01da12441ac83db038201744c38b8d0492163463d8c8516f915de57d8aaa8aeb31e40fe44f3891e21c2246c6e5187a1232248ca9d01da0f6c02e8577130e26142c68aa087b701745c384f31709017602e849107b61b242ba8b7d0b891b465c38b51135d1b260828b8f0b322e221edc3db09222a7457d8aaa87b3297c1ec4671913e2a8232fc13b0ea61d8a312cb7f05a61dda2b7c8b7154112465be8b8d0ade2a7407683db092212a22b7c3591909158601f847b0d81149e3f48b868953261c4c2858d154112461ed8043170a2e1c50443db89222e3202ecb85153a03b45c383db170e2e145958a9d01da20dc02e85a317222d1458d43db94c22e340218987130a163463d8aa106b232145be4329906e))) (q (q (ReplayFast.packedGroup 6 0x26525e1cf3112252d7e1e683aa880f05ac20349e1970a275c4f0415182a22582532cb87103e236418b4a539baa375c5ea8a7f102a23dc5c1478d8f1a31ca048cb7f0122018c52943b198e60ec45d187868913122415e8a64829f2e44567814e95bb0e745c4445181062df2227c451089e2a422c2c3550c8a16124c6c0f508d905ee46a817b03f920164028c39131903465c18b871722168c060404987d60fc4068804893970f4c10c8a9b0861239e1ac846c8e43051c4734705953a168c55046ef90e607f2359c47717190be656e828a85eb0be417a42a98a660aa2335c1ab096110be2178705013a0ff43354693970636fc3498c408373064c64541b5837206d4377449b987e2e42089cb7f09361c84089454f96fe15342a78381093204744e58b5689a322b426886b290cb219432a4a9587fa30f21cacba9072915ce1ac8afb0ae616523a8cbc3171d03065c18b910cce2a5406081d68e8b1d143a88ba31dd52d6e5af8b5a8bfb2bec05245f98bf217f45ce462f95b618ba5adc0f516b6312230bcb650c2d31ae31b864117392a5e5c68873152d126e028849b022531861e68aac98b30484048811e93b72e0c0be89da9897008c00e89951715196632c8c2c98932e341b08464817702ec06284309883372463e4bdd971a25b44dbc47b08cd1ae635c8b8e8147028c5c34919897626da268c8db11590bc626882f117b90fce3d686610b9a2e245c78afb1231031e5c58b9104320f4c19283f3018e1382578c0290b06081a54dc32515350e4636080c3072129065bf855514a5267e564819d03420d92221c47f088505265bf8499148104ce0a483d3057604cc57848c38d82272443440f79186267c07b4531970a209451140739c4238da032c06500e610b2294c5290a620a2a533cad714cd2c8e1da8b2295fb16342e9492397160f4c57e8b048a6b00ac104452f8a5e14d230fcb870c3e248a61fc7e7091930f65a2892293f30ed41e683d11716223a4b5c3fd0c3e2c6a12ccb87012609645c283fd0c3e1c7230ec1630f511246184857482a7054c4b141d7970e05f401484910c3a0194604403d807a08440e940ab814e02ac0eb46b5979227e435a8afb0f51065e0cb86e882a305444b54c37970a20b42e54bb98ae22ee261aca9d154130be57d8ad506e91ae635a8c370d7130ae6fe827c98371ef460d4c29861e21da2e9c533021915161fe85d284c715141314b4f8f6e2b3c5504a6794ce2e0a563c5ff075526de0ac89b68b132bec2c48aa8944720042ff86f681e304c404380f0943b2e24242803f0f390c1e106881886070c1c18144df807a137a4dcc80111d51506197854091bf0bbc18a86b48c072e1445f86028ab729a4256834111bd155651185550ab626e244bc3a517110ece6eb8dd51c5238ac563889707650fbe5c5808707dd25a610c87a5007228720c4c969077e2d3a0a9c1890aa6054c10d48bd917a2e1a611c6ed03a523864708b909843024c3844c1f9dce2e7e6398b9f1de917a656385e8933b188c4ce463b8c760da21d5c61b075530660b1874b17590ffe5668ad717222e0c19583fe831b2dfc355818c8acf159c5c64a4982f2102241bc985130e20dc16c8ab50b9920de5c4874116f917a633d8a1f170e000c5b9821881b7015c06585e901b519b65bf86ab13ee238c373866c8fff20dc524468d8f462b3c554448d891a2e421c8c9c90d1a1ffa06dc0db0721092e15b824a835306a45404515971e056c25d8514982f067c6374c13971a126426e4c11864a10dc2154c098a8a05cc10c4977971611e44bb48d785a2235c1534be7971a2f9c1aa8b8897cf2e343268be6980b186c1dc890498070ee458a48d1930a23425fdcb290ded1dce40085ff0ee51b5e36b874b10b21c025fcc17f10c52fae022811c97d32e341aa8b9497cf2e34209847916f92f8e5f18b7d0e4e2e225f2c20d02c2076a5f1c64d1719175640085d516352f861e68abc92f329ec1da897917152f76365896f0d852f6e51f863486772e44566833a97b32f444b9410d959a2a82080c10d02022c4e566893c8a6b14d41454a75968629d46248b12973f31cc5cf89711de525f64a7897c96df2e3c10c852d16dd2b660bf817d0cd50fa65c186ab15b60fa2241cad909052f5e02986ab0cfd27ee5c48355150d120e4fd848296e311e440b4b1d82c208342dd4a2b930629aa4d1c32d179d221e5c682e9163911560a28143120611545bf42fb85f6375414d89ab1b5a2f946eb4275970a2e1c44382748f832e0c0d287c084a304841284525971e275c2928b31170909f613e8b848aeb0ba42ba424f8b1a093a19ac3351455197e0a3865e907b20f45c248278202209a0b8c171170515862b08b7c8aef162c2bb4387870e2df202ac35500a9115e5b884569303162c63d471392fe304211ec4cf047a268a37bcb1b18b22c521e4c6f7170d08fe1e4823e87ab0f54121872c86d30af41b4469b8d362dfa027c35f009d1b8e4c086e2801f003c38947c5971211dc3e2480f986a203a26bc10d02562d0c26b4bd5803a00644e34bd18046007c4e34bcf8c4610a22e3c7a30b8d2ec65c1819f12852eae4e487a4974f30845bf43ff953a2b345c8862307fd00b615f802c8ff72e4431184e2897f1fec25f88f096470f4c5ba49eb8e9627aa128cb910a5a0944204832502ea0e02545cb7f0136) (ReplayFast.packedGroup 6 0x67c15782b516f900de2228348801b15ac4c289870b1a003457d8a0f0b9900365c68b11025615ac1f48985130e16341118169019e01a45c188dd17422ef456b80b114ce05fc01b84ab00d615ac56b822314f600345be85c515ba15e4254406b96fa15ac4c289870b1a033c5c18ad701622374533817f170e08e430f86ab044629ec2e284a916b62efa01bcb8704722e4415f861b145223840eb829101560afc01b8233045608643fe806f00d6325c07d403783a600dc5c440ab83fa026438b825d015601ac10c8af316f9075e5c3823906e2316a034c19f0ad626144c3858d171a0fa45c88b89059617341008169019e04ac5888a7b00d22a742548359172a2df2034cb910c3601a40be82cd040628a446c88dd0472075a034c2231722186c5c387ff057e00f417a8b910c3601a44288b7c80d317d45c68b910c36176416f817f1452102429d8417067e02a410c83fb044625b460086c500d216ba1fdcb9516f90cfe4f88b7c85eb2e3c271892d04322df41ea8bdc85bf29745c242cb8346168c2c24203859a22ec0cf82bf04720aba100c16914f62e2432741698c922e32067c0cf0c922e3209bc72d0431033e588856b16fa0ad41118b8d14f605a453d897f0ad60fa44c289870b1a2df458885cb16022f8c2e68b9b09522a742f18c3117222e3425b88211d96033c5c884b7170624b430d84e3171a208424c8a2508ea0b7c1c0870f15b210242a5844315220aec1658007040201945ab40cf9a6e033c51d8b8916b23004327817f092e18642d740cf825636b44d5829b0ad6349c5b285b11c1a29ec4bf8985130e2c441f485cb18ce3824337800b0e6a2e4430d8b83096e138c5be8b9b1e6216346e08be309522a74496813711ee0d1c06783270556176c53b87451f3212ac76f8b8d104217342f18afb1f963d6476982030eb63b9c5c48c010c9e125c5c28dfd0b5e04d433384e116f210245c38e1307f63c6c0bf867b0eba1c545ac860f0e4a3cf43a3878d0f0e0cfa0b4cb8f17122f745c2874d070e228c04240cd8a3e02a42158165019a2ea40b482f50d7d186609a84088c230d5c1c545e3971a104c23d8b888bb736b46fe827c8b972e6c5be88030e4e2e222e4c1e1081112ae5c68adf09550fa62b5898707d2260c3df85d30f122df45c4872687d30fa45c245a5817a19f21f4c56b130a261c2c6802f16022c442d28b8d16fa20ac5c188dd07d116965c388d90ffe1dc437c8ac08ad72e245c686490ad629ec5ca8b7c8ad72e3432485a5033e15ac11185c9048625b45c445c98c6a2df22d2c56b171a261c4c285c917061aac1268ad70b4a2e1c4d38b7c8b932e0c4c3898514f628e45c6864906b22e245ca8b7c8ad715ac4c3898514f614cc51c8b83033e2df40c58b8882ab05e40aa456b94f62df40d5818b1711158e15a838682572df42b18b11130e261453d8b8d0c920ad45c48be90c9e0b642b5812b070d158e4c3898514f6260c10e85c916fa2e2415a8b8d06b219245f4835314720b645c18aa3033e1f6c2b145c9971a192453d8b7d172a2e222b5cb7d0b9a2ad45c78b89171a125c24785c510a2043451c8b911706186c25b8703170a18444648bf90805158e31881f918be1c0a241cedf1dce1e321f5cd4f0e7635321c5c47906a60cee01f834e863716b45d243178a5a15ac19d42b9971e2e2453d897f0cc6121a0fbcb89062a28820c8c5dd0bc6119a0abcb8b090a0ef41f582ef062a28d208acab10d1100be5be802f171a0f345c4808b85722e32017cb8d079a1864566802f148a19245cd402f8c322b344468b7f06362e3437e8c3101162bf42e98533125622bc44e87ad153e2e640c885d3173214cc57c8afb159a2bf44958a9f09062e341e68b7d171211ec01f802f16fa11ec1e68357123a2e140ab898513f900be642846d06ee104c08a80f5071617844c2802f02ad06460c88af9159a120c5be8b8908f617245be8b89007e07dc57d8b85062e20e42ed8a3115662e3c58e83150ac5172640d8b8a8ac7129c35f41918e1a1c2c4b04157970a07dc4958001159a2e2c4d881fd02ee1ebc5c78b290ac62acc0de815702c628cc11e86e482af2e141808b8f0322172c35886e90b86176c2e488ad12de1f9c53887fd00062c140ab8b668c332df43c4872717110c6e4468b7f0dfa2df46188b830d560c6c5c18af7169d0c6e3c4872717110b7e16f86190c820c6a37cc8430df114462888b8a911b079c5c4481b895227f45c24695963a0e022b3c35918262e22288c437141911ce5c684990ca502de23c8566813f011404f408b96fa022c3c487271711022e5a18b45170e022c1fe84730bc22dfc04d8b8d1036144424c8c61170602dc34a447381162dfc5a18b4507fa2e3440d83cd08e62e0a40dcb8d169e2e241ac847b12191bae1e68198825725bc4f58b8481172e341e686fd159a022c2c6812b0f121c9c5c4412b954219245cd408b9712022c3c4872681172e345c4847b187a253c580892b0dd62b3454f81cd022a000409583cd0dfa2d145c38b0315de2cf459b8af91006174c5478afb170622746428b99007e0d5c48e86bf112e0ebc045897b12ea2e1457d871f131e206c4468c3681172e3c3d78b1d03fa022c10c488d911a086a61ecc3d0c922e3261ecb8d092a0f343278b8888e72dfc24c84728c5f18bc5c14c3985de1e5a4cacb8b0772)) (q (ReplayFast.packedGroup 6 0x176c543466b8b26135c53d898b0b1a119c201c3550bb50f664aa83d886bf100c1af466786a61f72314cef50c5117a64b985d6864f385470e85e9064d0e5e76983968cc72b341af46559d962e247738c1f18e62f64629439d84ae0e722e5cc5d0b9518c65c684990ace2dac086462b87321a62314cedf1929187e5bf84990136211a30ec1a50346043230ccc15067917e633082ec87330034490439787320e5a1b0cb8d076a26cc304807f046a0d822fac9830f9d17be4c387ce8bd337f462945e5959a29121ecc95b1dea3b7c1ec44c5898a1a0a2f1cb83033e1f0c26145db86b22b3455044d3953a2a3c0214183970a2cc40c1890909a61bca04fc01d00362dfc1c0809e8aff2e642bf8aa08ae315c457d85cc8bb316645c4459b8b36003458f44f79e8a3d1c47a80c913d2278c27b45d78bd22e022e5ce1d068d0dfe18a837e878b0f145c645b1972207f43d584b30a8f07c420443a3972212dc27140bd804600745558b8915f62b541878485183a1afc1d083a3019602f42a385a70bf226522c5c91909c6086222ccb7f09321162219cb450865161607a89628af300345cb45638ac62df2274c58b0b0912a659a8b88885f04fc1ca83fa883712a45c643cb9b7e10ba1cbc3d708360e565d18ee6819b2e241cb80cc841721c4524412396fe048c5f540a1879a0f440508b9104160e545c2823b104a2c1c5c3817715290e565c482e903562df21afc533151d0a8e1a68b8884170f341da8b8b07a22c545958b8481430ed45c583cd07a202845c78b27041608ec3cc420b87a20f34425877a81430f2c1e7857913320b4c2d4832d076a2e2c1e683d100a212842d885cb0142172c1da8b8b07a22afc5c240a1970a2cac58b84e904162a245688b43170e0a8c04d87d3179e0d7c05083948b9708ec4258825170916c61e683d107fa2c1c5c24579876a2e2c1e683d114d62e12274c3cd07a205f45c3877b076a2e2c5958b8486630cc463e8629154a185a202c4e908090be617c8b82868f37f45c28b2f068e19ec70a8c528ad7275436e45178b320b12289ca9b0d75113e5c1828b078e0b7422787a489ef17a462344d3857e187212bc64906aa24741ac882b17062b5c4178aa084ab095412b8208899b2e2c18a85ff16a512ae63e88f6895312541a684dc823f0b6c04d811e888b2e2c1da881681e71e94079843f8f4a10fc2228a9089232e2c59886ca84cb1f2c1324489866a264213ec3d315fe0862132c2db13ba186c5c1817d0136215c13280bf00ce09f223ac35d0129114628b8bf50a25110e4ec823c83ff3b2c5c483d7083625cc7738bd116e63b4c62e81fe84d309a463e8629154a06c2217c1691b9218a43498dad036106b639981ac8373002c19a873500e606e207bc0f7170904ce0998b7c88373c0c38a44159e062c821fdcf030eb50fa67808b20877729dc3a2439994ee3bb21b8ca5f0e890c9e71a8326868f38d461642fb85f6382a19fc2fb1c190a6e14d8e0a866b0a6c706400b8536002a191c3230ca90cc65b2862a85eb2d942f7426984d218aa16fc8350dad0946091825085972dd42174015802a1242149c19f12d10a4619a8c2a84fb30245c1417b947e05ea0a7c14f1705093e19a827c848720145c1424187722b1a119c3cd12f108ae1dd8a1882ab06740aa422989a62dfa081c103104d089e09d872082573b2c095420396fe34e4481834681f70a846e082fb01f62d94633420193062afa0f3cecb0255075e24c8414835b1cd40d641c7856a19aa0dccc8b052506b60dc8292825706b43a1812b1b5a26ac14d8dfd1c16064c5b285b0835b04ac6d689ab0536002c39a8dfd1c1504ae095829b16ca17ba095c00b1bfa382c39a83310e8638fc0c9812a835700d40d9835715e904ae5b285ef038e1a4c15a812a82d309a42f7412b833e00fc3cf8be3171a198423d8b8f0b321a145f2839081f73834704866e80e72e1c709867b00e5034609080cf810e03f2066c3110cc903062cc8be480df106c4ae406b96fe34e448181ac80d331941138229192500360068b7f03ce2e22020c8e7147100de0f58408801b04ac5888b8d130e26142b583e90b1a00345498533049e00dc168864911760a3414880410b1a192c0378b7c80832e0c020806f16f901062e684a9153a2bec15f8b910c362df402087a903a6029410881e100d22e4430d85d70b06102459984fd171d01a65af8b8f16662e240668218806f2e34324800d130608742b58985130e2a4c2c68b11171a00dc5d0864b03560afc157824104860d8456e8b7c806f00344c1821d0ad626144c38a930b1a0fa45c88b8300d21794035803680d32e0c0cf800d0ad626144c38533152616341f48a7b00d201ac5c380c101a22a7425440cd88f602ae29e83990d7d01be3938b8880d7067c3ff82bf055d01a65be8851171100de2f288bd0f5500362b58985130e0fa458880cf001a17742f28069001a17741f48b9114f615ac2638037100617145be403792fe2e341f48b91001a12dc5c7856b130a261c2c684c70b9a2e2453d85dd1622033c168864f092e123c14888bb057e04ac266822315f6175c30d8b8305be05fc5be8561070e17145ee83d509122b544f88c1708f6114402d84a90e0a1e9454880cd0a7a0e6454d803680d32e44266806911ba2e843558ad7057e0abc0cf8a3f09ee02c459240699706) (ReplayFast.packedGroup 6 0x10343278b8883f711cc5c541ef96fe12644b68097048d07ae5c8882d1656037c47584e303f621e4458854f03de07ac47041fb96fe126404b877708b207bc496413d8bb22c72095c7a516fa11ec01f859913ae2c7434a86b0801f067c5c6800f02562edc53d8adf0b7d04ae00781fb17220fac17a805306662df45c681d70d5637046e487310d4e1a8476f88f7165220b47f9832907262c6c798824117160d840078ff306662e340298b7d03ae23dc76f86a10d4e1aac6e082f51b921cc41f581fb17222ca4194882d16360e4c7988241171611e478e8489159a3d647e586611b5a2e247658617025600fc1938371095e04f45be8b89171628741a98357179504f619183d9027a07cc30442419a4e0bd42448b91159a29ec7ac8b2916fa20dc4c28987130611bc6d6858d0e9a1d94527861717123b2c15a89810a060c9c095803f08f602940e8837116c228944b985b3027e34dc148875d1da63b9c63984151e7a090461c87970a1a1ba2120cb891722141c7e58c4f0a1a09020fdcb8d0666003c02981d70d4e0fac0fd8b29105a2c6c52d846f171629ec2338b8888df20b44c289871306163452e41fb97120ccc5c681fb17160fac53d846796fa0ad43048895046a18420fdcb7d03f61c9c5c441fb801e0fac41b805306662df45c681d70d5626144c3858d01f60bd40058dc11b921cc419a8735165220b458d86a713061d34179886d11ee36b430b83270556385462e8e1d056a088c1c98f3114f63d643508ff31f9617341b98b891d962bec56a8ef508f60dc401e80a517e619cc0fd846687d7003c5db438b9d960e5a199c38b171a2e1c4fc833317110ec607887a487170e2c5be8b890e4d0e2e7ac82f507161aac6e08dc90e620cd403986a70d4223dc5c68b871c2619ec0078b291fe62df47e58661176e0ca41c98dad14f63cc430b8c5d1c3a0fac5c58479144a34dc5c5843d1e3a349c17a8dc90e620cd4039800b1c262e1c33d873d11ee36b430b8c5d1c3a03b41558f311dbe2df476583db095e1d742248ed3072e3b9c79e8f510ab62f0c63983b11de63bd44b888970d1637f430744499c2638745c3867b063237f462943eb85ea002c39e80ed05563f2c7ac8b7d130a261c4c1858d04461d241b9850317123b2c77a847b07b607ec20943998fe21aa4240438b801e0e2c5bf4393905a2fea1c5cbb70e362e2219ccb450e390c8e7cb8f31087a18b2102c205170d0c6e5c58f1d087a2dda10bc03f163a0c5418d420594fe2514108820501a9060e6fe8b7d16fe240c69c8e13170e349c62983230c4e36b46e086030b1d003e5c48b8d079a003c4288b7c81ab220c06a40c787de031a078c0f116f905765be86110fae26d40fe410992de1122016cb7d007e301433480870f4a130c084400f96fa003c5c3882b1719003e016800f073100b65be802d0c122e1a016c00f14122e245c68b7d08f60f342f282f516fa2e24007846f0ada34dc3558dc11b9212ac19a80731c261a9c5c885b9171a0f341998edf0c36207c35084c7007e23dc23d812b1d96003433089fd168236b459d861718ba387434483db16c205742fc872d136e00b40c18216857f25cc00f818283f72df41a68edf16c237f409f8c530eba0c647698ee718e60fa479e8f5114d20d040fd84ad1e9a3ce4792838b1e35060e7798b2d06ce1b4c4418182842f2df45c683cd06663b7c33d8d2705ea1aac6e08dc9095623dc30b8c5d1c3a11ec01f8dfd18a60c647698ee70b8a26dc7988b91098e3f2c7d58f59166204fc63984151e7a1dd45718a690682067c15a88b90c221fe478d8f251e723d3425683391f661e0c1c9833d0f16303c30787e907d616cc4c7890b17ad00b640f8b310a0615a43fc887b12de00b20aec00d17222cc4111819d02f2133c0aa82170a66201c4878811148e058c0ae883b107a0cbc57d82bf09c200f449945f9971a25b45ca45b9993e00322b6cb8d08f60f82237cb7d17122e3423d83e116fd0dce4aa8957154109067cb8fa906e61c947798ef50ada0ebc647400f9716003c5be8b89090a1a841f08b7e839b0e5c79e400f96fa2e34415800e827b20b45c485770c3a0dd41bb80c305de1b5a007cb8b16fa2e2424286d9170e207c5c58b8d0782003c5be8b89007e121453288d90fce11bc56686a7027a2ca412085f9168a067c15a8c870d6a001449382ef039a29e454f87a506b2290c61785b88db30f845bf46d78602303410d82250f4a27822dcc1631291168e5c4803f090a0c5450e8bff1749003e5be860917122e445c684c716fa00fc5c584850c360f045c3881f0bf2067c15a88950b462df415a8b7d007e2e341e08895113e0d2c00786108b4716e44e4835106ae18442e687050f5605e40b78afb14520a4a120c2411715003e4ec800e89d30b343498aa0898f168c26384e88d8b1fbc3f98aa88d6303dc10c438b86ae0ad41c54699842224ca274c1a309d11a4e0298a9d0fe60be22f2c25708cd172e3ca855a8a4f2dfc169811c83af075c5bf448d8bca0404515420580a605fc3f88204827b2e1c40f8b91159a306c5e9848d027a1cba1a3c4d5068d13066e484aa842b014c3f58215078d126e70a85ca82ef304c54a817712d904f65c8813d10d6149c04e86d90dc2126c2608b7f065e0ff424c8b188c53255c4af86288d130c9c33d80ec864f3174193467d93f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2c0938b8b087a3cc478e83311b82185c47b82f5066a31743378e131c3a1a240058735055611241dd84af0eba3b2c1cb8f3d1ea20cdc7698b91105a2ca45728fab043e05740bc82851dbe3b9c7ac8a6914223ecc3c186491fe6156c391891304063f0a093c5331eb229a45088fb30f0619247f9855b0e46244c7e1862914fe049c555427b9f963fcc3918f591425080e639824114fd060e3df87bd01c22e3c416800f04022e32093cafb007903865c68b7d105a03840c181a5040603845c68b7d056a2e44311805317122df45c58479076a23e45c881270239060e15a819f0305091e5be84790bce0cea101cb8d01c220b410182f51b5a0cc419a807300161cd43db8dc10c2e23dc7098c5d1c3a1a2415581a516fa03845c68b8b08f20ed447c843d1e3a3f2c7988b891d96168c2cc844906e23b4c1cb8edf042e12bc7738f3d1dea1d746398795122603ec2ff8ff31eb2156a101c19f16fa0ad40c141fb96fa179c01f835110f107be5be803f17760d440ae4183971611e41da88f917220e6c29685cd15f62c74479881712ee0c942a28083127e138401984ed0f51049e2cc8b1d11e62eb427684e2823b2df42cc8b1d17160c542f38479076a205c5a9879b02b60b8207dcb890b322c745c58315143a11e41da881716a60e22070cb8d01c203ec0cf8b910b9a2bec0be8b7d056a045c274411b97220c942a686ba822f2df41ac8c8517120c4405d40fb833e20b45c68b7d170e00dc15a8b2b17122df423d803f01762eb445c800502c61a8431940e1971a2e440d287bf0f7a260c4168b2b11d6037c2718b8916fa0ad405dcb7d08f600fc2cc88c2809b2e2c5be839b163a0f4c5c8803f090a2eb450b88c3102e0fb4572832509da138201bc053006e013405d8b7d0f5a29ec5bf8b8d03ae2e1c3158b8b08f218c205dc04d006e29ec5bf805316fa2e3424c81d7170e18ac5c5847911ce04345be81d7170e18ac5c58b7f093229ec23c88e7168a069432d80bb171e192438e40bb96fa075c5c38b45105a17543158b7f09322d3c28882d3023a038408b404d80a62e445c6804d0f5a01745c78b7f093200dc5be811b048e0b4c04b811d02460494093854f17122e3c23d8b910f5a126453d871b08da25b4265817908121684494829f053a18542c5405d956a1732026cb7f171a12645c8803714f6014c416804d00ba2d2c07d8b91006e29ec5bf8b8d0932014c31280bb171103ee5c78b2915ca24143d28b8916fa2dfc24c840b03de159c3428179033a1c144f340bb89b2077c14e815480bb2dfc5c68499172200dc53d8053105a2e2c62b8985130e017405d8d391b5a09a447b80371716261c4c28b7f009a2e340298b89073237040d88c5d02d2002c19a87351d9603ec3a183731dea00347f98f1b1eb2126453d882d1f963cc45be8d271206075c101847b01162e1c70981830d12239c6fe8edf07b619ec18c8aa10c1e12bc1cb8ed30c52303c79e87590ed2172a05dcb91006e2e2c62b8b7f171a1264029882d16fa046c05d82d316fd02ee3bb80d3171101765c78ae517120e64169861f033e13644e98b8700c2130c02e80bb0f49077e2f386ee81a7179c439859910f207f4404812b02b6191a026c04d0f7e00dc3de898317161edc0298b8d16fe20b40d28b9114f612645a58b8f16522b9448287a505a6130a026cb8d16fe2e4401b8a7b09321efc3de898317162d2c3db81a500a6077c02682d316fd013608e84c3009a1f0c10687a50a5a2c3c19283130692188430a852901a62a443038b6e83bf20b4029803717222e343de81a50f6e1efc4c18b7f14f612645c58b4b16522b9448287a505a6130a0b9cb8b10e616641db8b1d010625da0b7cb4d109a242c5c48afb0be500de01b8b7f00a62e3424c81fb063a2e1c32489ae81c31a5454e8afb155500de01b87ad17222dfc029882d16fa07ec5c68499048e025c169811d0cc22e3c2a7816f16fe014c5be82d3105a2e4424c8247012e19845c7854f023a2cac47580df09c613841c0840d02e624b443185a7171211ec236896d02b211440738bef04f603840ef85ce84f72df40298b7f05a604741c08b91053a24620b7cb8b076a11e41b0838108da2e240a0c359171e2e444b684cb02b224b420884fb0b5500de0fd8b9116fe014c5be8333171e2edc2ee85df028206940ce8b8d0932190431b8b8908f611b41ac896d0e0a025c3bb8a41006d05065bf814109322e320a0c1fb06662e3c5db85df0bc217745c8882d165223ac5be8b7f00a6046c25284671716301413d814116fe2df41998b8f176e07ec5c885df0bba20b459488eb00a6046c25287b705a6130a0a0cb8d0816173423c8afb15aa2e244ea896d16fa05e4259816f02822762233c1fb105a2afc5c64333833e20b45bf8b9116fa0ccc5c58b8d076a0d8424c805308ce2dfc5be8053171a20b45c8833317160ed41b0849916961e943db82d30985119e205835907d60e0429343eb97222c7457d8bb90b5624b21b0cb8b062624144dc8c4a86672df45c88b7f00a620b459580df11d62e3424c81eb023604f417e42279c56089c7144023804600842544323827204ec5374145828a051c53742418032006c25441fb971a2df40298b7f03ae2e1c0fd862b08e62e2a0fdcb7d171a2dfc0298499001e2e3c5c8824705a6153c0fd8b91105a2cac06f88eb09c2) (q (ReplayFast.packedGroup 6 0x14e4398b9102560c942a68c63127d00de15a803f018100b61da8499161d002e5be8b8d001600b43d68037053e06bc0d982e901d100de016803716fa2e3400580bd170e0b3407880bd170e20b4595896b0f5a22fc02986ab0d4e04341ac85870826080455f8643053a18fc3a583e714f6239c0bf848f04120a2c13080d901662e74139870081e32df45c5800b005a1eb4330810d171e0d6450e40e98b8a043205ec7f711ca1bf4331402d97122df415a819f005901de5be803f08f605841c8402d80162e3401685db16fa11ec5668981159100b60298b8d034a01dc05e8b8f001e002c2838f97171610f478e802d1f52349c17a8dad06620cd447b87b71b82185c62e866f006e03a45be81e71e623b2c078882b16f903c619c871d064e3d641b884af0eba1c943be827b1ea23cf41ec839715f220fc559849d053a01fc0bb8d370521039e5c5803f184502f65c583b516fa00fc23d8baf073603045d680e70c22205c3eb84ed060a0d3a03bc7bf0f7a00dc5c6800b01d22df441585f4805b1efc3db81a50f7a00dc5c6800b01d22df401f847b00a620b40be8623184e1a8403b8b8b076a03c45c7800f020a1f9c5288225114e1c742ea802f005a18dc2ee81270a7202f43338359080e1f5c1a7823d0886058c44d84be820b014c5c681a500ee03c45c7800f16522e2c3db8037001603a45be803f105a1ad41a8834b113e0a5414e8a990a5e28dc2b2815c81e32e2c5be8bad023a13b40f74077971a002c01b80e901e21a84311817d0f7e06943de8b7d007e20b459585f51306166c52d8a5100ee188c2cc80bb096e045c19283110a9a134c5744077971e1ad400782ef1222243c2f081050b1a085403b86cd013a086c12e875311261b1a078c62302fa1edc0d28b7d08f6014c4168b450c562f845c580f1171e003c19c85d50c6e0fbc09385390b421bb412a40f197162ae408e40e9970e2d1446c8a6516fa20b43508c87000a0ad4566862b17162d145be803f01d206840d2819d0bb626041b240e9905a2f845be803f08f602ec5c78b29001e1f9c2ea83ef0f4a290c0e981631765039e3ef881880172e2400540e1820e2a3a03bc98306c50176311817d117e20b4595859b1456088c3a583e710da1abc04c81091091002e5c68b9100161eb402e8b8f0b9a16645be847b105a22fc0cf82b5007e158c3ea8be5072202141ac896d151e05e40aa828d0d25002e5c88b8d16fa20b40708b8f1652003c572807716fa0ad40054077856a173457d8ad51712039c0cf8b7d171211ec5c880770e0a0d64564407783a62e2401e80a5172205f45be847b0f52272456482190b060d4c1ab845d064a01dc5ae40e7806e1a845be8b8d08f620b415a87a902c62ca45c38387139225bc379886b000a1e9460b40c796fa11ec184834e80172e245c8800b171a060c5c583b5087a3c7469380e1171e20b45948ae5001e3e5c5be803700a6079c06385dd176e1c740738b7d007e2e2c23c83b50f6e06945c7886f10be0aac0e68a9d0a56070437e816b16fa00fc5c58479076a236416e85a10a562ab411480e916fa2e2c23c803f01e21e9400287f9058d03a60e980e904a907062c681bd03821ad457d8a33014a27fc49141cd878e2bac6088baa81cf3b2c17040c780a603845c7800f105a2e445948ae5034a1edc0c18b8d17160ed45be8479001600fc0638a9d0d2e00dc35081e7087a3c7417a8dad06620cd447b8dc10c2e317433787bd1f2e3eac7988ecb04062edc7ac82051c2a0c9c70e8371095e1d7439281cd01c23e5c5c78b29105a080c7ac8183171610f47988f1d16fa079c76588f705ea36b419883350f6e370430b8c5d0cde08141938371095e1d743928e151c3a2edc01b8053171a2e443508c27001611e40d28fab0dfa05ac6fe8c5301ce19cc53f8319050907362c68533037e06f40e08a9f0d6a2bec51985c3007a287c53f877d1bfa09ec62981cc85c33d645c8817d05ea36b4198833511ee1edc6e0861718ba19bc5728fab1e620c9c1b884af0eba1c9417085a90a56146c76f8aad1f762d8469b877d04f63d4479e839707ae0a440a280230d150b863db81a5059a0a2a163c7370ac109562618255058e2c2216ec3c713b62bac1148c1107610aae108803d09860f1c12a859101d20b1c2958b08839b3d4418c81cc850b1df41cb88a904f5039e5c78211007a12f42618a4315f60b440b186b703ba1bcc25f8aec818f2e440be8b8b16fa0f1c33f828b081228a410880c705ba03743d280e705d62a42102c7bd01c22e3c594882d04061c745db800b006e014c5c886a116fa00fc0c18b8b0f6e069442f820502d6227c37a42058b1a14cc0de86b5040a242c51986f3069508165c8817d078e1a64204420380162e345be882a817b2a745c5890b017a2bec3da412797160f1c227890080172e240c18b8b087a3cc478e8dad06621edc6e0861711ee0bd419a8c5d0cde384c70e868900161cd41558449077612bc3ae803717221a845c388d9034a03845c7800f1f2e3eac4168fcb1d960e5c79e8f51066e049c2ee8ff31eb229a45088fb30f061c8c7e18fbb0a360812093c183171610f47988f1d1b5a0cc43db8dc10c2e23dc17a833518ba19bc7098e1d0d12002c39a82ab171a11241dd84af0eba03847cb8ecb072e3cf47a883371da600dc02986a1034a1ef45c7800f1f56) (ReplayFast.packedGroup 6 0x25e5c68b91033e042404b40d99722188c0be88630ff60e0458585a7125902f65bf8b8d0932014404d82db17222e2c311817d16fa075c08c854f0096014c53d8985130e270c20f858d041a058403088d50932026c0aa8719133902865c88b7f05b6026c4a5827104de12643118a8b174e2fdc33b807b0ff5018607280e30f5207642b8854680a72dfc5c882db0a9e026c24c81190c4605f406f80d90ff6218c204869508b2169c2cb819b04da280a028cb8700a60184028805308362e22030c62b17162df45c682a3092a102a02dcb9109762922028c05100a62e2c595882d16fa016c5c58b2b17222e1c41680610fee2e3437f82a315ca047424a846515122b14100406196fa2dfc5c680a101162e2202dcb8f106e2e2458a82f7171901460298b87105a2df4028862b168a2e2c5e38b8d092a016c5c783390c92218202dcb8700a218ac5c58b7d171a11e44168b45178e2ae447c8511033e0ad447e8947163901465c3805116fe01845be805b00a6168a030cb8f0212039c5c4405b971a2e1c0288b7f1722002c5c5810900b501460298b91065a16a45c3882d00a212841698b8d0142018446c81110ace02f4401411180c22e345c88b8700162e2c084805a80c32df4029805109420b4c62c8b8d01422e1c3bb8111171e01845c44111809e0ad45c885a90a9e2024204892d02f223f41ad830303f902f617c85e302fe0b2a059c3c51805014e5c3805301662b34547862b171602f4060c56716fd02ce5c380530c562e2c5a2882d16fa067c15a80c116fa0ad40cf862b17162b345a2882d077202cc5c78b89171a2da401f83590c220d2c57c867113b227c2060c33906522af45c78801128e2c741cd8b71171902ce5c583b9128e2ae458e839b102e11e45c6408597222e3c22f8f991f960eec1c584af0221014e5c88b7d01662e2c0298661171a2e3c1da8479171223e42f38b8916fa11e43d685cd09f619845c788bf105a0ad43ea8a1d007e158c042835701820fca029c0b3170e014c0738b88824f2e245be803b07e6015c36040c196920eda038cb7d033e0ad45c7839b1722121401f80710b32030440c88c316aa0bf419286050c0e188450283a11521039e5be82b5033e2e445c5882d090a00fc1a580710d861b040938b8f16521fe45728b8d076a0184073819f11b222dc44f8a9902c6290c3d287c3000a0c9439b89310451039e2e68afb182e039c3d283e502572df401f84851722204c1ac86110d7e1c140bc853c824f20b45c68b910b322e2c1da81fb009902ce0298b7d17222e1c005882d16562e3409388bf0f5a1fdc33085cd0dfe2e3c2cd811d156e2ac45c4847b0bce04ac0ae8287053226640ac872d00760b7c059415d96fa014c5c68127170e2e2423d8b2b023a19845c78b9102ba05cc15982b705120a0c070864f172a1cb454e8497091e0d5c4b68809041505ce5be8b8d105a22fc3fb86ff1656166c08e82df171211ec3308b8f105a2e441008a2b01c2193c5ca8851096e0f541d58a9d092e123c157896d0bf60b0c105415d96fa014c5c68127117e2e1c3d68b8908f6173427d8b2b023a20b42cd8b9115ca19845c787f70dfe002c0ae82b3056e0a2414182df01c217143278a2b01662a7407a8497091e12dc1d58871031217dc1d7822082bb2e1c5be8053171a049c3d6882d117e1fdc37f8b2b0b3604745c4812b08f617345588ab70016056401d82df01672cac4168b9115ca19845c782011456038425b83a3153a02ca0accb7d08f620b459588bf0b361fdc37f86c1117205643a583e710b2214a0acc82d1656166c5a0811d0402193c07a890910ba22b439d869a825722fc41684d905be0802093cb8700a62e345c8800b0212016a08ec3cd07a21dea08bc987193d016e5c78b7d056a067c46c882d1712025c23d803f070e158406080bb177616645d688b907220014188896d02c61afc1e7805b0b6e2154064888111461c2439b80f50aa504265c4882d1656166c5c88ae516fa0ad40cf8b8d11b2002c23d803f0ac2272445c80610212173457d89f1182e058c3d288f10ff22a64002885d11461cdc1144109971a27e415a819f1656236441687bd0f7e22dc44f82011306197c2e28c9f0b1a2044487873701e21a942a987a5013a03d405f40f1978a0e3a069c7bd0501025e5be8b2b105a2e2423d8097024216ba04bcb890b322df401f847b093204ac0698311079e025c35f80c90e11014e0298b8881b32dfc24c89cd16562e4441688eb01be07ac271804501b1014e5bf8b7d171a06ac029829f035e221a029cb7d16fe2e341698b91170e12644e68061171e153c0d5810916fe2e345be8499139a2e1c0308053117e0b4c5c88b8f0a9e048c4168b2b01e104265c58b8f062a2df415a85990a2a091a083cb8f17160c541da85e708f611145a9880903fa056422841059daa3b9c3c640f1971e06ac23d82b5007e00dc2cc88b904320c941888bcd0a2a20241748a2c80a72e3c5be81ab08f62e4441680e901ae0ad401f859916560ba40ef88190d1e30740298c9b0426185449482a480c32df423d8499172220b43308b2913f22b940cf82b500a603c40308b8b11ce2414401816e80c329ac4c2898711ce018432740f1856a067c0d587a106a607e2074cb8f0bce2df40b9801d008a04ac400811c81b307c4059c92d04310186030858d0e09))) (q (q (ReplayFast.packedGroup 6 0xad45c78b7d007e0d2c5a48a430432058c4f6822f15320774197889b02a5009e009859d0b222bec0088b8f16522df40d287b700022e3423b83b500a22e44311817d0a8610d4013809316da021c384812d025e125c5ce855701ba237c1fa402780a22e440be87b7034a188c1668af080272df401f8001171a11dc0098359056a267a009c011171e2ca40008b8d076a2e44028800b105a004c54e8027012610ec57f8709065e096a013c011171e2e44416800b00a200045c68b2900262a745be803f034a11dc311802700022df40d2830f0f4a31ba013c6bf004e08340ea89e113da27d459f402796fa00fc23b83b51722188c2d687f512ce03d419784a51646275c02b80f680272df401f81a5183a2e3c3db8477076a2e44311817d0a76150c514832f0026024c21d8b6d13921c2409782bd01ea125c2ab87f512c22a1446f86b70e3e1afa009cb7d007e1e940ea83c70ad602a44b78219004e03e2008c001171a1ef43df8b7d0b322e440d283b5105a012c5be803f0b32000418a8c69034a2c743df87bd171a11dc1da80511722188c0be800b0022004c27087fb10c6150c19788c3153a169c15e896112ce04cc07a8c21042d012e03884b714560ad402640138b322c7425b84ef09ea28ac3cd88168023166458e831508ee141427f879b11321a42006cb89000200343308b8f171a11dc5bf84991722014404d83b50c462d2c3d68b7d013e075c0cc852d009611b40a0801308e900360288b7f013600045c8862316fa003453d8905171a11e424c819911ce1c24048844b087200445be8b7f05b61edc0d281710b4e168450182bd02dd00465c8870510062ec2006cb89001a2df40288b7f01360b6c0008b910c4605f44168011171a0ed424c81d7033221cc08c89c30ace014c1da8b7d17220c541f581fb03e203ac32e892c80a72e3c5db8705100608fc43c8264802300345be805116fe026c16d80011722188c41687b7034a2e341da80b70932066408c808f0e12124c0b8812501d210e42d08c6b176d00360288b7f013600045c8800d14f62e3424c870907c62e242b1400d97122df40288b7f013600045c8817d001a2df40288053171900365c78bb7047e2e3424c88730562266c0ce8010800300045c5805100c2003402e8b88801b2e245be81e71a4e0bd45be806b09560cd45c58061171a29ec00088bf105a2dfc24c806500a22e444e181d70096188c0cc8b7317a2026c0068ff31eb219845c78b2b1e363cc42cd8a8f10062a746e0892d0c4e202462e866f1bfa135434480671c2a028462989090632265c7a3808480bb2df45c6847b172219845c785e7105a2614166800d14f62cac311817d0b3601743d688bf109e21b41f38a9280bb01ec04c80931332017454e8ad70236022413184bb053a2f72044c53b15e2105c032880280bb2df423d8661171e179c54780e112a20a2402e407b971a188c0be88cb0d5e07cc209406790be23540444061971601445c4804596fa20b45c6847b14d62afc1e685e480032e2c4168b2b0002166c0288b7d171a011453d8985130e163415a85cd17122bec56a847b00c2024c0338359033e204a033cb8908f62b5457d82b51722188c0be870501561e940cf81d280c32df45c785cd17122e44311817d00c20d6429984a310da1abc5ca406196fa2e2423d8ad515f60ad45c8862302fa1c14055819f16fa2b5457d81d30f4a2722022cb8d16fa00045c7805110562eda019c47b04ae0642008cb8f176e01445bf809b05b62df44168b2b0b362e44311817d171a27e40eb84990dd6270c025881d023208343e587b1015e029c2d8823d043e0db4069806080032e2c5c6805116fa004404c8093008a29ec4c289870b1a0ad45be8b910c4605f42e68afb000212e4404887900662c743d488f309e2046c6348c3480032e44033800110f100465be8b8b002226144c3858d056a29ec5c680511722188c0be80bd0ae201ec0cf8096817b2df415a8b8d00a2067c033404580a22e4406f87fb0f4a2e340288a6b0f5e01140fe887900660ad440c409781762e2203dcb91064a046c2158a9d0192031455083590cc9019e3fd80bb171100465be8b8b171a01445c880df0ff600440d082b501762e22008c01100a22e445c682cd119623542f38b88808b2e442f38b88802300445be80bd17162cac0288b91105a045c02282b5012e019c04c825302aa26142c68a7b0b3617344368afb00f60362033cb7d1716011453d80511722188c05f84270e120cac032882d017a2df45c58117008a26142c682b5165601445c8862302fa166c2e6886d15f601ec166819f11aa0fac03388f281b3202400081fc812f2df4022898500a2002c07a88d9105a045c2c682b51656166c2e6886f10da2bec34e8a9305e6058c3d4803f171101ee10e81a10066222c4c140658b0e239a022c05114d62e344158b7c80030cac2e8800107fe24f2008cb7d171602f45c68b2b00a22e44311882d05b6026c24c80971096252c0088a7b130a261c4e18709017e01942c687a5056a011403d857101b225bc02f899d10f200cc16240d9934a08640cf8b1c808b12645c8817d008a12645c8825101b211fc4738704808b047c0228a83043210240f8813c80232e4402882db171602f404b884b171a126404d8b7d0c4605f406f819f0d5e14dc15a8237133a004401983070e51) (ReplayFast.packedGroup 6 0x2e22035c087025e03f2004c8db0011019e2628b8e80c32e2423b8c2880bb1404016400180022e343268b7d0e4e2e2202bc7a7025a097a029c26706890146798879500963cf2026cf310ed21d7479e843d1e360e5a025c3e9072a1052022cecb17123b7c7a28f4717e213dc4f18ef30bad00d63db8ad7154100be15a89f0804f11ec019400b86a6002a010c49908d5003657d8812801700fc2cc830b18150006000800b171a12541da82a317121acc236400b971600045c6802116fa002c5c4847b092a11b2005c001171a0d345c4400180020034013800d00a20004166800b16fa20b4595859b166e2cf44b58b8d00422b34547895106b22e2423e87ad117e161c2e2803308da19245bf80f50bde17d41af874b05120a7452b85c112c6212434d863d03ea1ce444840278cc22e3c5668b8b151e2df40094021879a0f443e74011931a0612006c19f16fa00040068b8f171200fc594882d00a225ac566800b002202cc242802706b2253c0108afb13022fb4640856716fe00bc37e801f012610ec4f7842d01ea258c253837b11be22ac406402f96fa00440138dad13560cc419a88f7000200345c78b89159a002c028802113021edc6e0861718ba19bc3de895115f62ca45f68f5906b210f401f81e71d9620b47cb8edf1e6200bc000800d17122b34005805116fa0044013802113021ef44a88b8d105617d2017cf1d005e2e344158b7c805f0ca458a8327080e0dc45b084af0eba1c94017820d006a2df415a403583b2058c44f8a98806716f45c6402f96363c745c78b89090a02cc21e85071f2e2b3479884a907ae3cf47a88a6914221dfc13d8fa9139e296446f8877094e26344b1402186b220b45c78b2901662e2401f896b159a31a450d82ef060200bc00f80930876129c010402f971200fc2428359056a204a013c82d000200345c78b29002202cc028896b159a002c0198b7d001a2e3c0088b8d006a0004566800d171e2e242bb8101148a20b4594801101662df401f805112d6002c2468983005e15e458986cf0d5a15ac04e87c3004d00d678e8dad13560cc419a88f700022d3c6e0861718ba19bc5668b890aee10f40f38ecb16523e5c76f8051001620b4798882b06520c9c7ac837116c212bc3ae8725006a0834637403596363c745668b8f171215dc242843d007e141c7cb8f3109520f5c79e8f5114d228443bf827b1f5229644b385ad0d7e0c3c1494033812610ec013c9ef12a500465be8001001a2b34028800b171600444a78b8d004e2bec640882b0bdd009e4a88587129e0d644168b8f16522e2c2cd8b89007e25ac634837705de0c0401a820d142a129c04980270f7a00cc52e4035905a2e3c594859b0b7627544eb852517922b2c5468a4f116900ce5278196804f2e344a88b8b159a14cc2fa89830d9e0f34365844d004327bc2c2842c802300045c58b7d00a212344158b8c801b2df4000800d1716004c30e8001105a002c0288acd16fa00340088b8c80270d6450e4011928e2c745c583b508f223e45c480fb143a00442a2835306ae0efc4b380f5065e2c8c5ae815b0f3500465c48485042d0036000894716fa2e34006861d06b22e2401f82b500ee1ea2006cb7d171a00340108b89056a02ea006c94716fa2c745c6800d06b232145c48311056a23ca006c00100a220ac2464001971200340008051002219845c78b7d090a2e341da801311f2017402240138cc22e3c2cc80270f5a19845c7831500fe004c5c885e713321214166862302fa31a401a83150f5a132c0198808806b00d44018af0806b2e442f38999062a188c2d585230d7e07cc4b680590b1500ce4b68a20804f19845c7831500fe16643308b8f002631a440180131722179c4cc82cd02fa081c54e8c69151d004e5c885e71332188c01a803b101215d446a858a802300045c68011004e004c028402788ee2df401f82b51391004e5c8862316fa0ad40098bdf0f4a0c3c2e68afb0255004e5be82b50b9a2df401f835108ee2bec0e981a1033a031c4b68c2e802300445be8001171a01445c8800b0026009c57d804b171e2df43de890b06b2159c299840b006603d45db88ab0309012e02580870ac5012e00987b7000200445c78b7d007e06943de8b8d08ee01445c8862302fa002c025804d06b2159c299840b00660dec07a8bb70a7a06143d289e4809b01440008b8d004e167457d83b51722188c0be8aab00a60844106820f0f4a272c19284970099014e0288b910f6e2ec2026c48f05fe1aea025cb910f6e0c3c3d28bb0804f00045be8b8d004e021c2b1402780261edc1508dc11b5a349c30b88f713560cd462e866f000237f426a868900223e5c5be81e70f7e1ef45c683b5087a01445c886231f563b7c798804b0a3614ac7658fbb155a0dc45b08d371eb200cc5158f1d095e1d74392877d04f63d4479e839707ae009c127404b96fa00fc0d28001171a11dc0288b910c4605f40558b7d0f4a31ba013c4551659004e5be803f0f7a00045c6847700a22e44311817d0016004c57d802712160d642b3894f081603d40258b6d026226ec16688408097004c5c8802700a22e345be8afb00222e3c485800106b2102c07a87bd001a253c5498567153a2ca401f81a508ee188c0be800b105a012c5be8b8f165200fc177830f0f4a0ad4078404b86f6012c19280cb0a7d012e5be81a50f4a)) (q (ReplayFast.packedGroup 6 0x3f45bd80ad1daa120c0658051009629a401c834100ed01c65c48f5901762e1c02d8a611656000471f89391a6e05a40708dad04d206e419a80731916025c46782d1033e24ec31a8b7f1f562e4476f8825056a00fc1ab835508f622e47e58dfd1c0e139c49a80a900e211ec01f82d517220ad40cf859901ae02f413c881904960ba40f0846b09e61022038cb8f1f2e1fe457282bf1d9602cc7698ee718e601ec4e4825e80b72e247ac8b8b08f23c7400080e1119e0b540cf893b0c6a3eac15a83551f9637f421e865300e20e6c00e89d101d2016a038c0011c7e24e469b81691b5a09a40dc833500e6322c04b84af1c0e139c1c5875f01762e1c4128b8f1f2e2fec3928f3100e206c46e081e50ae6305a074c4ed088903865c48001033e18d415a803f06ae11ec0708c9b017103861aa80011c7e24e469b81691bfa0a6c0398c8b01762e1c41280e116560ad423d803f1172289c0738b8f003a27cc7cc891b14de298479881e7012e3f2c46782d505a2067c49d8b911dbe3d64074859906b20ad41da80c90ca60da4012848f106e21c428a801681d33c6c257875d0e4a01dc53488a907ae3b2c5b040e7906e223a070cb87000224e45c580b7007e233c16a82d1033e24ec31a80bb104a0ad4329805b171e1d545948ab50bda0774070885d08e21582072c0170f22145202dc48f171600fc5c8859906d20394438808312da01d402d81e303b501de7d58077172103962478b8b076a2e441b4894d10e20b9a065ca6116563b7c49a8825018a1fe47cb82bf1d96032a056c03f056a067c7dd8fbd0f4e147c28e80ad0abe1674383829280ef2e3c7cc845f00ed038e5c5808708760fc2070c34b11e1037e5958825168a166a06ecb8d076a26ca038cb870cf6384c70384e7071622a45348b930f0201c40158a530642314c0138b7b0c1a3b542418c3b1f8903663268a8e81ab0e2c04740d39656022c08e40cb9da6325403d406d87ae01b203dced3009a014403d40c985de0c545c7875516521d8a047c75d011d01b6454808114d201b2063c027010102ee05d8b88818b13d427587a8817700040cf80ba817b00fc15a819f13a2206413c84fd0b9102ee5c683cd031502de07a865281672e1c1128883001e0e0c0bf86f302c6290c0f18a00815f0b2410d40ab9f961832029c26d00a501164d48915087a011421140a9949a10ba053c61908ad023e392808e81432e3c2cc8404813f3ce4191876a80e31e04038406d972601b2047c8a9011d0276013832080ab3e7402a40979d960dc204ac0391e721c9401b808f8efa29a40158b93010201b67e1806c80f71c9453480778efa2e4c038c02b1f860c84036c60d004d019e3c78fc080cb28443bf405594223ed201ccf3d0ed100de79e8f5280573fcc3c240279fe60de200bc61116f9005600b80148043009c5c6401d833e00da00cc0211719003e06a8b86801310cc5c84001801e0024000882d09ae164c4c58b4316361c4c5c5858d157a2e241768a17021a10040324009801e0004004897f14d500265c4807717222e2c0048b8f0b3200e400e801b00322e3423c806d02fa003c015882d00122e3c0008a23062a068c31d84b500aa01c42a4840f074e019a015c2cd00560a4a03bcb89171600245c783150b3200044168b9117162e3423c8b8f14462c34222402b8f5a173409383f30a460a1c02c802b0d0a0822038c82d0dee166428c406f87860252036c00f105a00045c38b4700da236437386f100de2c6c2c984d70da221144c5858d00ed01be5c8806d0002003c5c38a6117162e340048b8f171201bc06b82b50c222872037ca6117162e3c5c4831508f22d1c41687f70dfe2af44ae8a230b3201bc5a9822312da0ae40fb880880db2e1c0368b8917222e345bf8001001e2e1c5308b8b08f200245c783b511f2289424c80330bce159c1ab82d3053e0a742a781230456041c40481fd0ee6016c2c589c5137e2a74212811280db003c000882d171a29845c584790012135c2c9898b0b1a2d1c55e8b8f171614c45c68b890cd60c542cc806d0cfa0c5c35e850f0af6058c56085d2801f003c4158b8c80cf152c3f0400f8002003c033807100f62e341e6808b171101ee5c38b51103e1b4446c86e3020627dc566892f0a660dbc3a78151031e321a038cb8900122e3c5c884b7171a20841e6861b0c9200245c7800117222e3432784970832123c2708135011e21c2033cb8d0c922dfc5c48b8d08f60f82007cb8d00122e3c5c583c1171213345c78b89062a17fc50e859900ce25b2004c00107262e344158b8900120004038897d170e025c04e8b8d08f60ad401f88b90ac20e4c03d8649001d01ee4be86e30b1a27dc37388d9103e2cc455d807b15261cec3a681810b9a1bcc4608aaf09a102765c688d9056a158400089f70dce0e4c094810b0c92003c3958a9304462a5a04bcb89171a00041c9864900020e4c5bf8b8d08f60f82048c4af0ebd023e15d8560811316641bf4009971a00041c98649001102162af8a7d10ea17a2004c00900020e4c5c6882a80132e245c6800100e20e4c5c583c108f22e1c40f846b01ea2ca40048b8d00020e4c5c5847907821264235400996fe23643738a0b168e00244c589890de2003c2c6888510fe01ec2e685af0e76263a03dcb7f0dce1a6a03bca93109d01c65c68071000219141c940718e4e) (ReplayFast.packedGroup 6 0x37c01f8acd01762d144128b8b090a2c6c2f68abd1002241c1de8b8f07ba251c00e8013011228bc60b89b3151d001e0038b88805b261412640078002067c15a804d005a2e3c1cd8b9108be3e6405d8b87000e29847988dad13563eac0248edf1c7e079c00e859913a22fcc0b18dfd053601cc64580971d9628745b08f1b095e1d7401f80bb1656209415a819f171a3d643a0847b0e4a3f2c45c88130efa1bcc112802b110229bc036402d971202ec0038b87111e261c41288d10e8200b402e8dc0805b00b478d80bb03ce000471f804d1b5a26ac0248b87000e29844478a7b004234dc134833500e6322c04b84af171a11ec3a08fcb056a00fc45c8f591f563b7c0cf88f703623174273893507163b2c76980450b3227442868c84808b3e5c79880390e4a3b2c5958edf170e209433d8e131bfa1fe4629865516f63c940288f39012a29a40228fbb1f7a2e4c43a878113e625cc053405d863e1082016cb8901762e1c0038049111e2e3423c89a1130e013415a803f005a004c299875115f6267a016cb870176001c5c68001111e29ec02488950c7e2984205848f1722190c595804d033e0ad44d0803f01e2083c3d38e3f1b5a26ac23c80331a6e09a40dc833500e6322c04b80dd1f963d644c3882515ca23447d58edf1c2623dc51c8dc103623174273893501523b2c3ce8ed31f2e3b9c02d84151bfa37046d68edf033e23dc6398b9f0482314c0d88d3700ba00b42fe890a80bb067c169860100b9001e5c48f1d000238fc0268dad135602ec5c3882500e22e3c0248b8b16522fec5c684790fca29ec0198d3704d206e419a80731916025c25784130c7e102c24780ef01ba3f2c7cb8f591f562e4415a819f007e001c0008e3f1b5a26ac19a807319163c741c584e71bfa381a003c05b1f763ef43d388750aba0b0c10782ad148603c403a82ef02ca038c43b816701b609dc13a800680e32e2c0248a1c809b2e345c4804901762e1c02680e7171e0ad401f801d0b3211ec0738391171d013605d8b87104a01345c58049143901365c78b290fca1d543b681bd17122ad441287410b9a1f1c16c816b0c1501265c680bb00922b345c38825168a2c6c55e80df171617b45c78b8908f20d641aa83bd151e020c025c0d712d901265c480011c7e012405d8b8700e22e3c4478837009616041ac8987104a234451c82a11b822e3422d8b911f2e3f2c7d582b5033e00fc45c8ecb1dbe0cfc0398c8b16c22e1c44788371b5a26ac0dc80971eb22e345308b2b104a2b94798867b1c2623dc6fe87f91c0e0afc273813f009a3b4c3928ee718e601445348b930f0200ac04080270c1a3f0c7e28fbb1f7a3ebc43a8f9d13e626a479c8f251e4e3c6c60789a116f603c4629821100ef06c40168d3680e32e245c68001003a02ec0f3803f1722117c5c3804914c23cc4595804b0b023f2c7d583591dbe209415a819f1c7e116c31f864308c2117445c8f5900f602ec5c3804901ce3e640258f5900020ad422d803f1172190c31f801d03ce2e4422f8a611e622cac2c08fcb1f560d6476f882511ee38fc03b82b500e101de78d82f51bfa246c51387d9053629bc0398757191612bc03b8c411b821e8c231407b9b5a0e6c4e880d7088e26ac0b18dfd12da16dc14d821f110622040398a6f19161d5c03d80c509e213b458a8f99130a28e41508e0709ce24d4054875d0e4a1df40158081004e18347e18b9314d222a41c58f1b01061a4203dc2b5007e067c40c82130b3230744e8839b003a2e4405d808d07fa18545fe85ed15222ed429680a1052610fc284807a811b0bf4220808d085901ee1d0834880ef2cac5c388251bfa289c70389f309ce0352024cb8d1712012c7ac845d0c8618fc5c380bb011e2e3c2f683fd009220943f28a7b17f63e5c5c585811f963eac5c8819f00ee2e3c5948359104a281c51a87c7037a1cfc0b5860a80ef01ec03b8fbb1f7a16d428f85210a3621d42ae855f101e2b9c14987a5058615cc103408f97122e44024804b056a067c00e8b8d17160c542cc84bb08c225b40418b5312ee13b426f404997122e345c580bb03ce00fc5c3882500922e3c5fd843d0bda0ff43f28a7b1e623e5c78e804b0b023f2c7d58b911dbe000415a8e3f0c7e190c22e8f59011e2e3c5948359146a281c0de87c705b2195c305408f9b5a26ac765807b066a01dc0398fbb1f7a23ec6458875012e2d844b984af07ae1d74454872514d22e4c3c0802b0102009c3068fc51f5e3e744d48f391e4a31cc7738ed309ce37f4703407b9b5a067c15082690ae634dc6378b4b01e501de6d689ab0176079c78e8b8b000238fc19a80731916025c257805b0716139c6fe8e06809301245c4405b9e6210f404740499716012c15a819f007e166418a8049171a2e2c025858117220d645c382b50c7e190c230805b00e1012606b8819183a084c5c68b8b090a190c230896d0106012407e4071862a166424280e480b716645c58485007e02ec41282b5033e17b450383fd0f8e138c3ef860b03b625bc285815680972e345c480011c7e24e469b816901c236b4134833500e6322c76f88f700e215f41ac805b01762e1c4128b2b162a26144c38a391b8206c462e84e7126a06e404b80a91eb23f2c530811d033e18d403e8f31119e0b5449d8fab172219ec70982b5007e11ec327896d117237f4247805f18a6)))) (q (q (ReplayFast.packedGroup 6 0x2e345c4847b03e6104a014cb8316fe2374014411982322e2407b800117061c9c401411980022e1c5c1882f01ee071c5c18ad71541045e4fb800117062b5c08b882d16561bda08bcb8b002600a45f3856e813b222404e40f786b2161c20940af968e209437380f6811f122c32880ae806f2d8478d8f311b7e2e0c01b849b00460c8c47f80e700da023a01bcf310062322c5b083d701ce00dc047c72514d2044a01bcf31115200dc47a8bf11e72271c047411397223eac22f810681d30f5c074410b91aa31d204cc0990c7103fe5c186ab15ae238c0af880b10d61b6c0c680fe80db3cc478d8b8b115200dc0368568813f3c6c1cb88ff1e362e2c4548037013e140a07dc3d711fe03a6074876b00e2042a07bc147028604ec47180fa815b3cc421e8c3280bb37f470a88671dbe2e1c5c2865911fe017202dcc8b00b501763b583a9075a0514135805180a21dac02e8b7a801b3c6c0288f390019016e1c580ad00b5039607b833e81c33cc421e80e1073e0392006cf1b0019035606a8b8a81c33b7c0708ecb11fd0276392809c82232cac4c18ad080a7014c130410b8e4a29a4083410989b62e0a063cacf007901965c78f970a0e019402a80c6811f023c3b540dd81ba2b8401c4105971e3e5c2838104820f2e4c03280c6801b041c0a1800c80a33b7c02840c7805603cc06341079e362e2c4d48385001b3b7c006409d91521df4534802b17260272082c06500aa00ac04ec0f30139040e3258533172e093207cc5eb184a0b8a050c093089a268a00ac8ef002a02ac05080f900c23efa077c00317e503ae3d982a90499020619383b301d9019e21e89a911de3cc41c5878b01520cf4459806717261e04055808081d310f406e408181d603a4040401581de02ac074832101d63efc00a8066820307b42e186e903862a7a07dc86b04361d9c43e40f981d203ac1904095970e02545bf40f7879605a426040ab9f8a02aa079cfc3015503be7cf8fae81d73f2c626402b9f9600aa074cfcb0c2500e61fd803881cf12bc01c40e5827e1d72070c3fb0eb903761fd875e817b02f45c4400b80162e2204bcc8b035a025a030ca5318a6018206ac90f0921034e56b86ab13ee24941be83590f99032e5c78a7b07860d740f4880910021a0a062c82514e502f61ab87c4817729ec17640b5930e31c2042c7b3049a14cc41440619f763ef447d8084801f003c030821a81672e3c2cc84f8815b2dcc59740a99e6210f445440a793be2c8a050cf310635025631180a304fd008e1eb839700460514172849a811f126c47f408d8f661de2044cb870dbe220c1e4407b9e6210f433a4015802a3e5a038c43d16c501b679c82410ed501865c188150d3d017601186d480b73b7c6458b6107160f5c597822712e501460828f24809f2e0c56b87a3048501363e88aa680932dfc1678a8a808b179c0bd400997222e0c5c3800917062e1c31784c9049900f655a87a3155100a65c18bc116fd00765c683b50031005622f8a4a80132e444958b9115b60022006c9a9122a23d4622878a800f2e0c351868080032e345c482b5000211ec01f89c8800300540008007033e2e345408941157e29ec006808b171100360038001033e2e346fe801d171e02ec00a8a8112822afc41b8dad13560a6c5948b1b07fa1bdc798898714f6269c7e588d10c8618fc16682b5055a3d647cb88f71c7e3b7c5c48ecb007e079c23d81f31172204c23680330b3e123c69b85cd04d209340c98e071b82322c0d8809716c20d1c0548ed300522e240cf8b8f106e204c2cf898713421d44299800d008900a678d838b0052037c2838af917da38540a68655032a3c944e780948053261c5c788d11712067c41b88130b3e17341268b2916360ff437b8f311f9637f47cb82cd17223eac0be80290a6605343a881950b6e0bbc42f81bb06f6385432a8f25012a2954108853480532e440be82cd033e2aac485802902e2092410c85590a2500c619f8990802b00545c58001000e0b3415a819f171a0ab423c804f046a08dc1ae835b092a11b200ac015171a2e2c04380bb003a2e3c5948001000e0b3415a819f12820ab423c86f70fca2c6c53d83fd012610ec071842b016a24dc46a4029807a00a42cf890a802b3c745c580bb003a2e3c5948f970002001c16682b5033e38fc5c68f59150225044d382ad08f237f431f86430dee1f9458d8fcb171200fc0f381f31826137469b80f5091e05a414d8015159a141c5a28e15001a253c4a880491b5a204c134859f0b222604703819304d638746458b2f012e0e2c257805b1f52273c52c86b90d6e237c0b1874d06f6290c10687a50b5a00144b189170d8a247c1a187c0802b37f469b816905362e240f98b2916360ff47e587e50dee3c745c5819f11ee2e447d58045129e31540248dad102609a44c081931916025c2578015049a1fbc3f68184802b05a414d82690326322c703817d03e63c745c582cd1b8206c41a3838b00b63eec52a80310052235428d8014801b2ce40068af88093148c2e682d90f8e05ac3054045972205f45c4819f00922e240cf8523083a0324485804512850126409859f0b2a242c4a187a50a7a0182022c1cb06e900765c6800700020b3415a819f055a2e2401f81f308f600742cc8390800f001c5c38045171a034c5c44045800e2e2420d8b8a800f2e1c02480071712) (q (ReplayFast.packedGroup 6 0xf47ac8dad0e4a26ac620803100561edc71f8c8b16c20f5c0548a69020e29540358014804f00045c186ab15ae2e2c5c683b5171200fc15a847b17220014326805111c600945c78a1d0b320c545d2801311f2009c025808308d203f421b8029175101460008b8315ae3b7c5c58b8d001a0ed421e8f311e3a00143248b8903ce3b2c7d58b910c9a36fc5c3807f0c46005c5c78f97165200f47ac8dad135600643db8e3f00a208bc46688fb188200c4645837116c22224392810714d202a41eb8023048201da028c00117062e34002864d0c922e2c00683b5170e01fc5c88017171e2ca400c87b71c7e1eec56b803d1b5a3d647cb8e151dbe10f47988b89007e0ad478e81e71d963eac321863f1b7e01441ab83530ae6042c0528d3712e637f41e580e503621d5c433819300ba222402d8659010201c403d8f390e4a041c030806680a300045c18b8d000a19343248b8b001a0ed45c3807f1722005c5c78b2900321edc71f8ad7007a36b47ac8f971c2a3b7c21e8f311e3a2e240f38ecb1f56190c31f8dbf182634dc1e581b10062322c1b88b61111207fc39280a914d2041c529849b1bfa01740308f3900cd013620d8b888073018c07e402b80fe000c1da8b89007e0ad423d89810d0a286c0618c0b131a2b4c184832f147e029413e402990d215fc059402797061e8c02686fa804b00045c18ad7016200145c6864911c620943558b8b076a2e2401f82b508f61934594803d0fca00443dd800706b215cc05281d118de058c00e8101114a07440b18825043621ac1c188f0803b2e2c5c48315174a142c51740078d5626346098185000e14cc3e640118d562b5c1da8aa10d0a192c2b3801080332e0c56b8b8f007a1aac5c4803f056a11ec4c08aa10d0a286c634898d05de0c2451f80a503a231bc5e48a15036a0894253821b0392258a00bcb89017a011200ac0030272295402b80ce801b2e240068b8b083500365c5800d17122e34002864d0c9200045c18ad7001e2e3c50e80130096087c0758aa0801f2fec418883301d6192a006cb8d000a2e24064800117061e8c01f864d15ae26046348aa0800b00141868b88800b2e3400283cd0002003400787271711003e5c485c517061edc56b84d90c9e03d4014856e801b00145c683cd171200140008b83001a2144417400d800a2e341e68b89171a17140068b87000a00045c18ad7056a11ec01f88b907c2193c5bf80f5002a2282006cb8d000a08e44ac81a9073a2e22002c00501ee00045c18ad70f6e02bc550400980022e0c56b87b71712260401f8b8d08f60ad4530839301762e2c5c780bd062a002c00981170d7e04340688b4906a20edc5c84007837e06141264005823220940008b8315ae0ad45c68b8908f600fc0048b8b165622e4006800f0b32005c3d187bb0f721ecc28b89d111ae260c0b18b170b6e2164003886b000a231a00bc00117062b5c08c8009001a003c00b8b8d056a2e2423d803f171622e459580f7104a2a9c209801906ae0ba43ec80d6802f1d045c4400f80be2e34006849900122e2c5958f1b01ee3cc45c481e7007e11ec7658e3f023220940008b8315ae3b7c15a8dbf171e3e5c7ac87270826006438d85c706ae0d4c1e78233162e0ba442d8bdb147e02e45c88fab07fa01e403a82a711a637f452181d105ae0bec2ce836b06ce01a403980431de6322c204853b0eae2d842aa83f707ae09143d3809c801b0ad45c68b8908f600fc0048b8b11722cac08c882500022e0c56b8b7f11c602c40068599002e1e8c3dd87b90962145c0e8898302c62c5c2db888110b2003c00288c2801b04644128b8900be00240008b8316fe1d046df8d3701ca0f2c56b80b1056a2e3423d803f171622e45958f1b01ee3cc47658e3f0cf63b7c5c78f970b8e3d646d681b1003a1eec3dc84b10222384c0398dfd0ff23eac645809710ce2d8459788ff0716027c01c833714d22e4c3c0802b0642009c07980ab14a623bc629800c803b00045c18b890e8203dc56b8aa0802f04640008b8316fe238c3a08ad7056a2e3423d803f117203dc5538bbd0fa2035c209835705d2193c07a88a1002b1f340e280ff0ac100365bd800c8013002423980b68013017c0578b8d076a03dc5c4803f08f63b2c71f8119104a19ec0008b8315ae3b7c15a8dbf171e3e5c18f85c71eb22e5400e864f1b5a2dfc69b80f5114206c447187cd079603940e280c50f761ee441784b11c2600240398dfd1916025c4338b61165e038439280151306009403e8016802b3b7c47f8b8f1eb23e5c78e838b00a202a403d80ad020a01547d58781002902de5c4803f0b322e3423d83150d7e03dc08c800117062b5c15a8b7f0d5602dc3e68965038a0e9406287a30f76230a062cb8316fe1aac4718ad71016061c07f8792815f1d045c4405f971200fc5c6847b023220940008b8315ae0ad45308b47171603145c7800b0b32004c05e83150d7e208c057885b01a2022402f80011706046415a88d7034e221a02fc0cb0be21e8c3dd882f0436043c052800500be1542065c119168e00045c18825011229845c582b5171a00fc23d8b8f0b320c5405780d113ea2b5c0098823036e053c10d80cb124a114a057cb7f0cda02bc06987370f25031608c882517f502ee5308b8b168e2e241aa89c101762e3c062411780022e0c3db8b7f11ba045a08cc119170e) (ReplayFast.packedGroup 6 0x19240038acf171e00f401f82b5011a2ca423d801b10662c544b5801715f630bc35f845d08061eec63780a50b4a0862010c47b0066159c201835706a600765a787bb0215006e5c48acf0ba614cc4c9824d155624ac57d8a9f0d7e02942d640178d562b3c5c7808d16522aac5f683590a66159c0a5898d10ee05b42458c07001b1cdc3c940098c922b3c3268a751312262c004824d15f61c42004c98b131228f41ac824d1686174c04688310baa0ae2003cb8d17120024002864908f6001c00b800d16561dea00bca7b118900365c48b8d00120d3401f82b508f600045c180170f461eec0068599019a230a006c0011706005c3dc8b8700120ad45c68b8908f6001c01f88b9000a19245958b91171e298c3f286231586243c24a800d137a106c178400d809a035405087a30f722b0c11d8c4317120d345c886430c7e19340068afb129e2aaa006c00d1711005e0038005171a19241fc864d00022e0c00f400d86ee2e1c1a28175014a0a3c0294009971a2e2423d8007000a19340008b83001200345c6800500022e0c56b864d0162005c4c389850a6609345504017800a2e343248b2b0ef500365bf8499001a29ec4c3898511ce28e2006cb8d000a1924595877a80132e2401f82b5171a11ec5c88005170e0074311800d16fe052424c809b0012005c2cc801b017e1184061401b82420e0443482970145005e0048b8d001a2dfc24c8007171211ec00286490c9a00045c18b8f1f2e009c05a8a7b130a0102004c0011b7e003469c83cb00622e345c18b8716fe0524090801d1b5a06c45c886231c2a3b7c15a8b89000e001432481e71d96190c31f864d0cf225fc0088b8f1f32005c78d8f591bfa219c040837116c200240488725022629a45b1805d1c7e29aa006c01d170e2e2401f82b5171a0014003847b1d962e440008b830036166400b80231bfa00843dd89d1014a003410f804b072100365c187b90c921ecc4c187b71c7e1eec6df82fb1b5a2e1c3268abf1eb208ec15682cf1a6e00347cc850d010a13d428280430a8100865c68b89170e007400d800b1bfa008c5c880170b3236b401f82b5000e11ec76580050c9219340008dbf170600ac53d8f5900521a1464280c3004234dc072802f171a00144188b87056a2974286817f135a274402288d5051e0262017cf99001a38fc14f88c280572e340028649000e0fe4014cb8d000a19240008b830c9a001c00f400d9c2a3b7c6df8b83079606c40188867012e322c32c803717a20032011c007171a0014324864d00022e0c4bf83f9016a03ac00fc0b50c95006e00e8dad170e00045c18ad7056a2e345c4847b000e00fc45c80050c922cac0f38ecb1722190c31f864d1b7e2e3c7cb800f016a009c53d8985049a28e44c08685189e192c4a8837700420bbc418874d14ba1d8469b86e902fe0f2c0d880310052006c71f829f053a0a542b58259003d006e78d8f591e622e4476f82b51f56322c1b88b610046039c392801b13e622a453481071f76157406d8560803f029450a401b8036007c5e88a550936041c04f8a6880532e0c56b807f00560062013c00117062e3400286490c9a3d647988007016a2e445c38623003a36b456b8edf056a2e2423d803f11722cac0f38ecb1f56190c31f8dbf07f21f945db89930c9614cc11d8e3f010a093455582ad065e243c57d82c1059e03c40528d3700d20f2c0d8803119160dc45b08027076a00a422e80a716e900a65c4803f08f6321450a83df15fd009e78d84911112008c1188725115229a408387a7091e2dd421484610126285200ec00717122e34002864d000200740008b83000a2e343268ad70f460ad423d803f11722cac3ec8aa8802f01fc00b401d97061e8c00ac8311066192a006cedf16c23c6c79888ff07160374392811314d222a4077806c80132e1c7658b8907ae016c2548e3f053a028a003c0071716106c5c44007800236fc0038d3901ca0f2c5bf89031e3a2e2c5c680050c922e240f38ecb172219340048f31087a00545c68b8b000e2dfc004856709320ed45c4847b007e0ad4068800117062b5c76f8dbf1a7203941e58f1d000a19240f38ecb1f562e44321863f0c9a2ca401e8035154216547ac8c131c7e1eec57d835706a60294637802f02160034254801d1c2601cc6fe867b104a1d5c7cb886719162b945978b61161e23fc02c89df045a03a436487a6802b2e3c7cc800b017a37f4006801503263d6433d8e1310ce0f6c07688890e4a044c53480a907160c64693886480132e345c4847b000e2dfc5c5803f056a034476f80011b7e34e407283cb1e3a001432481e71d963eac5c8864d170600445c78f9908be002c05e8dfd03263d6400a8b871c2619ec0048825168e219c0768e3f01122cbc1ed8b61165a03ea00ac06f02f500461c98bfb047620944188833170e264c63a400d970e235404a400797162e2420d8b8b171a00341da843d1e622e2401f82b51e3a001432481e708f62e44321863f0c9a00046df8b831dbe2b5c013800306461d5c4448015104a238c02780b100522e341da847b000a1924326800117062ca43f28ae500221eec003845d0ae602941e98431064a0864043803880532e3c50e8599002623e4025808308d203f4582843700510056476832300062b5c76f8b89007e0ad478e8b8b08f63b2c7d58b91170e01fc00b8b8f1f2e))) (q (q (ReplayFast.packedGroup 4 0x2e0c003864d1eb23b2c5678dbf171e3e5c594803d0e4a36b415a8019004a26ac01087b7188234dc71f80310362322c24d838b11fe02a43b58a69015a019200ecb8d171211ec4628b8d171211ec0028649000e19340008b83006a007c5c782b5001600bc5bf803306b2100c1ab801c806b00045c18b8d000a001c5c4847b00122b3c5c5807f001a009c06c8017018100be5c6800117060014324864d000e007c5c780b50052002c5c48599007e0ad4567801b062200b44c28a3d049a14cc38888310ede0e3408481631832139414b8137147d00b659583f90045006e5c48599007e0ad423d864d190a100c02581f30f661cb400d402b80fe009a014c49f0cc5007e05a808d003e00b408140279712012c50e401780022e0c3558b8917160c545c6847b000a19240038acf0c9a1e8c063849f0d1a036408a8ab701f2100c3258589090e159c332898d106620043f18185180e2c6c0a5816d11d22cdc047400d971601fc5c680050c9200045c180070c9a2e2423d8acf171e2ca401e808d056a00fc010801705de0c3c1848301147e008c0068afb014a272410c400d96fe2b3c5558a6d06b214cc0a5898d02da00342454023962a20cc2e987c90499005e0008b83171a0014326800717122e2c15a802116fe11ec0718b8900022e0c0028b8d0c9a) (ReplayFast.packedGroup 3 0x45c18005171a19343248007171e0ad45c4801f1716003c0108b7f001a000c5ea8241003100360008b83171a0014324864d171e001c15a800f003e0032007c00f00222dfa004c009002b2e34002864914f6001c1da8b8b07f202d459583cf0c9a00045c1801f004600a44c9810f171d00265c68b8908f623145c6801d00922e2401d847b000a1924003864d00022e0c00480b5003e00a45c7801b056a16640168985147a09341ac8533002a1a1c653838c801300045c18b8d000a001c5c4847b00120074024824117aa000c5c58019002e00aa00ccf31171a00143248b8903ce3b7c3ab8f1d171610f4444807f0002)) (q (ReplayFast.packedGroup 2 0x9c3d180d918a2239a001c01500062e24045400380062e345c4847b0012001432480070c9a00045c1800d016a00a415a8599007e002c00782b508f62b3c019835906ae2d3c2bf810a801f2dfc017801b09e2011c0e787bb08061a1a006c003171a0014003800117062b3c5c5802b01b2004a001cb890116) (ReplayFast.packedGroup 1 0x5c28b7d000a000c5c38b8d0c92001c5a285ed171e037c5c58479104a175455e800117062b3c5c4831516a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408080404009000000000001000000000000000008000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408080404009000000000001000000000000000008000000810200004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408080404009000000000001000000000000000008000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 87, 156, 204, 207, 218, 226, 235, 243, 250] 0x408080404009000000000001000000000000000008000000810200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
