import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc458123c)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x121e3c272)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf15db256)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x18ff182b0)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xdbdb024a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x142e7e284)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x107607262)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1922a44c889) (leaf 0x1c23745089d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xd259d244)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13d8ca)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xfadee25c)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021fc3e861) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe5dc4386)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1626bd296)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x13583a)) (leaf 0x1e2384688c9)) (.fork (leaf 0x13a25449885) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 5 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 63 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 24 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 9 6 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 15 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xcbd90240)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12964b276)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xf5de43c6)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1021f43a86d) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xe05b924c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xea19431845) (leaf 0x150e9a28c)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x10c611266)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x15a2344280d) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x124898)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13f84e)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1005f925e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3105209411021441004) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x12a8a4)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x152874)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x118e2a26c)) (leaf 0x1b235c69897)) (.fork (leaf 0x16e25c49887) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 7 7 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(prev h 19 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 45 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 22 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc8589310)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xa213424811) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xf3de03be)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x63e)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x12681c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x149e8c288)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x109e0c264)) (leaf 0x1aa32462885)) (.fork (leaf 0x15626c4788b) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xd4da2246)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x13e84c)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xfcdf225c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x14622c42883) (leaf 0xc216410819)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1298a2)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x16ced229c)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x114e22442)) (leaf 0x1b634c49853)) (.fork (leaf 0x16a2744a885) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(prev h 19 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(finish h)⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 21 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 53 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xcf597242)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12c6514a0)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xf85e925a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe2dbe24e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x157ea8290)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10e615266)) (leaf 0x1de3446788f)) (.fork (leaf 0x1a625449883) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xd95ab354)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13b66f280)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x131832)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x15226444887) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xeedd63aa)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x15587a)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1388c0)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1b22844c819) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 8 7 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 35 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 14 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 11 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc6585308)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x13a844)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xf25dd3b8)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x2b9)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xdcdb224a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x146685286)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x108e0a264)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x117189) (leaf 0x1c2364688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x123816)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x130e5a27a)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xfbdf025c)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021f43c841) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe75c738c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14d8ea)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x18a15424845) (leaf 0x113e2043e)) (leaf 0x1b635469853)) (.fork (leaf 0x16a2744c895) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 6 3 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 18 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(start h 4 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 25 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(bitC h 3 1 5 (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 36 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 98] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xcd593242)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12a64d498)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf75e725a)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12781e)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1546a128e)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x10d613266)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1a22444788d) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xd85a9350)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13866927e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1025fd260)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x18e23c44887) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xed5d3254)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1538f6)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x11ae2e26e)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13225c44819) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 34 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 46 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 26 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 11 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 17 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xc9d8c240)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13b8c6)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xf4de23c2)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021f43d86d) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xdedb636a)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x14d69328a)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x10ae0e264)) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x19a2b44688b) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xd5da4246)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xf216424819) (leaf 0x13466127c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xfe5f525e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x18a23444885) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xea5cd252)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x150870)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x116e2626c)) (leaf 0x1ba35469895)) (.fork (leaf 0x16e2644b893) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 7 3 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 19 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 13 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 44 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 25 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 16 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xd0d9a244)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12d6534a4)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf95eb3d4)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x128820)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14a8e4)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x110619268)) (leaf 0x1c2344668c9)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x12589a)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13f6774ec)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x105603404)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x19226444885) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xf05d9256)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x188f0a2ac)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x11f637270)) (leaf 0x1f23846c899)) (.fork (leaf 0x17627c4e89b) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 9 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 35 6 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 20 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 40 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 24 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 61 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc4d82302)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x122e3e272)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xf1ddc256)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x2b5)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xdc5b124a)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1438d6)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1328b4)) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1922a444809) (leaf 0x1fe3dc5f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd2d9e244)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13065927a)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xfb5ef25c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021fc30841) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe6dc6250)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x165ec4298)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x11361f26a)) (leaf 0x1e238468891)) (.fork (leaf 0x16a25449885) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(start h 2 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 9 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 36 5 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x121892)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xba15429815) (leaf 0x129e4c276)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x12d8aa)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xe0dba24c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1478de)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x10ce12266)) (leaf 0x1ce32463887)) (.fork (leaf 0x15a2744680d) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd7da8248)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13766727e)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1015fb260)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x12e23c44887) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xecdd2254)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x17aeee2a4)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1378be)) (leaf 0x1be35c69897)) (.fork (leaf 0x16e27c4b817) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 13 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 11 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 23 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 17 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 57 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x120890)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x126e46274)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf45e13c0)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xde5b524c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1458da)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x10a60d264)) (leaf 0x1ca33462885)) (.fork (leaf 0x15a23445885) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd55a3246)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x133e6027c)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12f8ae)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x12621441803) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xe95cb252)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x14f8ee)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x115623444)) (leaf 0x1b2354698c5)) (.fork (leaf 0x13a25442815) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 19 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 13 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 16 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x122894)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12ce524a2)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf8dea25a)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe3dc024e)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x15b6af55c)) (leaf 0x3e83f07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x134838)) (leaf 0x1de37c6788f)) (.fork (leaf 0x1a626c4b893) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xd9dac356)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13be704de)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x104e02262)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x15224444885) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x12b8a6)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x1857032aa)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11e635270)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 35 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 20 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 14 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 48 7 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 11 7 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 24 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 60 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xc758730c)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124e42274)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xf35df258)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x2bd)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xdd5b324a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1448d8)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10960b264)) (leaf 0x19a32462845)) (.fork (leaf 0x15623c4688b) (leaf 0x1c237c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xd3da0246)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13165b27a)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xfc5f125c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021e430841) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xe7dc838e)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x14e86c)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x114621440)) (leaf 0x1b635c69853)) (.fork (leaf 0x16a2644a885) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(inc h 19 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(start h 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(inc h 12 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 10 2 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 36 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 21 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xce595242)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x13c8c8)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe1dbc24e)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x148860)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x10de14266)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x340580a012223044010) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xd8daa352)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1408d0)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1035ff260)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x14e25c47887) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xee5d5254)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x154878)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11be3026e)) (leaf 0x1c23646b899)) (.fork (leaf 0x13225444819) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 8 5 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 14 2 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 26 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 11 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xcad8e240)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x128e4a276)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xf55e33c4)) (leaf 0x16e2cc53897)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xdfdb824c)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xda19431845) (leaf 0x1468dc)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x133836)) (leaf 0x1131c5)) (.fork (leaf 0x15a27446885) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xd65a5246)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x134e6227c)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xff5f725e)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x3105209411822042804) (leaf 0x1021fc2083f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xeb5cf252)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x151872)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x117e2826c)) (leaf 0x1ea35469895)) (.fork (leaf 0x16e2644b887) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 7 5 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 19 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 26 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 10 7 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 16 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xd1d9c244)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x12de544a6)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12e8ac)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe55c3250)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x14b866)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11161b268)) (leaf 0x1e2384688cd)) (.fork (leaf 0x13a2644a893) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xdb5af24a)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1428d4)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x106605262)) (leaf 0x118a2f)) (.fork (leaf 0x15222442809) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf0dda256)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x18c7112ae)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x139842)) (leaf 0x1f236464899)) (.fork (leaf 0x13e2744d81b) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 9 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 35 7 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 15 2 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 24 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 62 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc4581300)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12263d272)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf15db3b4)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x2b3)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xdbdb035e)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x143856)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x132834)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x15226444809) (leaf 0x17e2ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xd259d338)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x12fe5827a)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xfadee3da)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1021fc3e841) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe65c5250)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14c8e8)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x1358ba)) (leaf 0x1e234464851)) (.fork (leaf 0x16a2744a893) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 18 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(start h 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(prev h 9 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 36 4 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 21 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x121812)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xb215429815) (leaf 0x12964b494)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x12d82a)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1021f43a85d) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe05b9370)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xea19431825) (leaf 0x14785e)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x10c611420)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd75a7248)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13f8ce)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1308b0)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xec5d1254)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1528f4)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13783e)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x16e25c49817) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 34 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 26 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 11 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 17 2 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x120810)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x126645274)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xf45e1258)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x12689c)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x14585a)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x109e0c416)) (leaf 0x19231442845)) (.fork (leaf 0x13a23445885) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xd4da2342)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc216424819) (leaf 0x13e8cc)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12f82e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x14624c42883) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xe8dca252)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14f86e)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11562326a)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1aa2744a885) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 19 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 10 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 16 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x122814)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12ce52278)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf85e93d0)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1fe2043f87b) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe35bf24e)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x157ea854e)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10e615428)) (leaf 0x1de33c6388f)) (.fork (leaf 0x1a62cc4a893) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xd9dac248)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13be70280)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1318b2)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1922a444887) (leaf 0x1021f43c875)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x12b826)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1558fa)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x11de34270)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1b226444819) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 35 5 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 20 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 14 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 47 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc6d8630a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a8c4)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12c828)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x2bb)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdcdb2362)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x144858)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x108e0a412)) (leaf 0x19a32462885)) (.fork (leaf 0x13623c4688b) (leaf 0x1e23b4688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x123896)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x130e5a4b2)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xfbdf03de)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021f430841) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xe7dc8250)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1696cb29a)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x11462126a)) (leaf 0x1aa34c49853)) (.fork (leaf 0x1aa2744c895) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 6 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(start h 5 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 25 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 36 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 21 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 52 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xcdd94242)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13c848)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xf75e73cc)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12789e)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x1546a1540)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x10d613424)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1a224447889) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xd8daa248)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x140850)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x102dfe260)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x14e23c43883) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xeddd4254)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x17e6f52a6)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x11b62f26e)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1b22644a889) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 8 4 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 20 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 46 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 26 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 11 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 17 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 58 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xca58d240)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x128649276)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xf55e3258)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1021f43d85d) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xdf5b724c)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xd219431825) (leaf 0x14685c)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10ae0e41a)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x15a2744888d) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd5da4346)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1346614c0)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xfedf625e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x18a25444885) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xeadce252)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x173ee02a0)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x11762726c)) (leaf 0x1ea354698c5)) (.fork (leaf 0x16e27c4c897) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 7 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 25 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 16 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 55 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0xd159b244)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12de54278)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12e82c)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1288a0)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xd219424829) (leaf 0x15eeb6294)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x110e1a268)) (leaf 0x1e2344668c9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdadae24a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x142854)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x105e04262)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1922a444885) (leaf 0x15a29446885)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf05d93b0)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x15787e)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0xda1342280d) (leaf 0x11fe38270)) (leaf 0x1f23846c859)) (.fork (leaf 0x1b627c4e89b) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(inc h 9 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 35 7 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 12 2 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 18 3 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc5d84306)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12363f272)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf1ddc3b6)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x2b7)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xdc5b1360)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x145e84286)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x108609264)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x1fe3ec5f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xd2d9e33a)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1306594b0)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfb5ef3dc)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1021f43c861) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe75c7250)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14d86a)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x113e2026a)) (leaf 0x1e238468851)) (.fork (leaf 0x13a2644a885) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 6 2 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 18 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(start h 3 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 36 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xccd92242)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xea15429845) (leaf 0x129e4c496)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf6de625a)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xe0dba372)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x153ea028e)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x10ce12422)) (leaf 0x1b234464889)) (.fork (leaf 0x12223c46889) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd85a9248)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x137e6827e)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x101dfc260)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x14e23c44887) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xecdd23a2)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x153876)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11a62d26e)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 8 2 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 34 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 20 2 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 13 7 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 46 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 11 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 17 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xc958b240)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x13b846)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xf4de2258)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1021f43d875) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xdedb624c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x14ce9228a)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10a60d418)) (leaf 0x19a31442845)) (.fork (leaf 0x15a2744688b) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd55a3344)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x133e604be)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xfddf425e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x14621441803) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xe9dcc252)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1706d929e)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x13683c)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1aa2d44e895) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 7 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 19 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 10 5 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 22 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 16 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 54 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xd0599244)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12d653278)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf8dea3d2)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe45c124e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14a864)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x10fe18268)) (leaf 0x1e2384688cf)) (.fork (leaf 0x1a626c49883) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12581a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13ee764ea)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x105603262)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x15226444885) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xefdd8256)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x1568fc)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11ee36270)) (leaf 0x1c236464859)) (.fork (leaf 0x13e2744d893) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 9 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 20 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 49 0 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 40 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 18 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0xc7d8830e)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x125643274)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xf3de0258)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x2bf)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdd5b3364)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x14968b288)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10960b414)) (leaf 0x1ca354648c5)) (.fork (leaf 0x15623c45883) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xd45a1246)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13165b4b4)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xfc5f13e0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x14621c42883) (leaf 0x16e25c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x129822)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x14e8ec)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x114e2226a)) (leaf 0x1ae34c49853)) (.fork (leaf 0x1aa2644a885) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(start h 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 36 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 21 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xced96242)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12c651278)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xf7de83ce)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe25bd24e)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1576a7290)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x10de14426)) (leaf 0x1da3446688d)) (.fork (leaf 0x1a626c4a893) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xd95ab248)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13ae6e280)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x103e00260)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x15222443885) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xee5d53a8)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x181efc2a8)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11c63126e)) (leaf 0x1f23646b899)) (.fork (leaf 0x1b22844c889) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 8 6 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 35 4 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 14 3 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 59 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xcb58f240)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x128e4a492)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xf5de4258)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xdfdb836e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda19431825) (leaf 0x15069928c)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x1338b6)) (leaf 0x1181c5)) (.fork (leaf 0x19a2b446885) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd65a5348)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x134e624c2)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xffdf825e)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x3105209411821441004) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x12a824)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1776e72a2)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x11862926c)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 34 4 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 45 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 26 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 10 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 56 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd1d9c336)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13d84a)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xfa5ed25c)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1021fc3e879) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe5dc4250)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14b8e6)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x111e1c268)) (leaf 0x1e234466851)) (.fork (leaf 0x13225449885) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xdb5af35c)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14267d284)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x106e06262)) (leaf 0x1822fc50841)) (.fork (leaf 0x15226448889) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf0dda3b2)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x158900)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12163b272)) (leaf 0x1f236464859)) (.fork (leaf 0x13a26c4988b) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 9 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 21 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 12 3 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 18 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 63 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31ec63b88dc98f7233c62588d098ef31dc63a8c71119622e46408c7b10de216442d8849107a02244194c7b98e631dc6348c6d163231c463388cb1902233445a8c7f1142222463d87f9101631f440d882b107d320645d88b90ea6218263fc8bb117222443ab889298fb31a46368b1918ce22ec45c8889111621dc43c886b10ae31ec3fc880b103620ac41d8833106a02d420b86fe98f721e443b88bb11721fc43f980b708321bfa63bcc7318ee22da639c8a9188622aa63bcc7718e231d445288a71122224c639883d10b62c4c4448c7990ee1d5443c4b13962621ba639c893112220cc3a5883498eb31c463a884298e331c4633882c98e331c458c881c98e331b4638880c98ef31a463b4c6d98d231b43fd4c6998d230fc3f34c6998d230f463287d10fa61f243e587bb0f4e1e8439687a298ef31dc6368c7118ea319c58c888f162621bc446887910ee1fec406881d105a210c42d883d107e20cc41a882b1036202c3fc87f10fe602ec20d86fe962731d46348c3f18da31c458c8c6718d62c4c63788410fa221643f388710ff62154406883d103a20b263acc7518ce20ba63acc751632207a63acc7118ea203a638cc6d18e21ffa636cc6d187e1fa2636cc6918da1f5a634cc3d18d21ef261ec7b5187a1eda637cc6f10c131de63b8c67163231d46388c3f18da21cc43a886118d621645898841105e207c40787ff0fd21f54637c7c90e6e1f2a589c86110661d2441a4c6b90c221243a6884a98ef31dc6388c7518ce2c6461f8c6910ba217c424884b18d61fa43ff880f103e20bc4208843106620b440e880d0ff61f9c58987bd0fa2022c3e44b138f6a2c4c3db4c6b98da31a43ea87d70f961ef45ce87b698ef31dc6338b1918ea31c461f8c6d18d231944228847106620bc40f880f0ffa1ffc3f887e90faa1f5c3e487bf00221e843d34c71987e31c43f54c3f8fbe30fc3f04c7798ce31dc4184c67904631244124c77963231dc4104b199026310440a4c7798ea31dc4084c7598ea31c440088030fe21fac3ef8b190fc131de63b8c75100931de63b8c670fdd31de63b8c6b0fb931de63b8c6f0f8d31de63b8c730f6531de5878b0d0f3d31d66338c710fd9319e6358c670fb531ae6378c6b0f8931be6398c6f0f6131ce5868b0b0f3931c66338c6d0fb1319e6358c670f8531ae6378c6b0f5d31be5858b090f3531b66338c690f81319e6358c670f5931ae5848b070f3131a66338c650f55319e5838b050f2d31965828b030f29318e56f871315b9316662c8a0698c331645024c5f98b2280a62ecc591401316e4ff8c598e1627f262bc0090ee2002a62ac0090ede002a629c0090eda002a628c0050ed6001a627c0050ed2001a626c0050ece001a625c0090eb2002a624c0050e8e001a623c0010e86000a622c0010e82000a621c0010e7e000a620c0010e7a000a61fc0010e72000a61ec0010e66000a61dc7150e1a1c8a61cc7130e161c8261bc70d0e2a1c7a61ac70b0e261c72619c67f001530c633e800a985f19ec0054c2d8cf2002a615c677001530a633a800a984f19c40054c258cde002a611c66d00153086335800a983f199c0054c1d8cca002a60dc66300153066330800a982f197c0054c15801619740044c138016196c0044c11801619640044c0f8016195c0044c0d801619540044c0b8c12001a604c607000d301e3028006980b180c0034c038c02001a600c5e7000d2ffe2f2800697fb178c0034bfb8bc2001a5fcc5df000d2fde2ee800697eb176c0034bf38bb2001a5f8c5d7000d2fbe2ea800697db174c0034beb800e17440024be9800e173c0024be7800e17340024be5800e172c0024be3800e17240024be18b6a000a5efc5b300052f762d8800297b713a40014bd989ce000a5ebc4e500052f56271800297a713840014bd188d6002a5e7c46900152f36233800a979711940054bc988c6002a5e3c46100152f1622f800a978711740054bc18882000a5dfc3b9000d2ef61db800697770ed40034bb98766001a5dbc3b1000d2ed61d7800697670eac0014bb18752000a5d7c3a700052eb61c8800297570e3c0014ba9871a000a5d3c38b00052e961b6800297470dac0014ba186d2000a5cfc36700052e761b2800297370b1c0044b99858a00225cbc2c300112e56160800897270afc0044b91855a00225c7c2ab00112e36154800897170a9c0044b89854600225c3c2a100112e1614f800897070a740044b81853600225bfc29900112df6004829700152dee004829500152de6004829300152dde135800496eb09a40024b7384ce00125b8c26500092dbe131800496db09840024b6b84be00125b4c25d00092d9e11d800496cb08e40024b63846e00125b0c23500092d7e119800496bb08c40024b5b845e00125acc22d00092d5e114800496ab089c0024b53844a00125a8c22300092d3e1108004969b001410f80069697001410e80069693001410d8006968f001410c8006968b082c0004b43841200025a0c13100012cfe0978000967b039c0044b3b81ca002259cc0e300112cde0708008966b037c0044b3381ba0022598c0db00112cbe06c8008965b01440024b2b809e0012594c04d00092c9e0258004964b01240024b23808e0012590c04500092c7e0218000963b00dc0004b1b806a000258cc03300012c5e0188000962b00bc0004b13803a) (ReplayFast.packedGroup 6 0x1a242de86a09c9f03fc07d8c389c9b135c2698c311a15392e3458e4986521c5a70cce07013a1d1470c4e478266051c28b4e458e0604cc0af4e438336157c3834e41833206743848e3f8ace1c1271ec07700aa029271dc6bb0db138e60588d6b18692fe63268bf90c912c5e38881fd162e081a71bc55d0b0938d63828e0502e601f407e87189c671bf41b1877706bd38c60108055014138be0868113054938b667b869c9c571bfc01f80be9c531c140a381729c4f375c34f4e258d0630ea711c5bd0b8e38860fe8710993f327c3814e1f820e30e270ec43d0dfd386e02a8e1980d230d270bc6e10e2e0c543834e158d7e1b5a709c1ff0e21384635f82e70dad383e06386fe96471c4459185c10e1e07040fe8b6904052c8e2e182130e1d37f65a78dfc96a72d4c5b68b23186938363828e0509f2051c3834e0b8bfe1b42704c5bf0e21381e04f8729014538160b887049c071c145928b2102e1380623b84d29bff061c3834d399a721c5a6fec71103a207f26fdcc7d007e36c43884df9851209f414286491bef16f43884df586ee12aa6f9c27d064937c6388820f1bdf07040fe4ded8be217a461b4deb8dfe10ec3bc84389bd302f437f4de780c6014c61a4de58e0a13b42b9852e9bc7321c1f58d3501393786012809c9bbf0d2438b4ddd84261a7a6edc1e30e1d376637f843b0efa10f26ebc68f0d1a30ea6eac6490c96183430d8c369ba70b4c16a85109ba305bc3824dcf8e0e1bfc20284391752152a6e6c3f9080a1c6a6e5c6ff1af630dc200843a9a4b12446924dc9872e0e6c38d4dc78e2e0b4c1954dc58b021c226e1c453089e06d26e0cc8700ce145a6dfc71706860c346dec32d0eca0caa6ddcc8702aa122428b4db9868636de0c781b49b6b06640c78d7d09da1c1a6d9c3d10a2136c6380868909a5349e3828d270a5d36be0ab86b10a21362638b82711b1136b61e8847f0a2d36ae2ff8da984b61c3a6d3c16d0e09369624b84b09b431bf43978da09b470cbc38b4da1802a1bf26cfc70f0b160dec2dc85a89b3336645434d9d9b322a226cbcd971581366e37f860b081610e26ccca83189e2a126cbcabd18aa2afa6cac705032a05b26c9c71706260caa6c8cd7b186e13c428b4d3d898234f26a3cd47152d363e6a38a989b1b056c3814d8b8dfe10d421c8bf7176a30da6c4c30b0651361e229844b014936166278c349b07314c1524d818e1215742c34d7f8d7a1b4a6bec54f0e0d35ee1e183d7186d35e60ba87049aef184438b82870e2135d662682d1045535ce38084d309ba30b469e4d718e060b4c0ad4d6f8b8e17046b6c1eb0e1d35ae20680b30e0d35a638484490b01359e35685149acb1ac46b1c3250e2d358618683289abf1c2422785809abb07a43874d5b83ce1c3a6acc24d048630d26abc5570b0d3556124823f1869354e3848d518aca161a6a7c32b0e2d35363588d4b864e1c5a6a4c4a102061c126a3ca9318a22a526a2c4570b01350e15b82a49a831c2406a81b09a7f1a7c34e8c21185230ea69ec4b9187534ee27685149a730b441924d3398a61a146994d378de6301c37c4d35804a0df437e4d338b2a19a2698c393087934be382852f0a5213c45ffcbff186d34b62778bc90a5d34ae30a8c369a5330dc27883d90a59349e67c8d25893e30ea691c0610dfd34861f1852c9a3f06340cd8caa9a3b12ec2628c3a9a371854305864e9a330c341954d178b721c4268ac06102b5344e2e0869c9a230a1c1924d0f84fa09e437f8d0d87461c42685c48708e630ea684c0211a0f019c04e4d0588f611bc61d4d03889e1bfc01f805f017934062fd85f90bea0274014870e99ff315461c4cfd8d1e1a9267dc15d0e0533e6382849109de14ba67bc68b0e0133d6381847f079a1442679c70501fe05ca678c709019e1602677c5810e1133b60f6870e99d71ac4170870299d32c045884c47988e29a2673cc4714cd33966238a6496272c4c4b04ce39626257a670cb1312b9337e589895a99bb2c4c4ac4cdb9626255a63bcc7711e131ee63d88da99b331ec46c4cd798f6235a66acc7b11a9334e63d88d298e731cc45a4cd198e622ca667cc731161333663988ae999731cc4564c7598ea228a664cc75114131c66388886998f31c44424c6d98da214a662cc6d10a1322664488389987322441b4c6798ce20a2660cc67104d2c6658c8818997f2c6440b4c6998d22022641cc830fed32f664187f4987f30fc3f24cbb987e1f8a61ecc3d0f7532e661e87b898cb31943d44cb798ca1e9a65acb030f2532ce38a86b499631c342cd4caf8e1a16625f9c6490c962fcc3c68c36995b05843814cab8b0e1c22654c01b0df9329e2768ca505ce1c12652c4ed09f2328e0b9870499431c0c64fc4770a2132760c681729937170434f4c99891e126461d4c978d7a1b4a64ac1b50e11324e2578c91892a129461d4c8f8e1e070410781e2991b1c3c2de85c70e2207040f14c8b8b7a1a2434e4c858e0601840ae4c4794c2311c5314b1392a631144aa4c7598e2222c63a8b1298e331b46388c8498eb31c463a885a98db3224636883a98e331b4638883e991320cc41a8c8780ca1bfc1ea806b0df9321642b886b10da31ac4284c6d98da319c4154c6d98da2c6440d4c6d98d231b44054c69990631a43fc4c838fe21fcc63ecc7d0dfe0e943804c7d80821bf41d0870098ef)) (q (ReplayFast.packedGroup 6 0x32fe65f8807197a1f3465d4cb9997232d43d24fd984aa17dc3874fd7990e0272749cceb0e2d3bb677686fe9ceb39d43844d919b221c0a6eacd1b1ba936061a58d809d470e8c7514c4d989a3a4a71fc3a31c7d3c2e1e48f0a9fab3acc3814eeb831e3baa782c3811e0937ce6f987169c5f314c7174e379c6e1c226d6cdad0e05350e6298d429aaf355c3844d459a8a1c227e9c349192d34ee69d8702991b17046464d0388b6340a5d5cbd3175532de65b86fe9dcb385c7724ca982ba1c0a6dccdb90e1136866d08ca89fa3062c3834fcf830a1c1a7e6c5530e0d3f2e2c28708988b31142754fc989b61c027e3c4d90e013f1626a87009f87135c3804fc18b061c22621cc4308853efe2a587069f7b15343834fbb84061c427dcc1e50e1d3ede21d86fe9f6b005c37e4fb38a521c127d8c5510e0d3ebe29887049f5b14bc3824fab8a561c127d4c5150e053e9e28987029f4b10dc37f4fa3989611b27d0cc4907753e7e62a86729f3b16b43874f9b98a619a27ccc35f0df93e5e0d987089f2b06e43844f93836e1c227c8c1b10e113e3e0da87089f1b0cb438b4f8b89ba1c027c4c4390dfd3e1e21a86fe9f0b0d8c37e4f8381821bfa7c0c5110e053dfe06186fe9efb08043884f7b989a08aa7bcc2070e213dde10287109eeb02fc37f4f7380321bf27b8c0130df9310662083ac9edf16ac3874f6d8b521c3a774cc311dd13dae09c84fd0e093da63838bc9179615427b3c6ad0dad2f5e5eb86910e353d960338f63804602727b0c3490d721b4a7afc69d0d3e1a1c6eb4f5d80ee01fc61a4f5b8d261a5438d4f598b821a72774cc251dd13d5e69284b097db10d470e8bed180a3bba7aac703079232827a9cc55055d3d4663e839f03f930f661e87ce9e9f258c4b24f4d92c6259a7a5c96312d13d264da89b69e8f26d44dc4f4593ae27627a1c9d713b53b0e76189e69e833b0c4f44f3f92c625aa79ec96312d93cee4da89ba9e7326d44de4f37936a26fa79ac9d713b93cce4eb89de9e63275c4f04f2f9d8627aa796cec313d93afe75f8a7e9e573afc5404ebd9d7a2a7a794cebd15413aee75d8aba9e4f2b0c5624eb99d722b2a792c96312dd3c8e76189ee9d6f3adc57a4c7b98f623b274cce9915c93ad675a8aea9e4331ec4774c7798ee242278fc4c9097a30ea78ec0e901e230e278dcb6716b6028a78cc5f90da93c5e1a8834f0e353c56014802b0b513c4e72a81869e2333ac16986d09e1f1bfc13980ab01853c36381815b1ae233ac3684f0b990e0f4404e80210df93c26381807319f53c1e23f86fc9e0b0dec1c286fd1e07017c04e4f01895a2f0c2554eff8e0614545dc85109c7f1bfc63e839f1c7d3bf66eb86a49df70dfc1b8871a9b6736cc3814ef9984a30ea77bc4ab09620dbc64c86930e353bd663e839d1d9e1bf2779c06d1869327664e87049de30ba41834eef977e30da776c64d086a10e46048d7a9dd706340c887050d7a1bda774cbc918753b9e6188c3a9dcb1afc19c86fa9dc72ee46be4ee18e0211e41ce8c729dbf033476ec06101393b6e6b88b3319f53b662de8711007e3b3a76bc05b18693b5627685169da70cdc35f8ec10ded3b465948c349d9f16f47118ecd83821c42765c401081630da699c4831a653b2624084711bad3b1e1b086fc9d8b31f41ce83a31be21bf2760c1970af61c12664c47d08ee363263ac1ef03e61c6265bcb6b16ee0312726cc7d1c99319628b870298d71c0c28b851109de1ab46eb4c818dfa004c392801698e7134c3804c3f8e0212e426d4c8384a6027263fc133027e1c1435e8d250a5d31be637886698ef31dc63dcc7b18fe31b46448c67163231a46418c3f187a1f3c3e48c73118e22e4662808f109131fe63f8c7118e6231c640886698ff31cc4648cd1118e31fc44e4c6f98de31ac662886898df31bc61e87cf187e320c6348b1918ce3224635884e987b30f46328cb50f221e3c65b87a10e4e1e8a639cc7318ea331c43c8877199222443aa88929d873b0c3838ec10e1227940c889e29d8727942ba89e29d83279472189e29d7f29ec6268a7c9d7b1c5c75e86ff15360a2454e4ebd953a35dc54d4ebb956e314c55c4eb9958e315c5644eb795e6385c5784e999d321c5a75acae70d7e2ba2759c13302b92e8e1df8c3697572eac5d1871a9d6333ac1924eaf941216345054ead80f601f438c4eab88ee12aa754c05500d2398a753c52d0e093a9670087009d471bfc63e839f1bd2017c37e4ea198a230da74fc4f3028e1c1274ec5170e053a6e6da87049d332b846758ae29d2f06243834e8b80c23a2a74ac1df0e31382610a8e089d2701d41154e9191e6128447a4e8f893a1c6a746c2531d1700a404e4e8986ba1bf2743c18f031a064438286bd0df13a1635f86f89d0707943958cec9d0330fc6414e7f9412165c5054e7d8b161bf273dc707027a02a40c54e7987b20f7c61b4e77807e01bc6f44e758e06161c29985169ce71bd43c286fa9c7f37a403786fc9c87390c71f4e718e2e09bc1924e6f88f20dec2554de19cae37842554e6d85a61c5a735c5c10c9139a638882010e5e081a733c55d0aca1c1c732c1330e09398e145828d1869398629787049cbf057c3814db388fe36ca6aac0d51c7a355472ece1900fe027a72dc61f0c993966381805719f5395e1c084aa9cab02a40558c349ca717e435f86d49ca3) (ReplayFast.packedGroup 6 0x423637f8c371d960f0470e4e0b8146421c705870ea11717d4735508980be3c1c7c0508781461cd4052508580fe090c05150838bd61b4c5fe864ea1033b2c3838c370266100c6ff507f881e100c61b507d89621dd4256507187ee41c283dccdd12f541e67ca875d1f2141de75a8eb6a0eb0fec203871aa0e728240e18a0aa0e30ffc38d506f8b8a1a72720c7091c820d147c7506d990e3e1a835c0670df941a66048c369d1f125c7475067892e12746e650659e7e2abc5378cc2a0c7066c0c08ca2a0c332947148706a0bf1bfc72a8f7ea0bb157473387070336328a6c1c1bf1b05416e26684cb187541666398d73182e1b4282bc1bd1ef541562fc8df89d073a0c387502b89563c0481550538dfe0e741e38f86a0a316dc324504f9a56193a826c3ff080e30da5accd5d16b2376a825c70f073a0e8c37e87112093009c6475047924a3c7c49150458e061c1418981331c8a32b416e82df1c9e35e46518b6796422d9c61a504392e23a7c4b9504191ea04044794ff985b63fe274ac1d71d292d5e3878fb91bb607645ab4d2b8c3634aa81fc087010a30d2704ce090d3940f62db864b17c21aa281dcd491c3d40e60488e049fe73f2461f8ff2a06f1ab436850358da6309c2585033873234747e3503190f202b443b502f9432078450b4b919c0a2e446bc4def9bde1c42816cb2f1c3d40ae60f8dd6a05311d42458dd69dfb11ec2378efca04f2f1c5e18fac9ff73fec3524bff97762ffa812c2cd1ac5408e07f8f1ca0432e2c6b6501f9c121a727d9cbcb1f6540767278da6a0371af475350199a4a12b280bce790d8a3a9a80ace3f18e52e8e1e78ba2a027159465550119a7e1b6a807c68118753fc65518ff1154940367278704a01730ec27a84b91f61402661d8dd70d721be2803c1c31f3140161cf8db09fe3189c7f8500396ce35e2800c37709553ffe15d82b518713ff656a869715a531165e6835117a20d3c78b8f5b18893fee3c5869e9ff307147bd4ff79bae1a82730cee91cc136166c28c369d031c3c2fe870f0b160de47404ff59a7e1b5a7f9c4c118753fc63128c369fdf05446514feb944e288c7ed8fea9fdb1ae436d4feb946e28cc5248a451e963cfc5388a6f1fba330c5578c889fd31a9461086d29fcf0c447f2c55d0e0d3f8e37686d296af2d5c61a4fe1861a375c37c4c69804e1bf2740c5bb1ed93a6602c807118693c9e3258bfd17e53aee5068a1a98b7283450f4f459e8a316a7a3c9891e8d36664c48d989e9f3d3c4bb4d979b2e24a2794c90f1251351e487892e9b3b239447c4cd391ca23fa665cccb19a532fe65f8d9d1a8e3ca475d8d979b2e335666a8f269ddb2fe47764cd599aa3a646378e80987b30f46344cc5987a3312636cc3d18d93afe61e8ebe997f30f465f4d9d987a36726a3cc3d1a8d3ca661e8f289d7730f475d4d97987a365a793cc3d1e4d335661e8cd49d3330f474c4e81987a3a02637cc3d18dd3f7e2be859e98e31a642ce4c6d98da31c275fcc6d110133166628ebe98d331a443e4ebf98d2220a637cc6918dd3ade75b8af89d6b2b5c75a4eb99d722b42644cc8915a13cae7958ebe99b7336c75f4fdd9e562aa2623ca4f188d3d365278f4c9fb729347a64cb5945228ea798ca291479316662c8a149e6f3cdc7984f2f9e5e3cc279ecf371e7932ee7978f3c997b26044cc4ccd9302266a589c939162531de63b892099a331dc48f4cc7998e3342638cc71199931a6634886496332bec57e4cb98f4232e2660c7a31971318e3d08c6298cf1e8c6314ebf9d7e2aaa661cebf154d31a6634884e98db31a46364eb795de3ada75acadb1d693ae65598eb899132ac475c4f2b94ea3caa66dca731e55311e52f8c469e9b29746234ce794b6339a7a5ca5919cd339652b8ce49e7f29546724c5993f63162630c9f918c1317e4fb8c5e98bb27d462e4c5b93e6316a798c9d51e613cf64e98f309e6727447994f25939e3cca79ac9cd1e693b0e4e58f349e8727247a14f41938e3d0a7a2c9c51e893cde4d98f369e5f26c479b4f39935e3ce2796c9ad1e713cee4d58f3a9e4726a479d4f47934e3d1a7a4c9a51e8d32fe65f8f489b3326847a44cbf934632fc4c34d9d931632fe65f89749a8f32fc4bc4b1392a22c4a671c94f19c5363e4a68ce299c3252c6704ebd9292338266fc94719bd33764a28cde9e533ca466e4f4f9282337265fccbf1e9d3ca64a18cbf997e249a75dc92b197f32fc4864d97922232fe65f88f69e4f23ec65fccbf11c5335665f88e699b3231466c4cd79186335a74cce9919a9334e45f8cd4997f32fc6694e99997e2302668c89f19a1333644e8cd0999f226c6674e819d023332665c897199932fe65f8cca9d03226465fccbf10f531be65f887e98db31b46374cc5998a31ba65fc863197e213261ecc3d1d0133a657f8ce899731e3c65c4c638f2232e275aceb518c63a6275cceb91e4e365c55a8eba9e573cac7944ebf9d7e3af2795cf2b1b1d3afe75f8d469e573cac5484ebf9d7e2a3a795cf2b1b393afe75f8d989e5729e47954ebf94ee3afa798cf311e453cce7998f2c9e6b3cd47974f439e863d027a2cf451d852c4e5898f2499c7338c79e4ce199c23cfa66fccdf1e95337666e8f4c9e9f3d3c49f8cda99a722f46694ccb912a332a634cc69191132fe65f8cc298d331a46334cbf997e3302634cc691631))) (q (q (ReplayFast.packedGroup 6 0x33dc7888d4b1c2e444c6c681631cce04cc80551139c2e30ec03080f301de1bf48898fd50626460c73d8c7d073a37a273dcf8b1e3e2f4473d8e8b0e1e1b442878e32a307060c6b9918198fa0322889c7070aba35cc88990a4a2ff1c1c69e8fb0a2fb091461a517b9b5602726f6cc490c2a37b28bcd1171b1945de09c850719f545d675b80610e2e1c0467b86890d061a1c388828522ea40941698ceb1e221b5c6d5809d1a0e34d46138d05095545d60d3834922ea3c447b08c970da633246a58c3b0d7e12c470b8c9119461c1482e81331ed145d66d585f5013a1c3c69a8023095611e437e4c1b850a1c4284ed1711ac53ad67ae8d9e9feb30b46924eb79d6e3e547c880610e2e0d246808ff5031a325c3824ff58e2e1c0434486870d063adc7c88cf71fea3e52889cc7d221d3fd63838711050a01841a58d010eba3b047fa86fd004200fc077910f1ee242940e0870f0b82444c64d4ff59fea1c4414280611a020d243ae8ec1073a3ad27fac711050a018468083490eba3b046f48c7d007e3ad437e50658d1e40a46b94eb588f235cc34786b90daa1be4675916e9d6f3e447ca89f10e02377c38b86830d0e3adc0c687051a4a325c6d58d069d6f2b643ae8ffd19d22c646ef8aed15ee3adc75a86890e220a1452986870d0633dc76080610e0e27048328ff5213a1bf401f910f214a385c6a58ceb183545ce76c870ea13b1c1c3438ec1073a11e47c58d7309721a3c35c8f5f0de634dc37c861b0c6a1514855843e9feb0a148958acd06963fd43ae8ec1112637a449d8c7d007a00fc37e8479216a23847c58d730e0a267c26184b90d1e1ae40c989231ebe1bcc64d86f90c5e427470b86d91a9a26128b8c27305063d726cfd087014617ec6cf516f9c2e352a8b6c5c122d2326a84ec8b90e1e28b4843907321393fd65468dab1515306e36886d71b561ae404e8d3509563c0460d8ff51876375c3178c2b0de945ae3c58ffb22d31bac328516785d6328a8b2c6c30da5458e1ce848518e544de15c9136a28313bc8a051618c9a1e24327515f9f0e2ed47c4515d8dfe0e746f58f87181242aa8adcee90961456677086fea2af1bfc1ce83d11f0d3f76326869b1ce5452e5138a371e9a436c5568a23229628cc5208a3f149607dc7a58c3914e240bc7ee51558c9a1b9c353515388ee3d5a8a5caad229544763828c9109262f346d390712239454650c8761142d44ce50481d3141542de7658fa4a0d734d41bd906b013944e60ca8f8e9e4306347c7506592e23dac4b94fdd943a3f745178c89148e419284ec90b213a31b466c88eb1202245c4988ebd12fa26447918ec318be28447908cd1120a246c5898cbd1976316449a8d8f12fe26547968f2518c2284c65a8861010201f403d884b2272331485b9132a29f21e42068876a0f73d04496907b1e91453647a8c5711e542de85b8a0ea0f741ec4c65133955a44cc8a5d0db1fd5452642480811095451e5208763147d42de85b8c5ca28b0adc61c51439a5619328a0cc3b1bae1b1c37c4cb98dea1a6c3284c6398c60d5465c513f8e0603bc6c6513d9412164c505513b9f721d7c6ad5139948228fc0fc81f10e3144de1598c38a26b00a487d513394da171c5355131a2621bd2805d00b0e0d44c661086f6a25f18ac37d512d85da3812895c8f5192223ca894cc211bc9449e50c81dd142d324e69a8c92a24b3d9438751239e8229bc62e8f3f141e291c50e8a2ea2430b6482b511f98c60d5c65c511d81023e8288dce552219446609c8fb0a22f11f43805115886637a2889c6e70ca1444667f8f1ea21f37a43aa80c8a21b383c39d8f7ea2170ac461c51099bae1a92883cdd70d49441661a813d19f5440e31083e51885440612c870ea1ff11dc3804ec99a6a3c1c255870f1d92170434f50fd86f634d438790fb84b2027287ccb6518693c1e69a80231e0e12aa87bca4103ee28fa87acf5d014537365e48bcd1b9943ce42483e3109542de7a08ccf1e92335c4c688e912f623f485b4d959eba3652874c98d21d143c63828f5d1c0a0bc461a50e1881e4382877cddb171630e2876c1371cb143ae35e86d698af324462b903aa1d33d247a08c5ca1cf3d74382509da13a1f22872cb751eed425e85583d3212d438e24286fca11f3d7484750e19c72100c6278c36a1bf03cc07790cb18e543760148d590139436e551862315493a2e6ac8e8aa1b311e48358cc8a1af3c7c38381331d2d2e565ca8f76a1ab31f463950d389623ba47e450d19a0a12c2867c083186943268648f88a19b1bfc64380671f0e432e1ce86fca193133c7df50c79a561bda862cc9120c1430e36b84b10d863412860cf1f1f1542fe71c8dfea17b34f47de50bb9a4a1b0c7d650b98d721b62750c3e71d4230d285bc913125a337285acd2520f942ce52081f5147d42c61269056a15f164c7b64dcd9f7e3e8c2498dcca15b1a6c31a86faa1570f041e98c36a1531c1c76590a9186d426e3888c7521361d7c70950a989fe3f32853c37b1c662f3425750a59afa3ef45e790089a0f41f425686fd1a6a341a84fc401213e3b2a851d09f186d2ffe6048bfea1430f0c1eb90971af5427e69586bb0ded427669a87caa1371c447be8e21037a31d284cc5eb0be63b2a84bc5eb209d425609c81331f7d424e09c81331af931d603e807b18ea3d72848c37506de3d6a847cb911871) (ReplayFast.packedGroup 6 0x36328ecc7050aae1c1a8bcc50b1959475e7c391d11c3942366cd86ff215642343068f86a0d33e248af90689d33008c7ae80a696bf0bf43684cd980463972589c067014d32fe38b83090592368a89ec70308ee32848a5cc871e160f2404e8d350955460e04e8d35095538ee71d918322953fae8c18e3b1fd546868d0913d197d33568d0913d19a933466688b12987b44f461e4cc5a27a3312637d13d18dd334e8d08cd298db31b466c4ebfa27a3afa66dce3b19b53cae71d8f2a9d73460c75c4d9da3423672644d1831911330e71d8cc29b2f44f48d08d969c13468447451d5a34223aa63dcc7b120d46368c6870296ff1c5c17e830104fa353c6f98b9319ee2dfc8ea86fd01a20c1434e8e09052217045b7870f056230e401186fd0b7a1c4401f85c10e1e07046b78b5f1d323dc4740cb351ee5475617e830123aa0af43878df30b8233dc34e51d5a3aa1c0c74080d105fa0c1418087171be609f467b8d4f23ae0df487e809f22f2382414851d788fe12aa8bccb6116de379a8eace8100c20bf40688305013a0c048ea82bd0e1e34042e08f150b161c4413d8717204a1a728eac06123aa11fc8bc51d581a2018404e8d350955474e23f84aa9d031c048d782fd06020af43878e810e221c5c13d90250b821a728e8cbbb239f301461b51cd8e0613b46d651cb990e0f446c651c98d7e0bdc36950698c922fe432685f320d132466928c911939471e67b8fc8a38b33ac70b8d4e9a43348438251c3892a044483e51c18e0a1af467c4de59d8237947d78d7d18023b2a8dfc6ff1d963eda8d5d1ab0e2d46f625f84b70e3546ee01f82851bd146e663e839f1837306c6f451b79eba02828dac6bd0de542be387837b215d341e38182d31cbd331e3838fbd0f063efa63cc58f1f3531de1848c3896372c6c38c5113a22613b43814d17850a345a7b5c13f1ed61c1a668cc7b19a2242c63b88f30eb623d2636d13d18da224c4488c79198d451e528914714a538ee54585fb1519460e5678cf7159931ee63d91a191be445c470513d8f9644f438783850f9144f63e5802d0f9131de4828c76998f3afc6634bc7851244543838d3d22de1e1c6b98421178e3efa839d073227a1c3a8d9c7010e2e1a243888cf7236646548d087010e2e1a243888cf7236646543438683230546ce38086870d06467c7608717068646cc1448cf71c76341c2fc8c970e0a06343838d3d1e221b446a58bf11c2e46d48ba8c36a36b300c60290a4a2df37a46b9803f08ea1bf288cc2dd1ea1341e0308cf70e02467c38b82891d820d0c3438683236630ec6838d011e22325c6a587051c2e4462683c701233e1a1c7608717068646cc3418d0500c230ec1448cf71a0e12c46a58d251c2e44643824e3b8c361aec71d86f71d2645ba8d9cc130d1e1ae4713862b0de538ee2f58e3aa3631aec61b518380c2460c683511598fa44528d7c37708f212aa8d6c717051246ae1698d62a307460c78851a98d3e469e375864aa34b15742c451a38d761b4a78cc6bd1e3146862fc8f10a18734948615193826e464a622c7171c2e0a147244ef98d023be47fd519fa33e33dc62287010d121c5c388919505a633ac2fc86d0a33f33dc62280610e021a2434186870e2e1c448ca82d319d6341c68086d09a0f45b46838c3aa30300a412980a69d6f3adc5bb91809d8f2f34763503f909240fc425519d9c2e3e328cdc0ed02c5466650481cd1415462625884ad20fa445c8c44f139e261c1a8c4c6fd007e462286bc7011ae6435c7c551978a4e315c65151958e2e0a146b1511998263b040c68707201612e488c8cfaa32701dc702519182521c1a659c5570b11432e63e8de91bde432a8b6ce931e0234d404e8dab22e70bfc368516b813a02945ae8b2b1869341e1698ceb1e221b5c6d58c271a0d3ade1898d730e0d31166228eb719ee45ac38b87010d121c441a5828522e645b2638cc710d6e32ca7a8c0f11b070aec6c1518f9e523d3a8b6c6fd0e2e0d241a585f90e021a2438886870d0633dc08c837708f23d8436984b5187645b48b48bcd0e1e37748c78ec71ea23e128c7cc87079a3c328c6c06f1b1945ae6228cf70e2e0d241a585f90da645ac388828522e61bf41bb84ab08f21c028c4c38123121c3a8c5c62f0df546261bb9188a2d31a6c8b451898dfa01bc8c3c38306ee461637e8e8b83823dc273dcc910961311638b8349188a0d2c0308cf71ec23c443698c9722d645b438287110e1e0a1484390851a9601dc8588c3506262ddc38087070192436463e90589973384c3af8f7ca2db0d2c8b64c4580c236ac68085f5013a1c3c69a8f650dfa12ac23c87009d6f3adc622871719ee17e47c88f110e2e358c22b8df8988b3adc38b8349069617e46228f9508ae193c36986ef0b11311675b871719ee0d2c1a187010d121c4414291730dfa1a1c34185f91d823d8461d8c4506ee32e2622c5f90e2e33dc70b8f111a9532e6344871122e61bf423a85f91972186c31086150c3e2e8c6228c7d073a01846f451738bf201bc01f8de90896422c8b986489ea3070c7a84c418db21bac34f4c458dfa3e1462284550b8a31028bacfbd177e3ec275bc7011d6e1c5c8ba86890e220a148128f112307018468051139ed613b46564eb78e2e45d475b80610686069c1a48d010e023d848898c970e09444e3448711050a1a1c34180611a02)) (q (ReplayFast.packedGroup 6 0x45fc7d887051bca3094253869f0b6e46f2693c6ff1d824024609917f031a3a1c7758d270e0a406c34a86931a563e941f08dc89b0b43840c68fd0978f1bfc921870722fe2f1c69e8d7300e6016c7df8c7d180a3e0c20980af1b0946e61ce91b8a4b717d46d5870f0052027a8e1cf5b0e36187c3795259a492143492c87052386496c7f151c38d5a1c5c06b83491f1e06343838cfd1fe53f8e7f191c30da544e61a19138a387496438292490e2e1abc356850f0a1a141c74991c3031a1c1c35c86ad0a1a3fca8e1d06f0d761ae435f870501ae3e547ac86a50d3a1c3c34a86931bae1a3437185bd0e22470c2258f0724a6421c04e911d00ee09c46ac511d8e0a42c48438f5d18a230dc88e84b10232058c3808c7f22fd470e37f82851dc639dc6f486fd23863fba7f1cfe30d494966924871724b23b0492f5259a4921c5c92c925f81ae496c7c7925d8692325a92dc6410d39496692c87110b7a1a7292cc7170d5e1ab42838e9324b21bfc92d8e1724ba47143b28f8ca4bb0d2464b86410d39496e352869d0c6a3bac3838fb11afa3ba484f81951bc9496638b80d70a1a01841428ee318e6495e2148de8a02b40543804cb78e2e47146a7830d22fd493e2de869c9be71c5c1a58df2a4931c5c22b80d70a1a141c9248c7318fa494c92792510dfa37340528b5d089e32da92ac079203532de37f8de91c1e32dc1419216a4a34944380525380c2370437f91630df9493e2868717249231cc38080d7249e1bf4928d1632371493e2868e930e2e115c9248c7318fa1c0406b924f1f1a353c3b2871107461bfc707828304e63734926c0a516ba485a927c50d01ae1c5c22b924f249231cc63e8fc90e021ab47b08d3d089e1c1c72a924d00422d72924c7010e2e035c92486fd00ce49443bf8711089e46ea928d2490dfa019c38b80d70a1a36c422791bb0e214856921919ea493143492490050e21349e775818d17fe406a924ccf70e0215fc38b80d70d5a143c2868e93089e1bfc0308285232a467c68191b90c5a3e2c22b8d4d0686385c773916f8dfe0a146098bd122de1c1c7198f850e1e34d45ae90b120bd49362bf871701ae14349268e1708ae0c34188806724921be46938c2918623f22693c50d00ce493c92486ad0a0e3a4c63f8d2702c603b407b8c39242a1b4a925ce3d1ab148561759214a49b143406b845700ce493c926924aa49f36ac6e6809ca49b1c0438b8e930692371c7c6876519161c42925c0670da64926356850d1d261af425887050266347c0b180f7232d37360108d350955473e8e787069d6f2dac75b4bc39786373263dcc7b1239475663d891a98db31b48ea52478c32187438d5245891a1bf407c84890e05490e1448716a483033c37f845101ae1c2284bc3c1212d41968328700a32f1afc8cb4ef98d0a3be2822c311208946e68dc86fea0bb159482e5063a0c61c127f9cff30e0140ce819870097db2fb437f523f9daa1c0a91ad2350dfd438e03090e29a2b34543814db79b6e1c228bbce9322ed46ee8dd86fea0d70e0483550cd80c24332890c24b22413c1e0148f06a20715e488150fd86ee43f28b1d1630e0140168028700a44f01b49134b5f9d262d7a88cc2cb2231443688686fea23f447c37e523d861e0cc291dce9f1d2d48e635e86daa2471c1c0c7830d1d2d485664884b0a01f1a148074c8381aa320a75dca2f14623aec5164fd984ae3f643684e098d761b6a66bcebf199e335c7048705133e45247918c3d1d86332c62f8cd3242a28444968a2119ba28cc4bd8a4b131a3d2c7a491231e5548de58e87189d5f44cc7578710a46b11241e48f86a4671bfc2258f86a4631c2422b922f8e12155c7e54dd19ba21afc36c522d8e12115c677522b8e1215947e5522992e23dac4b9511ba2361bfa5aec09d16ba0292900c70502664802913c24f05b23dea80ed01d0e09438e3818c8700be438c7c04ce58d7e0be436a4ebb9456454475d4ee398fa31ca7d9c7050d7a3ecc80d4bb5976a3b8a8e7d1310dee34f435d91ce99cf339c7958a6f1e7e33948a38a42a44b1b043695223a06a3fca910c0ef01f212c290fcbc317923f2290ec1292415406e80d8704a39f3ef48ba91ce9cef39dc37f521b8dfa03bc01f8027038201bc7b85049a0921c3a829c6ff0892414a90cc5c10d39485e5938c34a42b244c48a890b208236725d0cf6d17423e72909cf5d1ab2027a908c71704e6364a72ac6ff1bd2383c1418e54a41f34d404f520d85b2091c13a8c4d83a2313271cc87910ee453c71c8706a417411c8f38cfea31f3d047a189c31b3232248c74d6b90f235ac43b52098dfa33040068c66a40f212403c884aa40b335c7045203819a035c7c452019eba38128ffcd35013947f68308fa8a15f3db485791fb83a61bf2644c9250986248a795ca711e56330c64451f98dfe112c82951f7879630da8fac13d195947ce27a8c64a3e317ac2f98c3699631c3c38881c31961463638180ef231941ce7278135194542de37f90ab216d44ce89990730df947be02e8c3499132abc64451ed889e3e5a781c0211e0547ae36086daa08725c44b9904309f21c1a8f4c4ef1f51479e492892323cb130c0968706a3c713d47d451e18e0e1b143618ecb1a7a331a773d1311dce1bd28efd03b11e52ec65d88c7297a72f4c7e451dd9a1e38fa8edc2d30e2d445e64391170a16) (ReplayFast.packedGroup 6 0x37a2952c70300ce44fa951ca1d1e7e28d452252a1861a3e328a5c509229533ae37f805f1bd1485e2ae85889e433c843844da98bee36a287dcc8707da43ea5b3c09d16ce027a83dc7071382322483d50778dfe183c83b52378e223884709820d246d4a3e94786ff242e1c240668ceaa50f1c1c69e928722fd4a7e1898dfe9b5730cc7434c1b8dfe35cc7f98c7d0efe306a675c2d302b233ac36885f90bea1c3c6d58f0701394a3e0ac928f253e17e46d5809d0bea3c1c387529b862e435a620cc410ca14a7e1698ceb0da14a3e94782d319d61b42947d241251e1c4490b870902ae0b7c0ac8ceb019a17d42f5870f253e1c048ab86fd038217e406a8dab004636848c280a118fa2ca47c390691af6314461a8b651add4a7e38485eb253a0334920929f2536146423b8700a53f17d4387871118fa1c041ce86fd0046461294ec60b1af54a6e2828beca53331f41ce8c6998d2461274dc1951d354a5e6b78c5121f14a561388e48a527310432552918b7a1922947d2830b7a1a72946c18d1f29474637686eb18863d6a600cc0123a14a2e0c686bd0e0938de2fc86d0a2f749041f78d3522f530be3518c31185e3ec2593cb271bfd3d961298f64a4f31c146518e4f207612c2616cc73185a3e2a90bc2d319d6485c3684ecd98fa46e41d186fd1d9a3dc290bd2170e0a49e4169815305be056467585f90bea17ac2f9870f23a6490471b8e1519de49cc70281af0dfe3d746288d7b21023edc6bb86391c5a3922944d24101aa33ba935c3f124d54a1e6058fcca50b33dc72451d39b56474a941c6890e01485e1698ceb0d7a1b5a5b0cb7116c2485a940c6d70a4612c293cc2d324f238dc92082df19d64a042c48fe50aba1c1c70a9200a50315942c45279863e0b4c16f815919d649e49408e0b1eba1c142b2858925061c3c8e98093249a113c7bf51d3813a3d940148d3523a61bf2941c5f50da14a067f28b770b12113c7bf5259814638146d58ce4a4f30b4c2fc92789e373c6c90052559eba495492c527f8d7a1b5293ec19b0af61c1293dc7051eba381293ccceb0da149de23b8dcca4eb008404e5273819a33c2936d24508ee32b271bc1a5248238dc93687070af6066c38252718e2e0c2c1378d4ea4df0f4401086fca4db49040d28fcaa4d736ac051507787463e1a807c68f201e1a727fec02901412c6658c8ffd20ed49a638181331faa3b5e7848ed699731c445cb8b9b1971490e38086871f91374e6e987169aef35dc92186fea4cf04ec0b1526581d244da806cfe70aca4032931c3491b89498638083a31b61476609d813523b1497e67b8f8c9e2f399c0b1521ba4361c4263fcd771efb343c13e8f86a09b33dc34490150e212e667e88b991bfd3fee74b8b771fa13f8e5169151145537967278d789a5f33dc8ca4ff59dc637a2815c2711b25405638b82791ac5367e38b91c50eca46728c1d2410afe3b047c74b6d96da37348c18b4f013947be03a91eea3bb1c048ee8c72a3073734926516f8a1a3a4c924870922de490422786ff00c2460c3888d9f1f1a33dc92751838dfe1c5c8ca8285230637a26cfd2490e1245bc22b844f0dfe490403087170e1214346558fe51b3e0a0c6b28cf72029367e3848cab0aca1c147ae8d9f014a373437e4fe586263f92744cb8d20bb2ce461c518399ee3b8a800d001230545be38b92490e121ab4287850d1d26115c22786ff248201848b78d5319561c142ae8e670e0e058c787905d0e1e42148438e5500ee3d7463e8d5905063dec7b2809d039234d4744505d8bea12c48e484ab20ba0dec62b80f70df9349e61786f6a4b330d47ae8083203545be9248709089e115c920916e9e2b385c6a6516f8e2e1bfc03087090d5a143c2868e930e0232ac733816301de1bf480291b90e2231cc7c5828522de33dc3418c3b1a9a31547f38f1c9cfb39f478a5249a492035c35786ad0a0e3a4c92c8cf71a4e46746b192150dfe40ac3828f8f1d823fd47438eeb185218543758d251a5d3fd676087050e0e3ec47fa8de4a057035c92c8cf70e2e3a4c6938d63242a1bfc8ce92490d5e141c89c8f8f1d820634383909f1af9349e693925901ae1c5c356850d069240ac37f8701233e1a0c7f1863b0c7a3d5c25886d323921a7c38286ed0dc6402c0998c90a057349c38b834b0692496467b80d70d5e1ab4283844b089a1e048cf902b1ec2325c36991c90e0a1aec8b48ffb031a494c3804ffb8e2e1abc287850d1d261a7c7fd8c9b095612c476485c70b6e1c443878b9f209a3e9463e911d178e09c46a68b731ef92f1e3828f5d2426421c5928e04a23b0934036827f20ad41363828ecb0e0e04cc64e849b20ea41c461b502b8896496406b8781233e111469386af0a1e17d42f586411b561c3c7b286fd0d3e40ac8488393209a3e92693c7010e2e035c9248d270692496467b86af0d5a143c28685070d121a0c3888fe31876447437f919f23660a1431d863d1f2a353464b86d323921a7c0888e170dda2f1c63f8ca2a23b035c2268445223a1904680869f1b821a5434986fd1e2e0e747c284a9212234747d1511d992e1b4c8e487050d76494c0c681331f2a044465152538e0e34f47658fcd0f0e3efa7f1cc131ec219047134d2781ae492492c8cf70d5e1ab428785071d263e3c8ce8ec10e021a243418711232a1bfc2268781088a349c6db81950e0e)))) (q (q (q (ReplayFast.packedGroup 6 0x47ce8f987029cff113c2c451d5a08e1c02673ca4719cd44ee89d870ea45334f42d291bc99a331ec49d8cd098f731b463d890124521c148ea9133a082242a914cc6d18f63a444805043a08648a43814eaf9d5e1c3c8998e7f0e213f662438c7f8d5a3e025f9c61b17e531b6636913d9176490445c51998e0611dc69d4e7f9cfe466437e4d5b989e3b2a741d241209d3a5638781c105623a547418d5b041a007c38c4cf99d263e325b0c4150e0d45465138a37147228ac8a88a20a3f7164c8fd4e8d891631ca5e2cc73178a3f0a8edca6d0b8e29aa89bcfe7025a3a5a839c2b90e0a41cc89b502d81ee40b49104cff9e3e04a467f52b58e0211dc8b28f570d063fca95bc4b117963a72754cf9103763b042c4529fa53e3aa495b87030e0211dc38b834b01aa4ad47608f8f037615742b281210222047c38387050b82476c2e385bd191a1c3c13e82911bb61c4437e81bd1d1a391c5b08d789d1b321c1e68e8ca56b3aa495b87030e0211dc38b834b256a18dc32380d50b123e447c78121023e322c2e091db0b8e1c44387827d1bb6070c67c818d0e0e44f437a91310d363fcc3568f9aa27b1c5c62291c503f6438c89e8de899f31c1435e86f719f21bcc8e28dd70d363e6a754c0d50e024adc38184771d5231fc7498f81190e12ac7ec8b7e98ff3aa438b80d50e024adc38184770696190c32384ab09624a7c63f8f051be61c3c67b921f0d4a375c81b90fb0d5a3e0263fc4b10e061bfc63f8e6ca53f094c2e0870e98ff1bfc38b914b18fe358c67b8fc90d4a1ab47744ea98e024adc38184771a6a12aa731cd550e0939b6368825722794ad695a8717068a4adc32186470c7e03542e085c70b6e16f4387871104a609e473682911cc61c04146871704f2094c1a2870301aa11dc7548e931a761c1c6dc830d0b123924725929f1f52158c2b091c70a3612cc639925117521bf477d80231c313aa6381847704a603546df870709563c1c2768e9d253e2dfe1f6809c9cc71c5c13c82530e0603543828e630da23a4c380929f1e0e029c8588f5c9cc703541a287170e0a094c38182e71cc60c1c5bf8ea90dfa455c3804ea984f2094c0e08ea91aea3a62731c70505ce065412980d505a23d747318e031e0e029a95ad2b70e2e035495a85c10e1e094c10b80291706376c7498b55209216f438850498e1e0d1413c904905221bf47318cf51d1a2c8404f4b838e024ad495b87030e2e476c13e8b82a3b7191c31f91570dfa00846464b83a56a1c5c1a2864701aa37cc2e092711a9e1c3c1868309042e00a438382911bb60cd419d8b8323b64abc2de81bd0e214ad695a92b70e061c5c1a286430c8e18fc06a8b5f0da61b4435686af0e0217043878253042e16f438882791b7e39b41488707051a4a7c8c090b1186a3d7462487050d8a1b0c2768c37250e3b048ed529f851a3aa46f391570df94ad695a8d7f857a4ac295ac257068a035495a830705ce1c143238d7f0b7a1c426bfc717068a09e46df8d4f0e0e0cdc8ed52b58e021c5c1688e9304ae4adc38183450c8e18fc06a85c10b8e16f43878711209209e437e829119ea455c731805322694ade95b82530b821c3a78bcf570e094ade06a92b71e2e4ad438b86430b82171c2de870f0e22447413c82911cc635fc382819500ee04dc94f51db9f1e155c2c452bb82c64a3c65652b59e2e4adc06a82570b8e16f438892b50e2e09e47c78dc706760a4295ac7010b7a1c442e0870f0b8e095c78b92b7256a035438b82d304f2371c1488335060e4aec15e90010df94aee95d91db01aa4adc78b82570b8e16f43888e6d0b821c3c2db92b50c8e3d940e08023241a35b40538c8d1d322d9415e87050b1232cc2b087072572446a736c26d05160a4295cc7010b12158c86c8c7309560dc46e452bba5760b4c38b52bba57616f438852bb99ee4adc80a4f178c6e3c5c95d86f50d3618dc78b92bb0dee4ae495b8e6d0d7e095c1838b7f0d7a1c1438b92b501aa39c48ee91590e221bf413c901f1eb24834148870f16de3a6295dd2b72572385c38b82d3257a4aea95fc2c918714aee95c82d3256e095c95a80d523ba1c4413c83311eb20b24165870f0e02436463990d5237237a437e8023191a3b34158912181da30e28eec2d323ba33243804e71a5720b4c95b8dc70e02343c86c8c72a57b33dc8ce4f17a57239b406a92b71d823c5c95e92452572095c95a8f8f19f615942ae87050e0e1c5c73891dd0e2209e43808c731b2617048dc870f0dfa448474c4e718e2e095c95b92b50c7e035467b919f2356405473882770e223d742d7923501454af67338f8e9e2f035495a92b725723b047368f171f1d4ae695c8716a17b1c1c898909f21794ae695c8705256e035495e8f21031a4aec38281330c8617042e385bd0e1e1c44129911d04f20a445b0929f9c0a1afc3694b619eba2d8494f52bda56e035438392bb1f1e3b0495c8705256a18dc32186d30da21ae42de871104f2471437a869b0e0209e48e2917701aa1c1c9558d7d22fe31f4355909f1bd14aee2ae86470b114ae63218c96a56f0d2c38b52b58c8e18fc8668700a56739cc38252b18b821c3a957c7051eba40725cacb951c41415e126828120ad4ab6955877b1fe54aae7e18c73183e34f2922d2450e014aa60668d00a54f45bc2c4500188f2400288ec2df2239348e63e839d1a46) (ReplayFast.packedGroup 6 0x421c04e824d1eb94c46356850925ea03346c0818d26223e541a58349190e326c7ac85f50d1a33dc92e86d32392306c3758d77261e3dfc0c08c91193a04442585311a5ea0d2c1a480cd190e4c4473e93091b52452a988cb550da21c3c6d493109cfb321c6c092f51cfa0334787818d0a1216248bd925d2392345c3878f07013a09345e34d17a5ea321c28480cd1b0239f42c4917b23920d2436986ad1e1e326c7ac86eb0d1a33dc68b8d4d1efe37a40c08dfb19221bf41bd84b49cfb0634066855d25fa1c3c82f9310a5fb0d2464d85f525f94bd6643870925ea0bec1818e7d0e0635c467d91171cce3f04920809d1a6a046c2554e7d9cfa35d46a987049cfb10946774d7599e24bd41818d81190e3c3c04e90f51a6a3b2478382831aea39f4680870f0e22170485752f58e12360464392f50e06347c2128fcb24fa15742b28e670e0a321474982df062e3c4c6ff807f0172496268fcd1f1aa61c1268fcd8125ea1c0c9288e9305be347a705cf0f1eba382a68fcd81190e38546a992731a3e3c3c90052f599e24bd42128ceea0bf3c3c126824320be0c6c96a4d178506345c7ae90870e1d4c3e7498d4d261e37dc97852f5990e4bd42878b550da2474c38752f58e02354c6558cef08ee36046438f0f19161c4414292f5221a33dc341868720c64c4c3685063a4fa1c14749917b1a9a4724188818120c6381493c8e7b1eba073c717531b85ba36328bdcd0122f612aa60dc6c922d14c6688e870e9b031c1c38b931706921c242ae8caaa62f4c5c3808c871b021c0c98c8709019a322c388828525ea1a1c8cf8431222a46ec37e847920ca35cc34f86b90c561bec3c386f2a5eb1c046438efd18e610bc7fa53199b021c0c3808c870aba32ac2c492731916109438891bb050a1bf46f491b908f23b8c7c58687233e12e431e8e269b034c5c3808c8724e63604645871126321c2497a870f1e0e306c6d4809c98371c0423b8c87206e4c247b08c1aa5eb1c0423b8c8719363d6497a868f0d0e306a98cc2850e0211dc643855d195639fc7fa8de923761a1c63e86fd183641941e28f610d7234dc8f853178e2e0d0c384855d19554c561bd84aaa6271c0c2fa870f1e0e36a4939809ca61f0a1498753119e0e0272745c0231d15464e8c98704a61f352c67b8ff4a5271704949530d85be4802620c5c1188144f62f6904e999f333c89e4f9d9f3a1ddc7b74f2ba1663caa985d24518e5431e6d485f522752ed65da90c69b3b385c8044dd1814602946d4810b1ba14b269648d9c9cfb44d438785c10606340473e4ea19092212c0418ea0a61310c42128d1b21414c1e35e86f6a60b4bec38252eb8bea4baa981cc3726031aec36952ff8b8217d435492fd8dda1b4a8fdc70f1ede3e743bb91fb1ee14bee843807721b94be605182f51c094bde0948c38a5eb10949774d179a2e4bc2979cd010da14bc66bb827d0ca14bbe1e183d7086234ac8b04ff5850a3fd2976d2750042093c9264bf397e6192a750c849109643cc9038ea09d77332c75d51dd9a7243d275dcf451b3a3aec6cc4e7da4ea39f404e4f3f9e7e4772757cccb1b392c8664383c916420f3475787170dfa1c4401f8285019a37a2975c5c11e4e1b4a974cd3d1f7d4b9e67b8fe91fe54b963568d3aa5c7009c64652e183a235d291dd23b0e0d3a0e7ba8e0f1aee3a0a96fcdd70df54b766bf869ca5b71a5c19e522b8e12115c9154eaf9d5e1c2296ccd4b0ee6392296bc45723493abe22b8dc4a58b3cd496652d58e0e4b547894c5d9e5231747a792c51b32288c7a28eae970f2e1c7b850e9a58e43a496252d5828a30d265ecf4919792cee7e78b3b1bfd398673086f8a5a7317496292d19446316a673d2c7127633728d8c6f50de61b7c8d84eaf9472316a8f4cc3b1a1647a262dcc5b146a3abc5258ce6a02f1c1480b8c3699cf311c6734b39966e2ce474b52cf9d864b3662f901ea0b7249482d8922a597337496352059d863d0462f8c5d203e4812964cc3d1995478e23891e2a43b249490e8922997b3d0466bcc5d2589448607b9120a40b4b147955031a06221da75dcf291e9d41ee7e485331f5138067008700a087410c83d4eaf9d5e3aea89ed13d2409476e821913d1d5e476c66b518fa086463a71dd1db1c754686821913d2341335689e8cd4999744f46654cdba3b6336a62dceaf18b5365e89e8d9698b33abc62c4f4fa0863d3a668ccd1208632f2666d04319a23332963d04312f54b167578a0e98f731ec49a4c6d98da240a961cc7b126d4b06821897c96df410c4bf501f9d5e28428acceaf142547768ed8a6e9ce3476c538511b98da240295cce9305a63ea258ccad916312dfe5198a1d14962dfa943c0eb01ea30e2957c24b255d2d86380837106fe11dc8de8fc89e031a747808ef9095940c643c903116c146067498d4e96bf142463952af838e35d2590cc8b0e012cce9478d3a96632cc45998e969c570a1471552a38dfa072c07a8f70a027404c3844ef380ae3bca7f5c48b08ea30ea795d1db144e288c51c8a491e96311c7958feb14de3f8c951526ba48249aa67ace4f20054126099870300c232b25aac5f50da12e0e69b8c369daf3b5c67d4e039c863f02928c133190938963438e249cdb17d436c5003a006328a87dc5f50da137ce55690db19cd3c16424874f1095477e8ef88f496ff28bc673d1db19cd)) (q (ReplayFast.packedGroup 6 0x39d4387922d0e061abc35683431d2603343808fc116921c1435e8f15228e121428084730dfa375c02f91b5210e348469551478e063a7463584f11a5646d278ad22d0e021c0c760857108ee1c0c91683430e023f0474e8c6b09e2394469587111ce60a1470b8d4b247633dc8e38cfd1e3d2d2673a870f245a1c0c35683431d2603343808fc116923c5497d8273228e0634956514786861c0c38392f51b3b1ab46eb86a526221a0c6ce8d4c9e2b1c0c3568fc125fe11dc6458cf70d061c4495b9009050a3c525a4cb49245a39d438787030d5a3a4c06687011f823b047ca914725f609cc78992ad862602ac6a58cf719fa4ab477e92f8a55b1c0495692ab0dfa31f402f80c89e27314438187010e0e11dc0888e9d194a13dc8f891c8a28f1c0c35786ad0e023f0497f914708ee322c67b86830e0e3a747ab8711256e39ec27c84f7050a375c6518d2b1dca35325a4d22d0e061ab41a187011f822d242ae92f5242e389c6eb86350c821bd47b086dd18752d2691681a71cea1c3c3818e93019a1c047e08707228e2d2497d8b4d062609cc7898d4b1c8e33dc77e52fb969200a497d80532425451e91687030d5a1c047e092ff08ee322c67b86831c8e1c4495b84b1050a389c61d8dd7192235347b0862f1dc939d691683490e061ab41a58fc10b82445c2fa8e270d1a1a3c97e869d0da6472492e8cf722d21b8c6bb8d4d0e0a1c0c3808473019a3a748058e9f179e06341898f8b1c0a39d40318f5c9ea30b5c7a84c478dca45fa7a6cf4d188e451c5244f2b8e22294c7954e2198fa38825a4cb491696018c86e4d51980e193a879d0f3186e21241f3884a99eb1c1474b8f13172e33d2916d22d1aa14be638387011c8e3f245d1cf1f1d2d35466a88ba30e0211ec2378dd70d49354e2e0869c97ab322c3885109987e44226a8cba318e633c46a8870518fa2f546a980610e1232ac6778e431cce10a46f492f922e21c5a6a9ccf11aa53fde49692ca9aa7354c38b4e7598fa35dc2198de89aa7354c5ea87010e062e8c73a8473090a121c37e8ff71e0617048804e759aa62e8c5ea8d510e0a3f04384870319563d6473a8e9d0e1e1c1c74f91350052014c03190952425354e3808ba31f824bfa5eacbd50e2e2e8c03087090e0232ac6778cf11aa6390c2ae8e670e0e49b46398c7d085237a47878e5505063c6a97fc7031fb211dc35292b71bad2f563848d510e0a2f5465587171c8633bc9208fc117464bfc38780291a061c4438287030e023f0423b8ea518ca3a8c8b890ac9a071c2438187011abe1c5c677924119560a1468186fd090a33fc7fa8fe51ee92f5638087090e0633bc22c8d5f19561c5c9208d510e0a3f047ec8ba30aba1c1c2b58e4325fe2f5438786fd1e0e017c82f809ca12b2d3484a4ba3a45a2e8a6a8cd510e112e8e67b87010e2e2e8c70586890d0e1c4414292d924e61dcc03087091d0633ec7338caa9d0701843808e830e021c241428fc124c632ac6818fe50dfa12149764e838e120a146558cef08ee404c7f28d030e0a3a0c37e4e0b97461c5c38086891c161c4288bc5c10d3d382e70582850e12357c6558cf11cee399c37e91171909382e0308709195633bc8b78d5f1aa633c42ae90fb0e0a1c1c387911d1c1542162e0869ea5db0a14380913523721c3c7c585c125da38cc5e88dd70d3d4bb601f805f25da0322741c4ab06f634d487e870f1eeb014c0319212a12b390c61a8fe51e2542b692d91c91c192e8e38b87010d121c4414287090e0632ac2ae87071aa61c146788fc11fb233bc5d18d030dfa121467f8e9d0626385c8568bcf1f1646e402980631d3a2f2c95b84b506f600ac909870ea15b1a0c7138c3b0d7242b25d1c7010e121c5c7e0833319de1a24388828519fe340c37e4de38e023f0c3bd8fc89ceb39d47e44bd58e0211e47e48c73095641f45ea839506de3ba438d85b70d51445e7498701245a33c403091171a021b426c0cfeb1ae5445e23c84ab1e2234d46d4809c99ff1c5c38487010e0632ac2428fd91c863e0463290051d261c441428d4b19ee0b2c1648fc90a661c1c67f923aa24b36a42fa9124a5eb1c0c23991f29f833f0497a83490e2d3f4e2f791a2a5eb4bd459087031f82321c38b85f91fa63c443698f610e0a1aec67d911702661c043838c8b0e220a146c08de317461b7c84a86870d4a1bb4099870721263b8c20a8f74a12b4bd47e08717069617e47e9870516421c0c6438f1119f604cc38386d30d763d8488b8d811bc62e8c38083bf0da22fdc69e81330e0e1b7c84a9059082a31f47414de39f82321c3808c8b0e221bf406691ba9b0310bc82c4c5d8e0e270482d8f4118b94c267928c609f831c5c38492f516421c0c64384570bf23f047888e6719514c4667b86a49d7730f475d52f58e2e321c97a80cd06920d2c9888703261210c4212908b0e1e360438286bd24ba1b5c6d492a91bc63a4c88b84aa9b031c0c1a480cd1b02321c0c692510266421416f8317262e3c4a984d2f526221c0c1a480cd190e4c2438286bd24ba1b5c6d492a91bc63a4c88b84aaa613360497a80cd190e4c44381834924a23a4c16f8e0aa6234bd4988870524ba17d43878da9019a321c783809ca6234bd41a580cd262210c421283d126124bbc85086fd1b521c3c6288cd8a6234bd40668d810692321c7878c9b0e1e4c4487d4c9b9e0e) (ReplayFast.packedGroup 6 0x3349795033a0661c142ab8caaa06733bc81987172482113c381870101de1bf403091b9248a48b48028d5718e61c4467b8d2f050a44347248e9305a60b7c0a58b771eba3742819ccef0e061c5c0308d711a2a3a4c92092f2a45348a42d08d3ca04f38ec58c4fb38e0216f47288e270d2a3ecc81383dd2066470a6f9d0b50df9380e0c68e02a3bf30e415882e3060d434669290d096f7171c14786489d173a2c37e4ce3820e328a75ccf5d210d336e66d8eb898f731ec67152c3a586338a6c7cc7b1b1d4b069618d8e98db31b448c511ba23624625b7cc6d122d334e88d89169997332c6694ce399c62dba6c7cd8f16dd338667092c09d7b3af49604cb79d2632da911d2230e012f0e5e58bc2a03f16247c74ed79dae1c0a955d2ab0e01496e2fc925a9dab3b5438151258bf244928f1d1e30e053f667ec87029ba7374c38152a186864a8262fd1390e1136be9228dae98e3307463852d9a5b21c5a82bc06320ad367e7498d9ea1db43b43814eb19aee3ac28acc6850d394126824870296ff1c3c516912716fd3fde4c689131fed31866688c7b1b1e2dbc4ca8f3d18b231b448b89311d7a4b044c88f391e4a31848ac8f231d86317c80f8a271e6228dc7a68b7b205e477c51088fd1466244c5258df3125a28bc66e90e914394b1e24184aaa2a328dc8a88a2c99bf337c96351b597fe30247778faa9a4f34ac6934ef99df2493a693c6bd1a4e46d2738c5f9192d3d2e7a58e709ceb31848ac4c6398c61bf26efc5c10d39459e3828e4f22ce30e2916d22d1bbe39d268ecd1d0e0139d673a87169feb314c8234d1d9a3a0e547e34e298aca16228a3c4b9201144be897869e9f833abc7944e759cea17e47e086d0a5ff3fcc383818d02662e8a7e0cfc10d4a3f0497f91471c523a4c8c687010dfa40a437e870119161c44030870118e60e7491680cd1fe92e8e3808fc91fe62e8a8bac6f122e93f069168e750bf23d847e04c719d2631c27e0ce290e02305c97f922d228e3a4c8c68e250d061bf47f58cf70d121c441428d4b1c2e0d0c73a834b0bf23f043698bf523121c1c6b98c7d18361a7c71181c306ee3b1c25a4c1b982e306c37586ed17e2473a8c4c5f9192e1c140c6918897eb39d4916834b0bf20d0c64b87050da61c047498cf70d121c441428d4b1c2e305c97f91471c52463437e870f0b820de488b8d9d1eda306c37586ed24822fd48e791b32313462472283111e3938a673a85f90da2451c0308e291cea48b41a59147019a17e48b790550a1a1b4c35286eb222a31ca714ce75228e45bc82a850d19ee3534030914725fe1c049168e750bf2367438786890e2244640668701245a39d42fc8f611c4a312c97f9147255246cc3838311187246262fc8c9723921c140998cf2a28f4bfc8a387011dfa4bfc8a38fc10e021c0c7ec8c651f922f3c6eb86a4a28f1c049168e750bf21c0c7b08fc11fb20d0c67b86830d123894685871125ea3e0463282850e0e1abc6a684ef1d3e2f3c27d914706263e2c6958c7d2312490422b8f952392044471451898d121c4467b834b1b3a192c3878e23239206f493d511598fa37a488a844b0c9d4bfe73a922d069617e43808fc119163d843698c97235e1b4438887050dfa3a4c14292ff00de46248bb8cc91cae12ac387837106fe461c67d81330e0e416476c86a51f922f4c34986e30dda2ea438d8d7d083e10447154ed980de33dc9548ed9248246a28c3cfc10e0248b473a85f91ec24bfc8d786fd00de322c388803f0da23a4c64b87051992395c38784ab230e03dc8bb918923923f4c36986ad0d5e053462b9197193a068c8d992531fe94bfe38192ff08ee4adc7125309a6124562954c701242a467c34391151ae539d673a8716a25b01fc8964e759cea1c04871922d1cea0d2495480cd1a021b42954c7171f821c0473a91b100c248b4066834919161c4414292a90e0e36a477e8f5918e63b8c3878d230192447437e80ab004649326d4d22d1cea3f0438091b106924aa43838da919161c441428061019a467c34186872366445486192490e0a341494d9250a5531c046458711050a018406692a91dfa3d64639869d22123b8c3878d230b8e3e6c064911d0dfa07340118f7716ea4932954c701233e1a0c3439115249247466828d72a493304c35c8e270c721b626d4c6d11d9236a476f51b18e0611dc7c051479d821c0c63291470e0a063438392f509ee375c69591b09ceb39d438b4cb19d26375c5e88f9918e32fd46388cb09ceb48b41a48e7500c23a4c924870523a24aa435e86d2a3a348b438090d924ba12ac6d48d351dbd492673a8061245a0d0c74980cd0e0249249288d8d0e0e49148e8918d0dfa46e46398f8b19ee48548cf8c17097234f46a590651c4e1ae470b912ea3a339d40308e932492363492292510e0e48b41a4870119161c441428061019a12c42558d35173e3b7c0528da901023d8482c86d318fa44545d78de9221e467c214839723a21a92924ce7500c248b474980cd0e02492428686ad25fa4aa47b08df91b3a1c3c97d8eb71a9633dc6398e3f1a46486a6cec3490da60d2c2e091a7222d4bf673a850d00c248b41a180cd0e02322c38884b1050a4bf46ce921f1792467c88a8f8aa5fb39d491683491d923b7c6d486d31ec21c046458711050a1ab42868061019a4bf4376870f2622326c75b8d4c9ceb))) (q (q (ReplayFast.packedGroup 6 0x3a34380527d8e1e3e647c281c31a6a376a5f2c6ff17ca2fa41de91bea5af0e741e38e1ca22347948884f059e0a30f28c8c4c3232145465139150a01f11dc86c8702a03309bc6c94ef185623bc2963d2c720313b5e23d9018a31b157422785889f3b1c3c2e08f9ca2cf1c1462584f50e0e3a7c188818d22cd48ae7b38dd6994f13b43828195194d48563568f569d133a2470252318d0e354a81dd03b20c1495e63e9256a33705048cd4b8389de13c46eb8b82a5e745bc28c4fb385da0c1a819ce93251e3e0275ad28f1f4d4b269648f289a6724b47578914993f3a4c9478c9e9c071c147019278a50b115c2b28588a5ef479497b525f990e01847c04f6384b23d8a812c7051eba30d470691931f51422676e8c8700c24222933c0ed24cd49362ae8d791c8e1c1a7e0cf491e8e267c7a78e911f81421634790849cdf1bc4350509d841a3ab28b6c471256d3be62e3869c9e0331f4639512da25a1c127c1c0ab1f05401624290049a5334a4382524f804632327cecf9d0e1d2db637e8e0f16da37a2674ce9f0e0d409e8138ce896332c64674510d8d1a4342985cb6d1c1d4b0e49892c2a33f23f46364e778616353a800cb3d187142ee3828c112175443e492892323ce4bda64ac381095611ec69284ac96f717ec5bd4bd598720b245ea523d859248f2697cd2f25071a2438851b396ee46cc7c150559aee358a614cef1026e0bac61a824b060d3bc61208ef0a36731f46394eb39d661c0a89cd1390e11433e7458710a40f21244259207219d3c6674784b09dbb3b7438480cd1dba3c648d987030e2e17e4614905500c24a0c64a4f0d885e31ca64ac7110e121c0c788922d192a3c3467d8ec1248a3dac6fa86fd007e443c06481791afa385c6a74edda3661c0c38b85f91e2230a40308edd19f54396387911d1ab230d40ec8d6c9dbb399c2c451b3985246cc0668ceea36746cc37e870300c230a438b922d224a37e47888f0d19f649143808dcd1916412476e80a50e221a747ac8b2b007e171c38780c9038243946ac51b3985246cc0668ceea36746cc9418710a3671c5c3818061236640046c6924524fd400678c87170e06018478885fb20021c028d9cf190e061c5c9168cf7236617ec7889194a3671c0c03090010e0130a63818717248230a422591b30dfa01bc8dd92830e2146ce6148f19235e1c02614d2410e061c5c0308c290dfa46cc38492830e220a1473b803f085210ac8cf8f590e1e4c2c74551b398521bf4381806124821c5c22791bb0e22322c3804c298e060184920871718524a0c38891b31b1a49148dc922d1a5d4a0e2de92830d3946ce38b9241245a1c0c3848c951d260b4c8d9869d0c821b42614c70300c2490478c8717245a41f4614910d0e2216f49278f011df233dc1bd84910e1e1c14843916d213944362279241221a2ddc38084791cde12ac3878d35223a4932614c717245a30a4812871124be493a812c2851a9d30a678c870300c2490438b922d1d260b7c78886410d3a1a7c61490250e224a146998273216a3ad43825025850a392c3804f19a45a1c5c78c8701204a40cc2fc8df920923ecc97992310e0e485418686bd1c2e48ac8c686fd19fa3b5c38885bd1ca2456480780cd25ae2f3c9168f21192a49f47304ed7a45a3ecc9158ed7019a3e4276bc717245a3c6481290330bf237e48248ddf24621c1c90a8fb306220c4c70b922b1dae033464a4ed78e1e1c0c0bd8e871cbe3b5c34b81150212045c78e81d922762d6c7a9504999ee358a7d9d2f3204a15942c45215a04a40cc2fc87171bf23c649168d4ea04b1c0c91592310e0e40cc916924108ae32548128e171dd618d4316919f0d394096381871720664bcc915924108aa111c91692310e0e40948c184571e42485478c8d4ea42b1af414292150e2233f42de91591f6548ae819922b25e53c6681992f30e061c5c74982d31e31409692084571b6d48c69188c8b0e0148c681992f3246203349799025196648b47c8811920923452812c7030e2e1c44824918d0dfa48b414290252482394c92280612371394e68a90498e061c5c81985f91e214bce9798709245a41240668f90a09304648244f77a1be1c02824d0491a292dce5b98f76a0931c0c38b90330bf23a4c16986d0a3731c048dc8c72a5af3944346839f1fd63f1a979c70520661c5c381845725e64b5c38383130622412407480f11c061c1472787030266459c65190031ca63a4c9345049a0921c1296bd2d720654bce81984570e061c142fc8717245a37e497980f1242e1c1c0998e031ba20cc47848cf49ba31c1422b87030e0e380c099922d0e2e03c416f8cf51c9149fe3808c7324e646e2979d0330bf21c5c38180611e194a4e2fa9292a06749cc38180611a021c5c819870725e61c0c380806101de1bf48dc9245245a40143888c73050a34bc67b8e4b23563a4c16f814b062649fc3828f5d1ba14bce38180611a021c5c6b88d151d261b42819c70300c21c5c91690330e12033464a870125e6491407786fd237231cc67b919f235a46ca979c7030e2e40cc38480cd00c234046b88d151d261b42819c70300c21c5c81980cd1a024bcc3818701019a018407786fd237249146d892a999ee31ca6d8c7030e02033403080ef0dfa46e4922922d1b621c446398285232a4aa48d58e9321714bce81987030e2e018468a8e931ae2) (ReplayFast.packedGroup 6 0x2d648018b3d1ffd4a8e382870f004e07041ce8c7d25324a8c7ae8117250e407480fcb8f1ab943766438b2121ba3dca982c71718e64c14749903322e63c2a86ed08716524372942c70108ee4a12982c6890e221c5c6979049209a1bfc6bb8271246a113c73f908b1f0e15943878c8726094a163808703248a4a1480f806708f21bf280fc5890e06399c65652859dba113c37f4b4984b22d22908cd591691497e2ae8588a28b3bc48a24b93835a2e4c5b6925e97271c5c0d581ad0b7a1c446fb81a11dba3a4c3568d651a9e33dc5c982cb22b248445908457250a407c3828fe51c9e486438790571eba35e4723855d0e0d484676e86ad0e2e37dc0d581ad0b7a1c447498d6519ee45648e29129242236fc97d8ddf0e1d4bee97d87050d7a159471486350ded456686986a4a4bf1c5c0d58edd24be45648198b2122e646e604e85c11e0e1c3a8cacd0d013a45ce2fd9172a2b3497c38b81ab035a37dc76e8d6319ee471c63990d51bd210bc28c8bcf1bae1a925b6d25f0e2e06840d58edd16da45643888285232a46e45998cf71f021464639869d0d4a49fc7b58ba924ae2ec437e8163203e03bc910856b09562e7c7ad51598b7a45625b6d25f0e2e06ac76e903316671c043438c7321aa1a742178df71bd144a63838edd0d5a3a4c38091b91a5e33f469e4d0d9a6a047c2554f15832a063c78a522f8d5a1b5a615c68d0d4a1a7c615862f1ce53c5678a92410e0a1c1c066922e9c1f31f40648e0f050a3432789cc8700c23a7278ad22d0e2e3c5438287071e2644a476e8b3316d94a9e87e84aaa2533c4c9168f151d262db63808d2f1f9146e63808d2f1f913c4e3828edd245a1c5c78a870709da3c4c69d8e9d1daa3a4c64387011a5e46e463990d516d93c4e38b8edd251e3c4c382922d1e2a1c1c3808d2f1a7a1b0c89492a700c249fc37e51299dba48b43838f8f22521a92953c06f1dba155c93b92a719662da436d4f138e0a48b478a87071dba1ab438b84ed1e264a3c3808d2f0a324ab464391b918e6435437e842f261633aa789cedd0d5a13b47d452f3a5e63a72923d2470ca14ab659085189dab2c8476a4b6d885e2db278acedd08ee1c026a4c8f31a9223d2608cc0f182a44aa606cc0d182244aa6fbc2851bed2d262e0870e992b32543804bc397861c1a818cbe32061326e23b8edca3ff0fac2fd8c8723fd2f2669a8386995f1c4437e81d3195d31865bc8c60a2cf13bc8b34b9b9d261b42614c2b1185146ce5b591b29787123c5e151e9a3d21c0a5cbcb971735487e6888716a2bb18ac8ae4f839f061bfa711ce230df948f6138923ca177303485d5257a482495a780ccf71e014676749919ca5434a8438b4ce58bf63392818cbe7206144a661291289dc71c0476e84771f0231cc7719089085e37a290dce91233d3e0e1398f82991f03547854dc58e12113c6e250218dfa00e46344b858d7e464a762cc7d0e22083c762839d170a1bf40e080ed172a30e40119021191d37e66fc8de8a14b3b2c8524ed18e020e747f58c7296d349042fd83f101393d8e3688f631eb21c3a7ddcfbb1ee62da476852518e0641f425886fd248a4942818d031239e1bfa71fc4771ead2c861e48b210dfd34ce7918f3b133e26347488d3325953ade02f8f62a5fb1af436b528da51a1c227fbcccb1fee3f0272dc5b71cb52dd63878a2d204d49460338d8ca5371c1409990f09a0b090415b830699c71c141758ce2a0471c240ca8f929c4311dc9228d070e2d2c9e5958b269bb338746ec8e20a17f1c1c72187051dba1bfc3818c8700ce01b437e839d1c3a438485f8b991bfe400c81190449bcb3d746f252499a3635ea691cd77050a455a93ece3324f936a660591f0a32f1bfc3079068a3531bfc38183d11c571bfc3818485073a2fb474e4d2d9a5a1c1287ace930db61b4435d86bd05fe0b4461b870518a243d25e9cc371db3302460586f6a30f3c2c7c04f798dfe37247c34b159aee358a65cc5eb0be642da8aec61b0c6a45725d2cfad174a406a5cdc711173632e458a8f79041a084438c51e7a3ce1c028bbc5eb22ed395e27b8c64a2ef1bfc84c91251a021bf4643839d211a1e047d25115930a4a3c4c151cf90f241fc43b4ec78e1203541a28db6a3eb1c0c02b91f49c4707440348f709a631bfc1ff8d30983705ac08780a0a31307445fac0691ef543a61388c3497f32fe48df4d578c1a355a718c0771c61337636f8d7ca3871bc43524ded9aee09fc6f64d578be239aa85cd13f0e02414c37e50bf9c8601b47798fe5217d36c638b830f1a2a3e328d6cd771c2e353a6c2cd850e0d39de38b83431ced4afe16592be99eb15047c54ded84f209c48b08e6b1bda30d2802d0050e013c262428c649ba309c46d152178dfe30dc30591bea5a73dac72f52c99d7e333c5b789311d7a23f4489892d2596264c7918f3b133a263c7a7914925913d0e7a28f4325a547de1de91f69d771a745ee86a49a33346438b5111a322444262dccc5199e2dbc4988ebd13223c8c76192cd11fa244c49692cb131a3d247a08cd71446363c4ca8f2d1e4a39d46688f3d18b2289c79891511e9a2dfc62d8e391d7549a63528bdd0d39394e3988cfa9a2b0b2493087109ea744ec733816296b701b47ae513b85a61c5a8bcd245190e45e2936c6fd00ce49b285fd0bf0e0d39861a680d503752fee5fd91d69d1b)) (q (ReplayFast.packedGroup 6 0x3242769cf151d82033476e86f71da60c1c64592190d7a1b2c96e87110e1e1c1476490571eba42240534c4586921a243888cf7188a34bc1698e930d061a1c6578f151d823b748f48c13201147a6760900b031a47a43824b7d9daa1c0a671c93b1d79461e27d8d2a9ec71aec37d506d8e0639143988eb2a5af4b5c37f52838d7e0b9c3694ed99db2428a8bec709031e0d0c7c94ce19d7a338449e8c89125942968528706a0971c3c12882bd20953d4e5bf8c34a033406438b4e71869239c2953d255241d465638b830d067e3e32882cef32209328e09e8e58a00b1afc7364fdf98e6305c6b94d959b2a1c12657c0cd260939862fd8e60a34317e494852e5a5ca1c0a61fc70108de30fa7a1cd8f1d7e333c61e8ccb18da24c475e899719aa245449692cb13263ce47928e75199a3cf462c8f291e9e263c79d8ec3259a289c79891511fee3d0c66a8f291e9e36648d08e91133d4c1698281ba97932f246578fdf071143161e886fd1642321c93b809ca2a704d46148c389f4f3e1c5f68eb11f4d393e72785650e0934a60c68d28a1730b4c37f8d7121722c543808cf721bd3ad67498eb49cc339845a486489cc30d3473080d5260b2e4c7c74f7d9aee3df25c9cb930e01430e6438b211a1a02728b9ce9322e53b7e2db8edf0d3d33a627c8ce89fc3385c7f04e7f848a0b941834f67a0d612aa865d1ef186a466c61c4fbb8dfa31f438881c11f76432a942cdbd1ac62dac2b290e6a44f074413f9226a52b0c3c94a503ba0761c125c9cb93250a06840d587171ece1a1c3418e7f1d26430c89d92b91ba61c0c98284ab190e34d404e82f30962454c86250c39cfe3a4c7b386830d0e2e4c94281a1035645cc8618e151cf61b448028ca30bf2053c8ca4e7f9ece1a2438886830d0e1c5c5c99285035a06840d590491a5e09fc13886ff1cfe159438292a7095639ec7ae8da70d7e1b4c2fd85f9241d4a9e38b81ad1ece33dc7c6904d1a5e1bfc73f85650e0a15a42b5844f0d121c44824827104fe35dc341868717264a140d081ab254e1c0c69184ab0dfa3d4c6868e3d22fa39727a9c70316420dc472d8f78a54f1bfc73f844f219a15943828f5d1cf64a9c6d386fd2243159438282eb05da3f9c7f291ef22423d4a7b3cb93250a12ac2588b9f1ece3b7437f8e7f17b24a0a76fcbe10c993d9e5c9928522b22e4c94284ab03561ab47cd8f671dbe1b6c8368519190e2c841ad8f630df941b635f8c5317264a14258906d230e1c5c0d681a11ed6147c93c8ce316fa2f547c68fe71cfe2db437f4edfa50a2e4c3568f9b095641b40d585fb23fe17e489285eb0a321bf468683591dbe1bfc2278bec9ecf1ab46298b93250a12c4255906d230e06b40d081ab1ece40dc71b8e1521f617ec8ff870f0a3234347b5851f1dbe027493c870523261bfc0368db1242541b65c9928503561c0c255906d208a3f648ff9036a08b2e4c9429158a0db2e4c94284b10e06461c86a8717035a06840d58d0d20da1bfc822857f08ae404436586af0d5a44a48dd8f831caa017c7898de70dfa3a7c627839f225a1c446df8b829cab2d7472a5011a0da1bfc0d592851726438c95390110df9411637f84ab0e06435438b90451f02438c8ff8df8a08b1ab48ac506da50a2e4c25884ab173e39fc5ec9282a0232e4c94284ab03563e049828c8723fe3d8a8c3d28503563a4c8c38f81260a321c8ca51878e2e4a140d5928f1dba3c4437f91250dfa0e7463952838ad63aec6e48c72a3774a1426f8ee90d4940169828f81190e343404e53058e062c847c04b938e2e06b45c99305200a3e3467b869ca00b4c1494281ad0356401422791bb0e063c448928d010dfa43341ce8d771c9631ca8ddce932066321c7858d0105fe1b42802ce93250a06b40d586ff21c6401437e869d23764a0a982d28503564c14749831f0d3a1a1c8c386ff1dba438c9478d011bd23ea463e8f8b179e40428c3ce7f250a4c1474981ab22e61a7c8c3913b0dda1b5a8c3d1870e054c1694281ad03564c1438285651cfe1bfc697869ca60b4c1437f8e7f1fca4984388844f0d3a412493f827f1eba496a982cd2f0d3949fe67b904d162a1922802cedd200a49fc38882851c9544d66438b2122692e4e2de87110e2e4a140d681a103562e4c37f8e7f260a1c0c83686fd224a41147888dbd9b7a1c5a822c70301de1594822855d0e0d41b638186ff1cfe113c38b839d18e633dc343869b20da15947f391770e0a3c7462a8d730e0e04cc679915d1dc941b638b8f8d1c923c446bb906d1a0145de37f839d18e61a1c67b8f8b0e0639fc2278565208a1c1c6b9908d0a7245dc8f58eb11bd54c169428b930dfe06b40d59305073a1bf49428b930dfe06ac0d69305073a31f473f844f0b821c3c2de87110b8e1c5c0d081c1004e2c8c67b8d15238e0b2c3b291fd1d9a32043528c87186240cc6a785651fca1c147278fef0d7e2e3c6ae8d6f057a17ec3694b8f990e1704387802716c62e3c8f78c3518723f645a88c4b191a386461d82bd0bf23fa27f7c5651fde43728fec70f004e1c5c0778109022e4a1c6ae8b8f21ba353c7498e2923f943762b28fe520c2437474e4b238b821c3c01385bd0e2207041ce8c7d1cfe171c38b8ef5164609fc86e90331f1a15947f392a316b204246dd8117250e407c8304b598e0a1c3c01381c119023ed46c18c351c9e) (ReplayFast.packedGroup 6 0x48b490b4c5ba40e2dfc62d4d859b0a481a8e7d1cf240d46368c692069f832dfc7e04f779eee481a757cb7f1d5d332e5bf8cca999f2dfc6675299a532481a83bd22d20ed42f685e9206a4df49bc903529da53a481a919d22d2465476e5bf91daa4a7494c9035261a4c2481a6b5cd6b240d41a69169068a3af48b48eb51f9a45a47e28f0d1e1240d38e671c9206a16f48b485b508da45a42328e5d1cb240d47368e69206a37f48b48df4f87a45a3e1a84bd097240d453e8a79206a1bf437c90350c9a45a43228afd22d22bd43868709206a2c7458c9034bc39786481a83ad075240d42068409206a13f427c90350a9a152481a855d0ab240d419e8339206a0e341c49035099a132481a66acb7f19a9365e5bf8d9697db48b45f64f559eaa481a770cee1240d3bb69168eec9b6736cc9034f0b9e16481a765cecb240d37ae9168dea9bab37549034dad9b5a481a6e1cdc3240d372e9168dca9b9f48b46e74dc99b92481a6cdd22d1b35361e6c392069c1f357c9034d8ba45a362a6bdcd7b240d2dde1cd9206a2630e5c9034fb7a45a3eda7d2d22d1f493b4e226920696c30e8c9034d1b9a36481a8dcc60d240d34863059206a2cf183c9034ef7873a481a68ec42d240d3ade1eb9206993711149034f158f02481a742c44b240d3b8e2279206a303109c9034cf18846481a917c3c3240d379e1e392069e1b0f4490351b387fa481a6f4c405240d404e1fc920697ff1064903500d8836481a77dc40f240d448620492069d5310749034ebb8816481a926c401240d38769168e1c9f1348b47c44c01a45a3e1a5f8c3f7240d44f690383cb077a44f48fb52d3a5a61c0a8f6d207248247b296bcd7f20a5455e9169156a0a72d2464650b99baa481a6b4d2070e021a241d18c72a4bf3b5c2554d4f9ed6353a867d20718fa0e8c8674c9f8bf2327c38187171e22481c2248c9f0e021624381925f21b237d437e80671cce33ea710ce2124f1497e9169207193e1c0c224925f1ad21624721871724c64c1404b90b8a4bf481c9168c9f0e06112436886d324be03bc38086fd078e0ddc82992d707ea2fc4600525fa40e11242c486d11d26327c3818e671cbd48d61658c38993f1c5c9038c9f0892498c2fc92351c6d48ae5e786ed2455327e64f8e370bf248d26a1c1c1059603dc6a15137a26e1c1a64fcc9f0e0e481c224925e993f481c224858919de2c843808c9f08ee4984388924d07e60ddc37e8ec11d763aa40488dbd0aca1c1491a8e4719424484702524da40e2c8438084771d82112475584b5249a17e41fa524d96421d3429087050202493275dd207172635a291ad20708921624380856b0ad211dc356923519ee3a943528ebb1f920e5c7748efb096948d6903844919de1c0423b92610e2238a43828b210b1215743838e471d261ab491a8349069636748e486d30e1e327437686ef0d4a193c3418d771cf604348065235a45a481c35784490e0211dc93087110b1215a42b58e9316423ac480a92351f6e193c72d839717fe3bec1fa4bfba45a2fea5ddcbbf1776406a8cbd22d232d369e6bb8e171c913a267f38fe50aca1c147ae8e891b4d32ae1a580d5260949ce6bb8b93024640366c1900d1a95465e2de9196988b03549824d5ba45a481c6438ef31ab63e926a7c4ed19f53c0689d81629b23481c5f48beb1b21438e89d830696ff48b44485207a45a1bfa5a6c4fb18752d1e5168cd112163afc6678b6f2586265479e8c5912623af44c88f391e4a39d465a8b47169a449c9038a25187a28dc6658ff71a663d3479a8f41259a335c5108b7ea45b1c5c91690e3050a1c446458700a4f71c140c6813324f52e1e2fd85f9013935162388d4497132e245c34edd80460282844c259014d306660c9228a1c7438c8448edd0e0211dc78050e3a11233dc76e90e31a9e3114384870108ee33bc6af92731956404c6f491b31e1a390c9798de719d21a9434e912d0dda19043694c45819a311263fc48118fd470635290371bad311638b8c4521c6353c70b908919ee4c1476091c10d4a1a3c3468edd0e02402c81b86ad245d3c366438f0d1bd1438e8448cf71d261c5c76e870108ee438c64f8c73085e37a40668cf0a3bb06349824d45979612c2844d089019a33c2844cedd1aca1c5c8448c45245e1b42844cd631c923b746b290890e2e1c2491791731a8a32ac80986d11fca4774382522f8bf63b742fc85f50e1e3c1c844809ca3833b0476e8c45031a1c148e086bd25fa48bc7f091809bef1ab43684c45988a1c02657cc871642028a622cc45195e09647ac870e995f32bc1698e93188a033434e8df71dc532be6228349195e353c6fb869c995f0d246578c451d0a385c78a8c9b019a3b746ef870f1e0e3adc04f86fd069232bc6228cfd0c42385c7608edd0d3a322c35285c51bee18bc94f86350c561c4434686eb1ac61b6c16586ad0d5e34746eb900b209e3bdc8b3818d1a413c5678a8ec1019a3b7437b869d0d96438c8dc4e85869232bc78a8c451d82033476e8e851a9e2d8470b8ed30dee44c437a8b770d1a1b2c6858c7321c6383a742cc451bee1a72769c349188a32bc70b8ed316c30d246578f150c2a186c70b8c451d823b745b086bf1d0a1a3c3468edd0bf21b6c76086ad0d5e34a48054b618c42187c1a483070bf24b743528eab0d1a1bac23b8b610db612c438386ad02f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc38b8af70d5e1ab457685070a1a3a4c2fd86c90bd617d4387911d1e0e2fec73c8dbd25523bdc5d286fd00ce433c05080f701da45348c683090e0e30e47658c5525d145362f5914d1eba30ac382514da47a0c4c61c8c5524a52fee2fa870f1e0e41dc388911d0bd6473c6778343035e2c644f88bfb229a300470e863921321a7c383868f026643046c2514d9d7e333c4309149187a332c636834321b61c442fa870f223a28b42fd8ef7174a1bf448580671276244c86780a1258224cc07b80ed1eba333475e914d241609c44cb8eaf259224b479492cb1e9e264c4c78f391e6e3ccc62c8e75196a30ac4cf8f491e6a4b347958cd71e82270c4e09109062633dc6a54bfb8bea1c3c83b87110e0a2fec5d28c2b985638fa5fdc70518022fec31c8fab0922389a8e3c70122de143c28691c7224a1bf477b91571c3a348431c91f10d3e34c45de8bf121223e128e3c70122de143c7be90770e223a9c5d787170d5e1ab4283850d1d26471c7e68d651f8a1b4c64b91c92072464c8bf4fc599de4974382517f99de36743878f07223a484c369827106261bb49888d4a9acb33bc38b8d9d0e1e3c1c83b8711223a3d846b2917f1f8a3124909827106264bfe6a58cf725fd3f1668d8c370d761b4a7e6ccef0e2e3d847608d65031a45fe383925322fe34f45f48fcd1f8a413a6b2ccef24ba1c128e3cea70e021434287916f175e1c5c6778f7d25523bdc37e806724ee2d74052809d260a41dc3888e931b7a1ab48e38eb11aca39ac5bd8b4f1f761c3a8e3cec1238e4b9c69687069efb45bc3808cef0e2e143c749834b1efa358c67b8fd29a5b06349458d2d1fc13f4e94f869c9d4f17e47538baf0da54aa660092a91d612e9677b86fd00ce03bc94c4ea79d4e1af43824ea78d923a9c35786ad22de1c0428785071d262e9481cc6b90d76494a5d2c52519de1afc7608c9f02662e9481c8f20974b33bc29286bf1d8204cc70287170696367438790770dde1bb4388864f1aee44747ae83132622352a753d16f0e0233bc38b86ad0a1e141c7498ea7174a1c1c7e986bf0d921af438281331c0a34dc7b08d9d0e1e41dc388911d24aa0234138831302c6352c67b92069a6f2e943838fd30d7a1c1435f8ea70266327c81c8f209fa717e45d786d29cf33a4c73c4ba5a2de1c045d786af0d5a143c283850d174a3f4a73ccd9f235a1c445b08c009fa717e43694ba58d922e947e986b90d7634f476585549fa73a4c70b85491f6e35dc9738d4a974b33bc7498ba51afa45fc3608eca9d4f45bc3808cef175e1abc356850f0a0e14347498ea70d923f4c9458ba49fa733bc7e987071dd61bac7434fd39fa63edc6be8d7702fe4b9c6a54fd38d763b2a753d16f0e0233bc5d786af0d5a143c283850d1d263a9c3838ba51afa3f4c7654ba58e0e1c5c70b8fcd249a3b2c2a285ef1f8a30048278b61069636f43884fc59c2e35dc7548d4b19ee3f127e6c7071c3a3f342678cfd1a7933763838ebb19b93a9e8b7870119de1abc2878507031e06343828ea7174a0f6c73c83df1a6e475c8988b771eb52ebe5d7920d1d1645bc3808cef0a0e14348658cab0e2d432e77b86fd1b82095c06a8ec11b9a1afc04e80a702d21d347534baf975e45bc287850d0e2e30047588cf718e548365d7916f0a1e14349068c010e2e3ac467b8c72a41b1c045b08711175e3a2c2868e93202a483411e83070d5a33dc35292dd21a5483638b870116c21c445d78e8b1d2645bc80a850f1efa371c16482cb19ee3bdc37e8c7d241a1c3c2e0869ca41b1c449068251041e07041838b730562432a745cbaf22de1c042878e8b1f6e1c5c7588cf70a1a2e9c2e0870f1c3a3bdc37e86a50d5a008c86992dd20a52e9e8b7850f1d163edc38b8baf1d6233dc34e4e8b975e3a2c75487171d6233dc7004e8b8d5e3a2a5e0c707095612c45cf8bc1237a3ec25b9c71104e22dca745c6cf0e0245bc28790770e222ebc38b8d9f1d2636f48ab8c010a1a192486686fd18fa422c5a4870f249e350c15e8e8b056203b49338c390e0e2e9c184909ea4cf0c449338c38975f45bc9318716a3430d2c8b391a0974f2e9c76f84ab09622ebc5cf8bc197822f6438d50c3a0fe3f428ffc5391f9146366df90770e213b2684c86d2a0af415c365871706923b248ee8707231a3e449828ec10e063a4c36791ff17ee48bc8618bb51a562d248d68650a3ff1c0c74992b71d3a13dc8ff86f90dee375c3598d2aa3ff4af42a18fc8a0af1c0c25584b1173e1c5c76486ad20ae1b4c8ff92b71bae36b424c8e270b6e18e431786411f6e1bcc5e08f789b5b375c71286a4a0af1c0c25584b10d92309c35d90571b5a3a7437e8b21218a35ec6288d210c2a34d43288e3d2421415e6a28e2523813b261a18195260948663818e5f19f61cc477086fc9a531c0c5a38ee10df93e9e77b86fca40f491497f4b479d26141c9698f6b1ca52dfe5bf8b46a18b43149034f4396fe3d0a852d0a5240d48b69168fa6a097412c9034ff796fe3fda768ced1240d3b1676292069deb3bd49034dc59b8a481a924d249240d4576916915c9bb348b46ec4f79a45a3de2715d22d1c5534ce5bf8d32a35348b48d44cb9a45a32e2647cc8f240d357e6af9206a0ff41fc9034d31a45a34c28fbd1f7240d345668a920697cb48b45f24d579aae481a5fcd22d17f14b265bf92c8a42f) (ReplayFast.packedGroup 6 0x3a4c8b78bdb254a1bf25edcbdb222e1c3c77185891abe15743834bdb9dc6162495c87051cda45bc7498bdb1c8a15743834bdb9dc616245ed870f01de1bf46af855d0e0d2f6e74a87010d0e1a0c38b92b90e0a39b48b78e9324c617d45ed8c23248a03bc7198c210da5357e95c87050266357a719cf8b187635cc5e887071c6604cc8fdcc8719f5308e95c87051cda45bc7498ee30b1239142ae870697b71c04771858917b63a5434d8e6d22de1a0c343871724c6390c95c8c230d121c4463e8ef7174a1bf403380ef1ee247ec73281d317be1c1c5d0855b1b9139b67718e6d1cce1622736c7011d2a1c5c77185890d0e1a0c88886fd1cda36043838d5f0e1e1bb488b4d818e023bdc84686c11b01444603380ef195a4a3c0b14e6d8e023a5434487110e2e498c736870f174a3b8c6af8707211a17ac36c4d5f8e023a543448711174a1c5c88e911925723b8c2c48e430d0e357c6f28e9722223e2c922848522f2399460091b9217d3796382831106263792611c7050e0200a4010870f0dfa445c2fa8ef71f3a308c61d8feb1f1635cc78f8bd10e0e38cc0998c8724de32a47fd8e93200a4c32942d28504fe358a6afc53b0a7a3e2c8bc8e1c9bef455c37e523b8e0612147868f809d2b1c0474a847724763a546fb91630dfa3f246af8e9d0d3a2d54829922b0d49414e2e0870f00464b748294b559d2a2d5435691589abf1c046398d5f1dc63a545aa86ad16be1c448b191591a3a2fdc9178c871dc633bc91d8e930dfa00846ef87170e1e433c075904f0bf6340434e81af191a36f47f38ffe9d4b17ec0508f5d04fe358a5afcb5f0e01357e6af929f0d392d7e5b08b5f20ed2d5674a8b551d4a37dc3808ca119e23e6c2c48e430e2e11dc83d8fc91f5233a4383913722b2385462992811c052d567cd8b550bea1b425aacb551f37498c38b527584a64a2464f927496ab1c046fb8b55190e46c25aac70f2476390c38b8e9522c61bf40138df716aa49140758fc920f63ea467491371ffe1a7464685fb0da12d563808e9522c6433c7524df79c1e3a548b787011d4a2d843888df7174a2d543874df78e023a548b18ea516c22ddc23b8e0f22de456434e8df709563e6c2588c9f0b4e2e7c5f78bc89d2b3a543838ee323493a563818ee10dfa3a5493c906d25721c1293ccee10dfa383c9228fc901ee3a4c0a5923b0e2e390c29d92b9226e1b5c35f92789d2b1c0c0338e658e064ae47328caca4c30c24724523b9dc6162295ccee31c51345631c915ea1ff044473d52639dc61c04707870308ee1c04707870319de16247219263260a032c06990ff19ee31cc5b087111f92458c37e8d151d260c7481992b920f6347491d870724c2398409581271aa63a5268ad0ff0e0233dc6398b610e220b2c68a913b0e0a383c38191630dfa162472192631b7a3f9497092d90e0e407417682eb1c3630e40a18d531af21c3c59790cea03b162472187031c1a40746b39158a5b315742c4513b8aca1622930c707059e4ae497b923aa1ff383c38190ff0b12390c64f8e0f0e0633bc93192610e2244ec74e8fa92572321c78686fd1ba24b6438292e11d6239846e680a0a5b315942c452e180fe4b826e8cfe51ba144ee2c4913b0aba1c1a970cf5d1c36093c13f92e0a2774984388858924c644ec69c8d230aca4b62691cf5d0aca1c1269cc27f1a714b667078703193e1c042c48e4324c21c44674853722764b64188912d24c638346bc8d231ac60b3c81982f31c9e321c65f4d23993e1c0470787031a4637b437e870f1c363b7612c8edca5b344b438292631f1a4b646ff8e9305a2348c5a990251eba30d437e82f31c6232fe0508d35095544ee7f2827125b13bb67718eeca2b7456c3524e0f8e02383c38b8ee324c5383e7078ee30b1244ec2b4856b197e2c542db8d7f21b212c48e184ab173e35dc6e4904918e5470e65f8e0f22763b8c38b8b150b821c3c15b82b119161c4488e91c30b1215943828e67193e43348ec8cfb1e0e30e4050923d1eb92c567718b150b1132fe8e18e0f1dc6162465f8e672276438c35f927f0bea1c3c8ae8b158d3a1a7c67b86f1162a19328aec639249e433437e915719f549fe771927f0b821c3c92786fd1dee45743278d77235a41247468bc525bd49fe77185890c9649fc73751c39c1e3b8c2c4913b0bf62d24325927f238532fe7718589227632fc6bb8d190aba1c1a65fccbf1c1e3b8c2c4913b1a260c1c84591009a270b9c2b28704997f3b8c65f8d77219a344a65fcc8b0e223b8c2c48e432276159465f8d190e0a1c1c173855b0ab241cc86c9049095612c46399269173e3722689c7171dc6162489d8d1319ee46542ae87069a27322c3888ee30b1244ec689870f05620adc8ec8c771b79383e38b8ee31c1e16247218caaa3b344ec76d91570dfa03b48ec8f00a1a7414c96e847721a52e0663e870f0136025c04c8ddb1ada433c7b98b8b17022cd461c4d9d8bea36728b7c70122de143c83b871119de2ebc38b86af0d5a141c2868e93238e3df47b08d9d0e1e44747e286d324ba472481c927b04e20c4c97f4f7d975e1c04286850f22de1c5c6778f7d25523bdc37e927718fa41dc3888e931b7a471c35786ad0da61afc5fd870706260c4464b870524f604cc711902d19392fee9738eb1210646fa8e3d1c70e0245bc2878f7d20ee1c445568ea719de)) (q (ReplayFast.packedGroup 6 0x397c9228cef230231ca6adcbe317d634ac69087031dc61c2436f87011d76356c67d90931d8232ac98c92411d0a3ae298ccbe317d634ac69091a30e22458498c91b69d731c0c77187091956468c3888c5125121c3c88e8eb89b8b1c0c3808c5117c62fac16f8dc51a4234ac8db92411d0a3d7493586511ab6421c2e0870e9ab731445f180671ab549ae9208d2118a22f8c93591251ab73e9c6ad51b797c62fac6958d211d7631445f38d1b242e37ac8b085fb0bf2321c37e870f004646da6e2cdc51d2619143684dc597d62f8c5f392171b8a3a9475a86fc9b8b1c0c77187090dbe3aec8498ec119553a9674987031dc61c246438cad01de45e46288ea51aaa34d425553078ae24c1a930c2c924c13ad675d8d211bd533be643873119dd49d68d1871118a23aec60587070e2e1bec739818d223a1afc90052898bea170432850359dee39b295bcee3031a3e4a736cebb1f4942c6011924ba49633628d1d1a30e01468674291a09c8f1c0c169906c9f673bcc04a8fb29fef242c7fb50419226245448590411d5d468e34485bd0d393a9625583eb0da137462e090b8a5af4b5c8a1505789da3f8c91f4f099e1a3c22731cc1308e63f7a618c98522de260a6dacec1031e36d46be8b470e053b162e0869c962705945895033922624ca64fc7170e024a3c1a5904d08ee458c37e8c7318fa327c6b487111fca40cc3878ec50046019c8c250338e024a3c1a5904d0b821a728b9cc051c393f9638b8c9f0e0211dc7f2834b04ae17ec36890370da645cc8b7903319ee3f248b18fe90d4a456c77486fd1a7a30c425a8707187600ac80c8bcf18ca1af45908e62993f1c0413c8d0f0e221a247005033a2e63f9438b834b1ac53f9677187089fc745bc28c4cb5a53e1a726d0cc87164202727ebc70308ee3e047aa8fd6964b2cb45928da09c0f4b8412b80d51c0d3cc67988cb51fc6289270ac195188932e684c8cb92406449437e4ed79dae12aa721cc8700ce33be7d38e1ca1f344ac75750f3a1e6452438252498c9e1c0c30d92491f023a747db86af177e413a593c0a1164e43e26d7cee30e112d6e04e8b5b013d387e47a88f31a92387a7b7cb6122ce3e2260cc70f1eda30647b750bd9d823bac85e4cc78e0e48fc69e84df201a331a74ace9305a63d52956cfb723063ef2753c4ed1d4e4ab276aced50e054ae637e806903a23dca6eccfb71aee376271fc05700ee3ff280ac71706964052771c7171dc616249318e3f0e1e445c2fa86ed0da538fe77185891c7e15743834e3f8e0238fc95c870502663a54936c47924d93a563808e950e2e38fc95c870502661a24388911d1dc6498c6d78cef0b12390c343868319ee12c473d8c911af238547ae8e931fca32661388d4a9c7f3a54380871724c636bc77185891c861a1c341870308ee38fc7838e7b19321c1c8198fa91c2a4182819d033190e1c047718e950e2e498c6d78cef0b12390c64f86830d0e1c0c71f8705195611dc344871119ee3a4c82b81af1ba23a948d150338e023b8c74a87171b5e33bc2c48e430d061a1c3818e3f0e0a32ac23b8e7b0d121c4467b8f812066391c82b90b11af132663808ee31d2a1c5c9318daf0d061a1c3818477096232642c4855b1cda4adc7c08e9d18761abc81a85eb1a9939b63808e6d04a64a248624e6da45e1c0423b84b11d562e7c73685eb23e24a746cd8edf1b9139b638090350da635cc79385b71b9136be6d78e6d0e1d36be771871724c6162488b85f50dda1b4a736ce6d0e061c5c77192631b5e321c78686fd24ea3ad48d1d1a324913ad677185891d6a15743834eb59cda1c0c75a92451d2a1c0438b8dc5193e3b8c93180291b5e321c5c386890e2233dc2fd80a10b1206bc9428e931f5233a491791f118a23c3437e80eb01ea390c691827f1c9215941888c391c2a33ca6d7ceb5248a00a43808e6d0e063b8c6d78f811d3a1abc5cd85eb1c56353437e870701ea38a40348e8897371c0438b92631cda1c0c9228f810d5e3a746d78ee317362d3407a86fd1dee455c70e8d211ddd2e6e35d86d29d6b1c5c9318eb517363ad49398c870e023a5438b92630d121c4467b8d8317b62d363808e6d0e0637147718e950d121c4438b868319ee2d342688d0b18023d8490f4b4d8e0239b43818dc51dc63a5438b85891c861a2438886870d0633dc7c08e9d0d5e35343838e29195609fc68d8d63186e3d845a64eb5a4e6321c73687031d2a1c0438b8ee30d121c4467b85eb0be638ac37e80691d6a360c5f684d11f023a7471487071a9b13dc90b4e299cda1c0c6748ee31d2a1c5c2c48e4319ee14dc7148de51a9a37fc6bb90e11f6d2fb63808e951dc61c0c2f5868718022fb431c8e9d08e6389a75ad0331d6a13445f65273993e00a47718e6d0e061c046e28e950e2e498c2c48e430d121c4467b929924e63a4c91d86fd1b42408463481c124ea00ec6af85fb0bd62e1c05081af019648b46bd929d18a2366c77687071a46171c6468d6f04fe0b6c73486d7056a39245a286bf0aca0c448008e349abf3a4c368527380521c5c9318e8924e61b42744c7011b8a327c7718e950e2e1624344871119ee17ec5c380a1216306bc94252739dc63a54380871724c639b43818bdb1b8a16247218cab0d121c4467b8d83253200a468d86d31b161afc6bb92731a9a42c47444bdb8bd61aec3694e6d9cda) (ReplayFast.packedGroup 6 0x1c1c0c68d2117c637145f38c87219a3edc83f8dff028e11dc63252eba3461c44383818d0e2e32ac64685f50e1e07046288ea523ba17ec72e80cb01a634847718be317ce0c348be92eb190e433470d91731f6e31f483f8c091bfe3f3c3268147167e171c6328d6d248a076c0ea8b1b1f694bae38387171dc645f418680cb0e1e06346558ea51a42468c3888c5117c62fac0508f5d00fa09fc7fc8d2b0c9a171c6ed8d6d17164bac77d920318fa433c5989160a5d72cec7e78c39167e2e5a646c707031a1c5c6558d1aa2e745cc60051dda4ee3712601c7171b5e37146018c0b23ba3ad46468f0d0dfa49dc6018dc5180e3c3437e924b25d617ec68d52eb9806302c6e28707180e3c3437e924b1f1231f46438e17031a468c3888c5117d602847ae827f03a23dec7118b8916624bac8b0d0ef0b8e1932877cd6d172a43ba925cdc518a24904944924a991b37146018c0b23ba3ad46038c511f6e3e949208ef725121bf4925c70f1e0e492a75acb211d0a3eda8eec7070e2e06341a58c449b5f1c1c6d791dd17264ada8eecee30e1136be6d78b930e12498c38b4b9386921c5a6d7c7071b8a2f8c5f58daf17263c8492091dd1a42455c37e8eb52286170468d870f0bf60adc0118c8c9d2b49042fa8d1a9d6b3ad43838e950e2e0c446d78b931e4249046e291dd1a42455c37e8be317d634ac8d1871118a24b848b092411b8a34848ab86fd23461c445f18beb0e1e070412c9143249e171c15886a518721a3c3468c4b1876381c76e8c87219a31fa703d24122ae2c845c092329d6b1c1c74a87171b5e2e4c790924123ba0c3475a8be317d634ac6908d1b0c9a1b3434d86faa3bb36bc3838717031a32aa6d9d1630df93a566e291a30e221c5c6de8e9305a611dc74a8db30df93a566e291a30e2231441698e951ba60bfc64392e124ee028275ac7071b8a468c3888c511806302c60387171d6a0d248ee924122ae3edc37e8c871642381c9708edd22c21c3a75acee30e1137166e287169c8f41b47d38e46a1273e9c7364e479e423acc9208c87180137166e287031dc61c2438091a30e220d241698e470e0e3aec36f91811ed6424c76091831d6a33bc37e8d7100ea354c13f92af0e1d46063808d5b1aee41248c04d719b8a1c0c72387071dc61c241a4930524823ad437e80670e06391c3838ee30e1237141a4930524823ad437e87010dbe0b4c8d187111ae233ec9228f6b19de1a7486a85c7185230143878def04f246da602c7030e023b8c3848dc50692391c38386df260a49041698cfb1ed633bc6a94c298e061c0477187091b8a0d241698e470e0e4c149208eb50dfa1b7c67d8f6b19de35c407b8edb23461c4462882c9187230a46a9870e99df1c1c75d8cf7219235dc8d55055a0aa39b2723cdc50e060b4c771870906921c0472391dd1d661bf49208c871dee33bc6028c0099df1c0c3808ee30e1237141a482d31c8a3acc8ee924119dd39ae6bb82791cd5371677187091b8a1c1c0c692fd19561c5a97ec71717c62fac6958d2120621c3c6908be317d634ac81892fd1d4a49ac3818ee30e123714383818d02661c048d1871118a244747ae8d791722449c7598cad1d720b749228b2f248230e468d83110bf63a5c05092f700461bf477b8fc6a06317d42e08650a24f314497e8ea50e0637143838ee30e1206348d18711223a480477982f1224e321c0998f5d172235e44f889c3130a334449d90311d7e333c8a48861187a332c63692c1208224cc67189971e7a31644c88f391e4a39d4798899f1e463b0c96691511e9a2f8c5f58d2b1a422ab4576870114a63fc45f38a2d16ce3edc57b907f1b0a49d458c8b99166e1a3c8ed8ff518712d9e62892fd1d4a1c0c6e287071dc61c240c691a30e22447490082f1048604cc7ae8b9110c22ab493589c315da27c449d8701130a2fac5f18ff1206249045b38af719fa00a458c8b7f2053411c629910ea5fb3a945f18beb1a56348493587031dc61c246e28707031a1c0462892fd24823ae494480671de6015c036870f0dfa01fc1219213241e00a4352902909554bf669087031b8a1c1c38090cd1d663a4c97e526ba4d63a4c97e87031dc61c246e28707031a49ac74987171956314416f8d2117c62fac69586d10bea28b438789f11386261449d90311d7e333c38086870d0644ac8cf82dd243a24c475e899111fa40fc7528861187a410449692cb131a3cec76192cd19a2363c4ca8f3d18b23ce47928e751e622bdc57691a314a61c444cf8f491e82335c772864d1c4e49046259139204d3b963818ee313e237144e1898512761c1c9358e930e2e0b743808687243a40c475f8ccf0d0644ac47e8c5105be40fc384818d19563a944308c3d208224b4965898d133e3d247a08cd702663d746bc92011a422f8c5f58d2b0da217d4516870f0bf6467c4988ebd13223cec76192cd19a2363c4ca8f3d18b23ce47928e751e622bdc57691a314a61c44320869b1dca37fc59c8efb204e3edc8be8c8722f2306c64980a09d4b17e47428d1a9beb11e46fa5087a0fe37fa935c7031dc61c246e28707031a04cc38091a30e22391483692450dfa3bdc77187090e0e1c045f18be717d636fc6908d2b1ab6302c83f8fd10d0e3e2c78f93198d721a3c37d4dc59b8a1c5a6adc70319f6397c64387311f4e3e926e2cdc51ab54606380870319f6))) (q (q (ReplayFast.packedGroup 6 0x41e47628ff30e0d3b1638b8c9f0e063b8c384834705a6413467e907901aa3c843828ec5221a1a92762cec5209631ca83cc717193e1c0c16990d897bb1a945ee869c9ca71c0c1698e531a0d47968ee8704996b375c3794c9f8e2e327c93187091d260d1c8268cb4993f1c5c64f92630e11327e06a8c9f04ae43148d84fe584ae3f92938c2571fcb17ec3688fe50e063b8c38483411d26413493891e50e0a1d446dc9079260a390438392191a5242ec9558cb71dc2343c60f86ab0dfa47146da924d1d76405c03382491a1a45aa65bc3411d2641349558d0f196d47961a08ee31c2a1c227e7c6870d392cae9459304a56717e436d4e8d9dee1a1c7464fc39dee3f0a750d1491d421c12601c62f0c723e2468a8c0318164aca83fcee30e120d241698dbca1bf437c31786410c72171c38385f30bd617e42fa85fb174a00a488e8ee30e123e248668d1520fe028495d8c5118162cac09d8c351dd62d948638d6d1ffe070418886fd1f9e47946f14fc39ae611d469e8e251f854a4e9498f151881465e5b091969ec730dc6958f62a13b48bc6bd91f1260139a677b908c9fc711dc7f14ba596c22e94388509b9d260b4c36c5235861648f491a83309a2b34548f84d53a10a38946a94c758e2231d484d8e69007242728c6ce932319442e8858306a3bb1c04601cc0323ba035474a871697c72f8c5f38beb242e366c64392989d2b3a548eed1dd1d7637146288d211d6a40d437e90b10e1e1c5c6e291dd1a4240d437e8ebb1d6a468c3888c510bea361c8b780670da24b8493b80a4a06b3c3481a4d87980647746e28c5117c62fac6c386df188a3a946908d2b1d2a39b45c992890e1e4c1c7838cd90bf6093481b91c9217a2f1a66cd1dd1b8a31446d08cd921253a565f18beb1a56348460191dd1d76468c3888be72482480c74a92171bd6193c8db8c7d0e1e321c37e85fb04fe07447fc8023230a3a048b04e6d97c62fac6c38c451a56477436f8c031dc639b49258fd9217a3e3a925cbe317d634ac69085fb1a363a946e28f0d24961bf2736cc451d4a37148d1871118a22f8c5f58e6d190e3c346d08caf0dfa008c7ae870f04fe07442fa90f51ef539b669091dd1b8a31447368ef70dfa49dc72e4c4598060d2c6228dc51fca2f8c6c38beb1806035469591dd0dbe3aec0c68ec119ba3ef427a8ee7218a3f626c3cc03068606546228d87180e3bdc37e802118fa4b9460181950686371423b91dd1d76468c3888c5117c62f9c5f58d211d6a4164632921719d249048f68e3d0232388c87850599b8a477475d8d211d6a361c6038ef70dfa008463e8c03032a11dc8d1871118a2321c82c918901423a4c7ae8fa91c22388c0868ca4a0b3361c67885fb1a35361e6018dc508ee477475d91a30e2231446908d9b1d6a39b49018c871e1a1bf493b8da11c7a2da46c38d5925c21c3c36990591842445a603cc03032a0d0c6228dc523ba3aec6908eb51dee1bf463e92e51806065423b91a30e22314493b8c0718a61ab47d484b11c2233a481d8e0520c2339416492e11eba01f403d81051cba1b4413f81d12572034c2fa92370e1d301e6e28ef70dfa49dc8ee8ebb1a423ad463e92e5180606541a1847723461c446288be317ce2fac603921725e649048f68ce91c7a397487885fb04fe01a40e8824f2572361c97392831bfa384c8308b1f16862c745a08eac980f371477b86fd24ee477475d8d211d6a31f49728c03032a11dc6438c0719d2140c6729189096238445c48c5720c133969728c03032a468c3888c510bf6339470292e10da1301e6788c871b8a3bdc37e927723ba3aec6908eb517c62fac7d48e93231217ec82752e5980606541a18dc508ee47748d1871123324b9491f8e931b7e3114603921522622ddc6788d2123ba37148e686fd08ee48fc64391991d262df493b91890bf6193c30b86131d1e12c290acc2d2429301e8ee8dc5239a1bf423b923f190e466474984ed16fa3aec8d1871118a249bc8c485fb180e366c6c392e122ca4162603ccf1180d46268d1871118a202847ae827f2311301e69085fb0c92193c60390c9198e414c8b24c039dc61c228eed1dd1dc61c228eecdc523ba1bf42428ef718061a1c6394c0398061c1c0c68dc523ba1bf47868ef722e61c5c9208ee318be2f8c5f58cab1a564c6469092890e1e3c1c5f38fa520fe3a942428c511b5e2d6c784814721823f426d7c707031a1c5c6558dc523ba1bf47868ef71a422f8c5f58d2b25121c3c7d284851b5e31442fd824d1ab205146c28f8b0da61ae478f51dd9b8a47747868ef722e61c1c38b818d17c62fac6558ea51a56348492551dd8e0e1c5c0c68cab1a423a948ee861524954776383818d0e2e32ac7528d2123ba3b8c6e291a30e2231445f18beb191a17ec2fa8e5d0e1e034c0e092eb1a5619342e38ddb1ada2e2c604831117ea321c0348e1b01123edc5b18b3718723ffc62984771b8230ac7064b378e0e06340a18d85166e05da5fac7070622468c38881c118a22f8c5f380a11eba09fc7fc8bf518720c5c18e81431f2639a46f78b17168a31f47568f89167e430a604c707031a1c5c6558c8d0bea17ec8d187110e1e07048ee8d2117c62fac695864d0b8e376c6b68b8b18a23a9472e80cb181202847ae807d04fe3fe459d8efb240631f48678b3121dd2cee3838b3b1f9e30e40928b969813) (ReplayFast.packedGroup 6 0x46ac67b869c99db128c24d871a9a0b1c3c15b81bf1a0a2d8c676524d8e2e459c38882cb059235dc69091b9249a498c3848dbf0e0e39dc67484ed0e0a06541738e209cef459c3888cf724c235dc69091b9249a39dc68e8e009cef11dc63252619aee34848dc91670e22493438b92630e120cfc16991ab1a32498473b8cf705961c1c8cd870f0e2e45146278c371af613dc7f1519b99ee377a8a2cef305a60cfc12c911d186a451418382e31872466c6d95145856230e4700919b1f4d493638b92630e120cfc38182d3235634649308e7719ee0b2c383924d186e313c8a282591de63b6c8ef514599ee1c3c2e0869ca49b36e49208be91892493473486fd1bbe1c3c38b870305a60cfc6dc92411c86489c76d8c35228a39fa811cc9f1b72490438b82d3067e408c7b491970e220c241858e0f0e12067c730911d1dbe1c141738f5d060e365470282b70562417276fc717193e36e492082d3067e408c7b4830d0e0e465c388911d1c1e1c2486c819f1cc2433476f83090616385c6a78fb11b9e0b9c7ae8307057a0adc15884b11872128409a81769f631c1c34e8649213243226e7c7071b72490438b82d3219a353c6e790d90b8a3ec42b6856f0e363a3c25a84b106de3e348294fb18e0e35f47d8901320ce46f425a8b9d1f5d408e38b8e0f0e120b4c19f8db92482327c7c9917d20463b043838705232e1c4483f8e17066e3b7c86690d904b2353c1838dcf1afa0af4809909909562f045d986489f1b1c5c169833f1b72490464f8cf71f1a46ac8ca830b06121c1c84586890e1e1c4415e8f5104fe096418386bf05c60b9478e8c39186a2f8c0a08c491a0e47c48b786daa60b322c38852f598fa1bf492292771ee136e66dc92f50e2e383c384834926094bd66dc92f50e02322c3888f0b1f2243f43834f919c1e1c2438b907f069205ec0d881191a0d43f66dc8e0f0e123b0497a870119161c4478590fd0e2e0d2483f817f05a61c0438b8f9102324b4c7d884c109724a9437e8e8d228d43f66dc870119161c4470b8cc9a0fe1c5a97ac7011e1636e47078709193e1c5c1a482d31f1e3b047b48e1725ea33ec6648f6b02f61c1c6be8fb12026426425b84b921fa42ec2558e2509622e7c6398dc917fe40f287ec7011b72383c384871706920b4c7b48e1725ea3e3c7858cfb02f61c1c7608f6b1f62130425c90fd0dfa35f4664913902ca427c80486ab0d0e31e43878023211143f66dc87010e2e0b4c66490fd09554bd63808db91c1e1c2438b834905a63e447b48e171f1e3c2c64392f51a0e394c92286fd1bea3bdc7b392a719ea1c1c79083131d0e3bac3828ef30d1a2f8431092c7262a091485a92511a1a0dd4907870f0d0e2d947e48ef91756401c6b64cf599ea4602953c7011b72383c38487171e160d241698f8f1ed24bd472986fd1dee341c9228e171d824a9c3838fb11d1a30b425c91479f86402489c90baa54f36e470787090e021c5c785834905a63e3c7b492f51ca61bf40368df51c2e3b0479083131d0e1c14779868d258e09149534f679ad21c4297acf6b25e93da66de8c8b0e214bd63848ec10e021c5c70b817b0e0e3ec426084b900ce1bf474690b5201244e43824f0b8e023c2c6dc8e0f0e124bd48b787171f1e0b4c23b8c8b09621c4483f8e171ed243147b385190e1e351461285c7228e1c1c5958eeb0c5e1b6a8a3d16f0e2e1c4488e90c50a321c247c78ec120ae13dc38291dd227247c48a38fed0dfa389403381c121aa2dcc74c4f699b7245bc70787090e2e3c2c645871120fe385c97a847709623e3c76085fb16921b6c6128b2b1ed13c2e6dc8e0f0e124bd48b787171f1e3b0416987011e1617ec12c8b490e1e3f3c88b8ddf0d064af4610900b16561b6a610d16f18421b6a785c7011e162c4c3828db70e0e13b47f14db796261c1478587010e1245bc7c78ec11b6e2cac95986fd090a3bdc8b18e8d0a3230b495e9140a56745bc9598d0896271c2438b8f8f1d823c8489c8707228e1bf488880211625451e38084851dee458c7468f8b185a4af48a35053a0a61bf26dcc7030e0236e483c84771f0141e638187011b7248ec37e8ee30e124bd483c87071656321c93b8b870db536e677187090e061c5c97a90790e0e3e3c7608db91e422cac74986ad0d5e3a7491785090a0634ac7d686f31dd63ba495e8fc89d3b1c0c35786ad1d263b8c384871725ea41e43838f8f1d823c843828db90e0211dc74e8d9109de349c6958c3b1dd64af467e52f586921c5a83cd0790e061c0497a8fd91dc61c2423b8ca1247e3a7436586af0e0a13dc8ee8cb51f2e13dc38084771dc61c2469591091bae1a0c6d090ff194d368637985351ec532d676081951a5632d283cc70320f21c047868da124ee1bf283ccc9f0bf61c0c3808477169241e47c086db23323bfc79387051e2a47743288bfd1af541e683c8b490e021c0c23b8c9f0bf61b2c35686af22da48bc89a8bf30e1e1c047698c9b19e23e2c6b98c73097e306491484a906e62f5c7cf516d8bf61c0c91f8e9d0e0a13dc8ee8c3722da3c5430d8650a2db17ec85c50799692327c2fd90790e021c0c23b84ab09622e7c248848f22da478c7318705245e3adc8988b771a3a47749238c36a0f31c0c38084770962309634e869f184a389264fc7011dc61c2464f929f1f9d327e38b8c9f0e060d1c169904d19fa)) (q (ReplayFast.packedGroup 6 0x3cae86d8f2aa46b426c91a4c4d85be31327fdd2630e0e04cc0c68ffa9b73490470e4edba3ba47c265eccbd16e93ade7138dd508e6369627d8c64a527327c949508d9d1a3f0a85bd0b71e2a4232820cccb20813fb677189f0a4c73b8c38451439b2e44cc7a150839aee09e48418dca9bef477430a86df260e1c12971c5fb0c724b8c6fb4dd59baa47c42f98d2122853f966478fe50e014ac607787011ceb39a437e4f339e6639d2819cb6f258226547968f39133e26447488ebd11fa40ca7ebcf071fad493e92792b0993f1c5c64f92630e123fb46438da505a63adc6c692451db633ec6dc92412356422c3878e5b0e020d248cb871120463bdc806913116ee1bf489f8d43212e44f476e825922061c149708167247a442a84bcc9f1b7249048ee8ea50e0a3b74881d1031e31408e75b91ab1fda1c0464f8db924823e2481186fd212e346c6058e8d17a1408e64f91ab1b72490483485c51f121c048cb87110e2e498c3848fed190e36941698eb71b1a4914845870f1cb60d2489f8c731f1636f48118cf720921a6c5d68d3916d6300c68d864f227a188476e8f1921cd3ade64f8db9248246ac845870f1cb636947f68c870e021c5c75b8b211e1a48bc2858505232e1bf482791430e22489c0118edd23e2171496b8c5123ba49543828eab096215e42bb8b9f1b9241d47c44da5a3563fb43808c9f1b7249043818eb71e1a48bc37e904f1a561b3c2fa91f10c9a1c3c8ee80230e0a11dc7d48e5b0b8a4b5c6d28eab09622e7c28e851b20ea310c6e48f88a3573fb464f8db9248235dc6908d1d23561c0c7868d7b245e1bf42f58bf30e2e327c9318709069236e49208dd116921c3c92782fd209238028d5cfed1a3a34846bb8c870e2e498c384834905a646ac67b92dd1af645bc2f58e08a5bb36349228c729fdb1c5c7f6870305a64b749228d8d22aa36e492090cd0e01455638b92630e123fb438182d325ba1c041a48d7720923bf296ec7171fda1c0c169870124c61c241a492dd0d0e45549828cfb1ca61bf477b8c011aee459c93091ad2356364c38882c91cee49947168bdd20de3f1c315806d220a3bac89686bd0dee1b6c83e8579183a2eac7cc52658e2e498c384870305a6397c1a492651e3a3bcc1748245060d300638b8fed260a394c37e87011dee36e49208c00a60b1c049828fed22aa1c0c38b8dc7062233226e3cc9f1b7249047f692dd22aa371c845870f0e06314c38b82d324c61c241a4902b0e0604ec7784dc78e0604ec380868718a61c5c16992630e120d246bb91672356364c38882c91bbe3bc438751558e024b7434387171fda1c0c16992630e120d246dc92410e0e41dc38891551aee46e493091ad1a22371c16491ff23023e1c918870ea3ff47fc84f4f878e221c04383868718a61c5c16992630e120d247b58f870ae23f3c86a87051d1a171c8a986fd03822dca7c3c707213e35f28aac7011b72490438390770e223fb43818fb7213245547c34ef198721c5c38182d324c61c241a48ef11de604f488e8c349de71c5c38182d31de633ea8aace1719914b7638b8fed0e060b4c64f92630e120d246dc924125ba385c8d692bd22aa16f46648710a5bb327c38b92630e120d243808fed0e064b746dc92411f6e2f443248f871c8e1c1491c85c725221c44845870f05a6096488e8cb10d4a1a0c824907f04e20c448828ef11a0a30e4692813b096203a472f4cb18e1e1c0c380868f0d1a1a6c8688fc9254a2e946584f87993e36e492086490b8a193c30d862121161c3c72d87011f6e3fb438187170e0e3e1c6f48e690dfa394c7b58ba51781391e38087171fda1c0c16992630e120d247234bd1993e36e4920908b0e1e1c5c38182d30e02498c38483490bf61b342f585f319164264388870720fe408c88e8311062644147788bd10d063b640cf91b51c8a04cc8368f1d1be644b28dacc9f1b7249043828d25236a3f7276cc7091f264adc7608bbb1db12f463878ef10d4a1a746eb85c71896341461c52dd9fda1c0c38b92630e120d246bb8dc705a6412496e83131b722f447598fc91f661a746bf915aa5bb1c1c67e8ff297a31c047f6870324c21c1435e912f0d1e1a346eb91670e221c5c931870906921c047f6870305a635dc8248fc91bbe1a748688bd10e1e171c5a492a5174a4b7493e4fed8e0211dc6dc92410e2e498c38483490e023fb48ab910724761bf47ec90770e22374c7c08c651a2246b4365924d09ee13ec3838dd7231a44ba926c717193e498c38483490e0235dc82491ad1b7249046e88dd50e1e008c92690d3225d48ee91d8ef7090a4aa2883d1571fda1c0464f8db9248230047ec924908e613448834feda2de327c6dc924122ae1b6c7f68d450dd62d243254d459fda2d2434f4feda2de455c36d86bf0e2e0b4c38092630e120d241838fed08ee14627f6d16f193e455c36d86bb0d7e48e47f6871705a636e49208d1b0e0241dc38892630e120d246748d451aee46e46888dc7186e35341658bbf0e0e387464e8ef71c862e3493386fc9a8b1c0464f8db92482193c32486eb1afe351471286a4a2af1c046dc9241193e41dc38887170bf61b3c2fc85f50be61c3c73b91571f6e300437e8c7d0382008c71090cd223a3dcc97a8edd165214645df9143252e47c2710c7010d9e11dc7c04e778c7235dc36787010e2e498c38483491942) (ReplayFast.packedGroup 6 0x4ade93191d50f121c3c01486390bd619042f985fb0b8e322c38892b7023204846ed8fb925c6493c0df81bd0e0647d437e8ba508f2496c0d4819f223243ac7498e571b7a397c188831302762d5c61c525b8bf6496c6808b65190e30d47db927d18a22ef295bcee323aa1e24317870f19161c4431c85eb0c8217cc95b8bbb1f2a437c38291dd1faa488c88cc70523ba446488e81332222379437e908121563eda7eac7051d2631ac7228fd50e0604340a480891af1437e8ea864119161c442f590eb1d2631ac38192a50dfa39a48ea87890e1e2e9460191d50f121c3c34d90de9777498c76081a3031a3bac6808c871f6e2eec6d452b79dc6498c7c992b71dd61c146cf90eaa3ab47546ea8f150ca21a7c37593029bab47548d39302a3ab17d438785fb1ebe303c8ea870318d637549208fd6a3ab498c8d58fed1ebe303c34f868f23aa17ac2f991cf1d7e30448cf92c3199a24c457b88fd1896322c52987110bf217d43878861223244747508c3d1d5e2454671892d132e38fc382899d21d63cb47498c3118d63cdc9528dbf13221bf488f8f23211a365c79989c319be3cc4967898d197938fe93185f50e1e322c38885f9223a2e947af846f0d3e1a4c3478695005217ac2fd91dd031a04cc71f91f122221bf484690ab06a63e147cc836f09520dd48388e97062636e49094e979ebe11bc64585f51d2e12f47d184fb18e243ac38291dd22d2488c93185f50e1e1c140c68f5f08de1a7c3478c8b0e221a74343813322322e9488e8de521ad45a634f869d199e469c78a9168a34f469c34f4bd397762f4a5decbbd23e1328e65187029ac3498c38b83431ac1327e64f86d6a607327c3694ccf993e1b6262ccc9f0da14b8e32092e2980719046014b819dee2e02832ce8d20c942068ee90809f873f0c3804ed5a11a1c0268ac6411a2934ee69d8702989b09fc6264e8d9d1a1c02753cea71da9433e77b90ce9e6f3fb479b8c589e7b3fb479e8c589e5f3fb47978c5899773fb465d8c58998b33146674ebf9d7e333a799cfed1e654c267f69308a58b3fb496252cf9fda4b3a5b0cc9f0da1395e7498c6b1b193fce2e08f5e9d373a6c9314d3b88ee34ea635cc6b0e0148167f6920498d731ac7f98df70d5e45bc64f84771cae2d849814ff388ee498c8b78c6b1cae3fcc8b192a10e2e0d0c3578c9f1d261a243888be71d7630dc9128fdf1a16389427a91f31a3a40348648e172106368a75dd26317ce458c9508c6b0e2e1ab464f91dd1d761c1427690571cc64ad467c8d3d1fbe3f947df8d1d1aa12f9e7f98683254231ac356916f16c22f9c8ee8ebb0e0a13b482b8f57190e49bc5b4929d0dbe432272bd22f1cad2d862f591f11af6395a7f9cc6b0d5a33f47f951638e2e31ac3568c9f19ee31cc7f98fc922c62d8462a869d1fd21bf438886c922b60b249438c9f1d9217d431c86411f6e1c3c64390cea543498c7498477254236fc67b871116c231ca635d2631d261c1c23b8c6b254236fc67b871116c231ca635cc6b1a3611dc35786ad193e45bc80c8e511bae369464b870523ba4c0461b4c97993e325a728c4770d5e1ab48b78e510e22367c7138da51ec634ac7394da5a45e3692713ce2719e218d43159248a03331ac68d870708ee327c8b78e93203241347e491c124c6327c5e78f0918ca1bf459092771aaa1c1435e86d298d7346c38386c908ee1c5c35786ad22de3a4c64587111b7a367c1888c6b23161a7a635d2630bea1c3c2f585fb1bae31ac625922f1af634ac8ee86f70e0a30ac7ff8c8f23064b8c6ea4d1b88ee1c5c356916f1a3617ec78392410c82389c34f90c518d7319463584fb1db61c12783d2630e2e0d2c68d85eb0bea1c3c78385fb08ee1ab48b791a90dfa37746eb868f1baa1a6c9278fc91c9a3dc45e78c649bab37549178eb69bbb498c38b8d1b0bea1c3c645871122de17ac8d486fd03823c1c36485fb08ee1abc3568ddd0d3e4c446ed862f18063bd43798c7d06363b047b88c651bb233a48434f718bea1c3c64587110dfa07042f58c871af63dc48ee811d18561c12678d3191c4a1a92731cc9f0d861b4a685c68322de38946858e6319e247ca67ccd1b19f2467475886af0d5a3a4c23b92f3230e48bc8268fbd1a5619427decee325e633c464f92411f7a1b4c1868c5f23c21c1268dd26306921c0468d8dab08ee4bcc84e8c9723c9461e9798cf118e53ef631a92f318e648bc34d8f631ce739cc8f24daba4c60d2c3808d1b24823c547428f610d5e1ab42808dab1f7a461c2e0870f17463bd28c3c651230e389a5d1c7011f7a2d843888ef70dfa33a418d82711746389427790b10e09346e931834b1ec245bc6ce870f1a3614046d590971aee492268dd26306960d24380916f08ee346c84e8c64a12f1c04356916f0a0614047de8ef51d6d36ae9318f610d5a14046748cf706322e8e9318ff31f922e8c3838bcf1bae36ac61d4fbd8e023e2c6398bcf1c4944f6931913d0e2e3ef47608fbf1e2a490464f870300ce44947b58f8b1956425c6788b47255a33ec377870125260c8c19086511dea1c3a89ecbff1f15425e5a386d4a447327c381909d236143ae64f90ea9f4f498c78a9241224a3e9c65c4e37993e38dc3559222a63703dc98d4d4381da04d495d513f8962436438050238af21bda8cbc8f519da23ca6f8c71104f237c28d5cc9f15d9)))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c62e8fc11e4247544ca886112163cf47ea8705133e376c09991491e5a32ac8478cc526122ab45b78f3112623af44c88f2318c235ec66786bf240235ac8598c3d1f3931867908fd50e0a376c6558aad10c245246628fc10266423c4cf91d512163174380871121b624ec74990d91d6641b46438af71632429c3878a2d18b631846a492bf25164c0a853c6fd1dee429c7f94c319862473c8758704a39f17e443085f30bd6473c38b85f50e1e1c046458711223a3a8461e8ebf23aa24ec63191151fee3d0466b8ccb12162dbc4988ebd122624b496589931a664b3c6c78ccd132e3cf479c93091e62436c8ee8ddb23e232ac6248aad1e9a35ee57b8b1898c730c42f5870121b2318c875870523ba47c46bd8519177e13ec7af86390c823eda631cc3118c63acc875870498c730c438b806718c643ac3824c638e02322c49d85f30bd6473c8ea890b0bf221842fa870f0e224474750898521b647746ed91f11956318c5568f4315ee2c62618c5f30bd6473c2fc886121b624ec7498c3122de486c3828e4523ba45246ed906d121647c438b8c6319562ab47a18c2ca43717e4749916f186217cc2f591cf10c2436c49d921b23ba45246ed906d23e2318c38b91d51956242c5568f431859486e49d8d8f199a30c44ca8f3d0be617ac8e78ebf243624c475e89911e724c24798916f1d2617e42fa870f10c2267479192cf1d1a1bf403392a50046242c6418e911e82335c749916f00ce363407b870f1cbe1c045168c8b0e22294c71d8c2d95ee2c62746c7011d2643643808ef70e2e3a3461691d521692f4e2f985eb0e0a1af45e98deb0ded3fb66628c3d208224b47f692cb1e9e26347a38d991e823d12847c2df00da33ea87bd0b321ee423a945c6bf251632649004deb8c6218a46f54f4da2a23d345118f2b1ea5428e8ee8ec11bb6428c5f490a49f8345bc62c4c5d98623162895ccc51226410447e8c3d11ea23cc43c8877236633b2945c6bf25160c4c9004c7b99a232ec7978c7b1385416e383890b20b644ac7fb8eaf18b931ee8a78ebf1e7240cc4ca893d191231ea748cebf1d2223f4489892d259626347a48fc11e0a267274dce9b1f713e767fb9204a3971c3c2e087011dc20dec7468fc323963bdc7ce8cf71eda41542d18591216d2c9677b90b6a3df1bf461a91ef1649446e962918f19ae3caa899cb6f2266446a790cf2118d647d2790c5f91e42468438391d526063c448d786fd20da1af438251afa35e1c02790cf210e013a166338f42a343468438785fd1d0a1c0c6358c589d0b3a1483b91a10e1e3d546fa91f50e02367475891f90dfa4a948d0870f07021c047aa90d9095541de63591f4a27344e485d51a1a3421bf483b92b71bee3a146f38f551bea1c0477b91f91cd248cc8dc8be91a96385c8328f62a0ef3a148d086fd1bce3d546fa870120ee4b448fc51a1a3421c0459087031eaa43647aa8df5233a35a48268c7d1be146766fa8b2123ea46742fc93031eaa358c3808e8517ca414432786490b8a38dc5fe84b10d0e1a0c6138d2518761c148368bc29c6f3d5459092a497fb1c047e485f926062ff42558e3706e230dc30b91bc9ac735dc6b151a1a3421c440e08f690bf23a147528b210e063d546fa870116c239c47b0914316ea469c38291f70b8e41b46ec8b471d9646e4355864f0dde311a590c70116423e4c6a052d19a221c42826c701209a31ca7aace930e023d542fc8f109e8b3d1466b92d0a3eb17e462c52339aee48ca6facdf51e421c026faccf71bea1a942fc86ed260537d66fa8cf71dc21bf461f91f50e0a32b43528b751f26375c2fc914320da316437186ab168e3b2c6be4f6b9ed615048c04e1da30614e470e4fb99d8246047b5817d1af947d68fa8df50e0233dc7dc87111dc21bf473882c9195a019c86c8d4f1d4e31cc7e492a50982325476b870f07d207045c08ec120352e067c78b810b8e1a728facdf50e0233dc77086fd23ea3f24260925b1eee488492f852707e64c0a92dcdf519ee47d46568ee10dfa3a9c0338d8ca3eb1c0465690d89f731c0465690d91ad12dd62f786bb260537d66fa8f210e0137d638087071f2647546568df50dfa41b438286bd22853e4e8b785f918b132b62fc8e9318b12c965928caca4c709fc8244e5f827603b472f51438bf24c0a7f6cfed228532e665c92629c2b385493151a1a342498a945d28b24c536766ce92629907320c9315015a02a498a771cee31f2532ae65592629ce339c49314f439fda3d0a946cee3251946ae8d58b749d8f3b8c7634c5b9fda316a89ccee3227131867f68c6099af3fb466b4c5d9fda317258cd1ab16314a7e94f9262a247448c9315183a306498a901d20324c53d867b09262992332449314ec19d82498a7a2cfed1e893bae77592629b7f36fc9314dc39b86498a64ecc9d24c544660c79262a5c703549314ddb831a498a8bec19524c54ade1a192629f1f3b8c7c74f698696498a6a0c70318d63282790c70318d63d528ead26323aa0d2c65592631dc6035479087050e02350408c90eb1d2631ac72f817b1ed135067718d40a3ab47543804fd58d7a4c0a8ead1d518b2391435e93029c8b498c7718c6b1d261c140c68e451faa046494651d59dc6498c8ea87890e1e18e42f586410be64adc0c7917d061a0d0c2de87111bb6048487592e322321c0a6edce931b79) (ReplayFast.packedGroup 6 0x490e3808f5f0c721904866862f0b8e322c38885f50e1e44742fd91151e4230c49218c331bae38947688c3b18e61bf46298c7d219e070401180ed1ade02847b990ef16ca2ca48744dd78d721a3c37952438e02490c7e48dd71b1e38927d3c53f0a8e1b749218c3b1bae363e35c86f299133c8443090db186224ec38087071382453c64486df0f0e2bdc58c8d8f0bd617d42f98e751f4e47c438790f3164a2ab48548f5f0c7234546e591bf174a26145db890b1d0942a638384b92151363e618870715ee2c6449d87011912363c666914f1d7e1b744e08c8b14a61c44790886121b631747e08fd5132a1c144cf8f3d1e5a45249848c3d1e62332c820913312663384821899119ae34cc9678a2722a2303c6098c4b187e3b5467b86fd00ce4c6c8d5869f0dc6426c80a92a5155a416a8a8c9c11faa267c49d87010e0e32246c78c5d132a3cb4984914f1e4221843829149187a3afc6659133208224cc67089911a664b3c8a8904319ae333479e8f311f822bdc58c8c8b0e22436c7f98f5f0e1e4a7c88e8aad1e9a3fb4876920921361ae476a511598621c0486c846f222a1c1c36f8f5f1dfa3dbc26886b91a2a426a88ac70121b23a4c936813321d61c12618c7170e0230c46448707222a42cc7758caaa22b1c046188c890e0e475488a900f155a4b0461889230e02249425e8fd50d7a131c7af85b70b8a18bc8118f18a5831c046188c890e0e47544858f2110c2322c3888923124a12f44e184c712761c144cf91dd026645246628b6f2582333465d8ff31ebe1c3c51685b70b8a4474895893319c6265c79693091e62479c62990471bae1ae467e9253263244bc267861b0c5e362c66751e799121c1c8ea890b1e4221843829149198a2dbc4998ce31bb6267c6458a530e22436c4e18923124a46448f392f71c3e43dc5c8902f1fb63d745128d6b146e30f45248eaf1e96351c67389931e464b3c5108a33148a3cfc6618aaf19b635ea88ac701186232243838c8b124624944e191e712763a4c38b911505be0b748758f2123aa334497b8705133e21844858ddb0266452470f8cbb19a632ac5c88cc511fa2ab47ae9033122635ac984893319c630f479889911d5e3c8c6a38ce7131a3d2488d8d7a986330c4383914f1d7e270449d8d8f199a1c0486d8bd319161c5c3888f211faa31747e088610e0a267c4ca914919763cb461e930919964104798913312663384821899119ae3c8c967913d18261ae48428f5f21361c3c94f8af721da44745568f4d163144f689e89c117a63f544cf8c5d0e0e453c75f87050e2e3c844309149187a332c8999041126633844c88f23259e24ec380904319ae3f046458a530e223b5437e80671a864c6c6a98c0f182a30fc25c8cf715ee46ac34f9175202a32ac84d90a30dd646e432951758c9645d485c51aba53e17048d54d538e02322c52987111aa63d7c3878a2d253e38ec6bd513d93822f4c7ea899f18ba1c1c8a78ebf0e0a1c5c7908861229230f46659133208224cc67089911e464b3c49d87012086335c7e08c8b14a61c4457b92531daa1bf40338d4326363dbc89e84b91aa63d7c94f91aa9edf1c0477e846f1c49494e3808c13263218d47af4bd397a634848f886290c721c1c38085eb0be61a747af93190d0e13fc9294bd38e0217e4383909917a6390c2fd85f50e1e17ac73486fd004602847b78711038239d42f991bf1f1231f45bb9131219e2e9438b924501da03dc6fb8e5b189a47c48818bb90e0a3ec47ae85c704e243ba5e9c70124823e9c89291dd0dfa1c142b88bd29ceb17e42fa870f0bd619149718f651ce930c6618914f1d7e1c0449d87171e424754430890b16de24c475e8f9d1e723f5462e8fc10e0a267c819899118f645247918c3d1e663fdc79892bb0c363f7c78a862b1cd21bf48368e9322d13f7e95d893b0e021c5c8ea890b229e3afc62e90331e663c844308fd50e0a452461e8fc10266423c9368ddb133e3e745568c8b1fbe4334759909b0d7e1bac9008d7b0d4a446c343868321f13f7e7e087010c6a1a7c8b4868f1d263f7c5ff8d5aa57724ec380871723aa242c8a78ebf18ba40cc7998f211f823f543828133211e45246ed899f1f3a2184645871126323b5437e8067263641b495d8e9321361afc9008e05193a09c4949864f206219449208dc30e1e4a341908b411d9e00ec63a52938dfa30f455687111e2a2bdc3258b192526171c88d870f1d5e33540e08e1f1982003c5ca4f399f3a2ab449d8d8f1862453c75f87010e2e47544858b6f12623af44cb8f2110c237dc6458711199a17ec2f585f50be642647d38b250e1e43cc72186fd0382447461e802319960284489892d2596264c79c8f3720d24c1c382899f0266350c7ae8f23257609c41898f3301ee3cc465c863915ee38b458c8f5f1a96304488a8eaf1fee446a65cc5f50bf632e463e9160a0d324ec6c78c31229e3afc380871723aa242c5b789311d7a265c6668f2110c237dc2f990f3187a332c489892d2596264c79c8f371f4e426472185fb0bea1c3c2f58b250dfa008c0508c8b0e2244748f88f9d155a187c317862920d22fe46e58b772262433c5db8985248a319c7fb8d33220633547998705133e3cc47ae911b1af53e7638b90b319563bae3198eeaa1673f543828ddb19561c5a618c9c31276363c666870121b630c4645871114a6)) (q (ReplayFast.packedGroup 5 0x322c38893030e0a04cc8919119061a37fc93692b7253609c45b88e4b0d4a3f247fd92db23222de435f9234a6071af49814c498e2e322c388911d0e0e303c95b91f11892426c67b876505963fec8758e931a313fee3528c0f0e2e1c1c1869119256e1c1494d81331ff649b46ff8fc916e24bdc17792daa13747c462485fb0e2e322c388911d181e4adc38391191b86475484d8d7704e24a6c61a8c0322be322c38887171e423bdc37e90cd0046070486780a124422d946b78c24a13735846074b85970a426a70ad0cf1b1a1c3c2fa8fc09d8f1c5c7908c0f1d8e1c1c95b8e150e0a32ac76092e31cea1bf40338f650e1e4a7c38092711a1241ac6f0925f248a1a0c8898c2e9ceb39d438b8c0f1d8e1c1c95b8e150e0a4a7c62c93030d3a305c3618fc29ceb303c76387071cea1c02607c717181e2bdc58c4c0f981e490c7ea899f18ba334449d8c8923aa242c79088610e0a452466290331e5e2dbc7af8c3d208224cc67189911e463ccc7578f311fe5303e60792431faa1c1464487011916445461888f511e630340838e2520521a9437386e31f4e333c4e18c609fe7490c7ea899f18ba32248ea890b1e4221843829149198a2dbc7af8c3d208224cc67189911e461c046078ff31f8204cc8478ddb21662ab464590db1276351c673898d1e924b1488d918f2402335c35f8f4d2136328a7afc701181e3d7c2e285b71fe61c3c9218fc119123f543828133211e376c8a4899f21662ab462e91d51216322c38891151e42218486d893b10f221dc8a78d6b1c7246cc058912113863d74900921120062d8c8cb8c5b172233b488784af037e34d46b74c0fa4863f544cf8c5d19a224ec64491d512163c844308705229233148198f2f16de3f04099908f1bb642cc55687011916294c38890db181e304c6258c11208e23f44988af712263af458c892d13224b2c791898d1e663d247988cfb1d5e31bc61e911f229e019c98d89c321ee481267dd2431faa267c62e893b191247544858f2110c21c148a48cc516de1c046098c0f208e24c475e89911e46304447e8913125a4b2c4c68f49258a33448198f2f1e663cc457b8b191f8204cc8478ddb21662ab4645911521b6446c8c7920119ae1afc84d8ca319f641b47a68c87214d490e64491d50e02490c601870523ba47c42f58c311c2e322438091d52486300c3828ddb0be642040998c15181e44542588e7b19222f2c5e68d790d7e020464f8fa11d2645bc8fd4c03982a304c60790d0a48730c488a870119123d7c3178fa70c8218e464587110bea1c3c88e85fb1e42385c86692431d821ba43528c0319ee3bdc77a86fd04e207040118b271add) (ReplayFast.packedGroup 4 0x4adc6398c8b0e2233dc6c48dbf186a313c763904921b24a9437e8ef71cd242347c5924123063dac89c50499e221c5a763c7171e22498c7638fc118e61a1c67b8dbf19161c4438b8c0f256e43648248d111f1635cc7b58b5d190e433470e924122712d766078717256e31cc645871119ee36249318c351e422d746ac92411cd61c3a931cc7319161c446078717256e0b7c9314ec78e2e3c8477b86fd00ce31cc2678c0f256e3b1c645871119ee36243438dbf186a313c5ae92411ab21c3c8458d570b8244646908eb11b4e3aa461b8ccf1f7e13fc69f4d59981e1c5c95b8c7319161c4467b8d890d0e1a0c7908d5901423d743828d251e2244fa639c71718e63c4438b8c7305ba322c3888f590e1e36fc77086fd03823c840118067223a1a7460792b70bf6449484c8639249e02846b7920317162d9463e90cf1ee603b45948c39257e4a5461a4c7399161c447ac870f1dc21bf40e087171e42008c033869d0b8e303c95b90d91b7a31cc184830b18fa38547b980ed01ee30e48728b2d1652396405085fb1f8136fe6458711181e1c1c6df870722321c3c62491dd0e0a3a4c8754ddf9d26327a88ccc0f0e2e4adc88c8dc319161c442fa8ddf1cd633dc6b04c49981e1c1c88c8c8b0e221c5c88e8c491f824c0c8918b851945448e60787170e0e))) (q (q (ReplayFast.packedGroup 3 0x1b0c37e8b47193d2e967e085f50e1e31cc34386831b7e303c5d292bd1d264a3c8be8705193e1b0c8e8528f8e2e3f042fa870f1e422e9495e928f005236fc84c85eb0bf6498c60792b718e6322c3888cf71b12370c7718e692562390c09091ef1ffa2d9486352bd9b7e3f0484c8c7319ee322c3888717181e4adc95e8d111d36480c7c74fc19b7e1c5c60792b71f8230d469a80290042046c82491cb0df934d67e08c351a6a3c4486c84aa9e233c4438b4fc19f821c5c02b8dbd1e2231cc343868321b243b478b4dbd9f8236fc64587110e2e303c95b90491b7a4a946c683090dfa3c7462a908c986b3f049318c0f0e2e) (ReplayFast.packedGroup 2 0x47543838f21181e31ac69d8ca10e0a48bc76d8c589a773c8469d4c0f8e063c8638087171e42303c95b8c8b0e2236fc6398cf70d061a1c6c492631f8217ec2f585f521321c3c5d28ec11b8639a472186fd004602847ae870521a234943618ddf227d3b065d28c730d0e1a0c6078ec122fa1c1486890b52176)) (q (ReplayFast.packedGroup 1 0x31ac69d8fa91e4248bc8ea84b118b2327c8f8851f23c93ea67d48c6b98d6303a790cf2123613ea67908fa8a45f48bc6074d3b88ee303a8eac7010e2e) (ReplayFast.packedGroup 0 0xe02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x19202010200000000110102000000000000010000000000001100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x19202010200000000110102000000000000010000000000001100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x19202010200000000110102000000000000010000000000001100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 112, 169, 176, 184, 188, 225, 232, 241, 249, 252, 255, 256] 0x19202010200000000110102000000000000010000000000001100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
