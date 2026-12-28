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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19231444885)) (leaf 0x15222443885)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x104e02262)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd9dac248)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13866927e)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xc257d23c)) (leaf 0x14226444819)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x11de34270)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x12b826)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x17e6f52a6)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11b886)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x134838)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xe2dbe24e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1546a128e)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xd0599244)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12a64d498)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xf85e93d0)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe1ec3783f) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 68 [67, 66, 84] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 24 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 5 2 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 46 7 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 9 2 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 34 7 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 20 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xb155b2b4)) (leaf 0x13a24446885)) (.fork (.fork (leaf 0x820fc18821) (leaf 0x10a60d264)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12689c)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x146685286)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc958b240)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13a8c4)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf45e1258)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x102a03) (leaf 0x2b9)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xbc5712e0)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x115623444)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1298a2)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x1696cb29a)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd55a3246)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x130e5a27a)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12f8ae)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x12621441803) (leaf 0x1021fc2083f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [72, 66, 78] (by decide))⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 25 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 42 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 7 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 19 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(start h 4 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 52 7 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1c2364688c9)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x132834)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xdbdb035e)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13f6774ec)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xc5d84306)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11fe3846e)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf15db3b4)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x188f0a2ac)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xba56d2d8)) (leaf 0x13225449885)) (.fork (.fork (leaf 0xca12422805) (leaf 0x11361f26a)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe5dc4386)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x15eeb6294)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd2d9e33a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xb215424819) (leaf 0x12d6534a4)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xfb5ef25c)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1021f43c841) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 6 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 31 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 18 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 61 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 2 7 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 15 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 49 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 35 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb4561234)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0x18220420831) (leaf 0x10ce12266)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xe05b924c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14d69328a)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xccd92242)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xea15429845) (leaf 0x128649276)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12d82a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xbf57723a)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1378be)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12a8a4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x173ee02a0)) (leaf 0x1fe3dc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd7da8248)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13466127c)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1015fb260)) (leaf 0x1aa334648c5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1021f43085d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 1 2 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 13 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 8 2 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 4 3 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 55 7 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 23 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ba3344e88d)) (leaf 0x19226444885)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x106605262)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xdadae24a)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xc217428821) (leaf 0x13b66f280)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc3d802fe)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11ee3646a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xf05d93b0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x1558fa)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xb85692d0)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x11161b268)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x128820)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x157ea8290)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xd1d9c336)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x12c6514a0)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12e8ac)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021fc3e841) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 24 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 12 2 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 31 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 18 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 60 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 2 3 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 47 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 9 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 35 4 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xb355f2bc)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x1821041f821) (leaf 0x133836)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xdf5b724c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x149e8c288)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xcb58f240)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x126645274)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xf55e3258)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x63e)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x11d80a)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xae12423807) (leaf 0x117e2826c)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xea5cd252)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14f86e)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xd65a5246)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13e84c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xff5f725e)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x3105209411822042804) (leaf 0xfa1b42e84d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 0 7 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 13 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 7 6 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(finish h)⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 10 7 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 22 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x119802)) (leaf 0x1962ac4788b)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10960b264)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xdcdb2362)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x142e7e284)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xc7d8830e)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x12263d272)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12c828)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x18ff182b0)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xbb56f238)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x114621440)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe75c738c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x14c8e8)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd45a1246)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x13d8ca)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xfc5f13e0)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x14621c42883) (leaf 0x620b414825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 69 [71, 85, 101] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 41 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 63 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 3 2 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 15 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xb5d642c6)) (leaf 0x1a22444788d)) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x10de14266)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12781e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x150e9a28c)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xced96242)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12964b494)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf75e73cc)) (leaf 0x1762cc5589b)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xc157b2f4)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11be3026e)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xed5d3254)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1528f4)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xd8daa248)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13f84e)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1035ff260)) (leaf 0x1aa32462885)) (.fork (leaf 0x18e23c44887) (leaf 0x1021f43c875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(prev h 1 5 (by decide))⟩,(up h 72 [71, 70, 104] (by decide))⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 8 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 34 5 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 20 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 4 7 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x19a31446885)) (leaf 0x15224444885)) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x105603404)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12581a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x1408d0)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc357f2fc)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x11e635468)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xefdd8256)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x181efc2a8)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb7d68236)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xca13424845) (leaf 0x110619268)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xe3dc024e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x148860)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xd159b244)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13c8c8)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xf8dea3d2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021fc3e879) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 68 [66, 72, 84] (by decide))⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 24 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 5 4 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 31 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 18 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 59 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 2 2 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 9 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xb255d2b8)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x1821041f831) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdedb624c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1448d8)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xca58d240)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x125643274)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf4de2258)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x2bd)) (leaf 0x2a04c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xbd5732e4)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x116e2626c)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xe95cb252)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14e8ec)) (leaf 0x1fe3ec7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xd5da4246)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13165b27a)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xfe5f525e)) (leaf 0x1822fc50841)) (.fork (leaf 0x11a22442883) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 7 4 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 19 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(start h 6 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 16 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1e23b4688cd)) (leaf 0x13623c4688b)) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x108e0a264)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xdc5b1360)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1428d4)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xc6d8630a)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12163b272)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xf1ddc3b6)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x18c7112ae)) (leaf 0x7e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11c888)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x113e2043e)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xe6dc6250)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14b8e6)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x123896)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xc216424819) (leaf 0x12de544a6)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xfbdf03de)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1021e430841) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 69 [70, 71, 77] (by decide))⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 12 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 6 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 18 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 62 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 15 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 35 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xb4d622c2)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10d613266)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xe0dba24c)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1468dc)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xcdd94242)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xea15429815) (leaf 0x128e4a492)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf6de625a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xb21240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc057923a)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11ae2e26e)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xecdd2254)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1776e72a2)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd85a9248)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x134e6227c)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1025fd260)) (leaf 0x19a32462885)) (.fork (leaf 0x12e23c44887) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 1 3 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 13 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 8 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 34 4 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 20 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 4 5 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 56 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 37 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe3dc5f8b7)) (leaf 0x15222442809)) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x107607262)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xdb5af35c)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x13be704de)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xc4581300)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11f63746c)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xf0dda3b2)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x15687c)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xb956b2d4)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xaa12422805) (leaf 0x13583a)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xe55c3250)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14a864)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd259d338)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12ce524a2)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xfadee25c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1021fc30841) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 24 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 12 3 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 31 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 18 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 2 5 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 15 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 35 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x11a884)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x10210418821) (leaf 0x10c611266)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xdfdb824c)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1458da)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x121812)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x13b846)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf5de4258)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1ec3685d) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xbe57523a)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xce12423807) (leaf 0x118e2a26c)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xeb5cf252)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1706d929e)) (leaf 0x1fe3dc778bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x124898)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x133e6027c)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1005f925e)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x3105209411021441004) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 13 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 4 1 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 54 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 22 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xb0559232)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x109e0c264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xdd5b3364)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xea19431825) (leaf 0x1438d6)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x120810)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12363f272)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xf3de0258)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x2b5)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xbbd702de)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x114e22442)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xe7dc838e)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x14d86a)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xd4da2246)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x13065927a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x14622c42883) (leaf 0x16a2cc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 0 1 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(start h 2 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 3 3 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(prev h 15 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb6d662ca)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x10e615266)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xe1dbc24e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1478de)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x122814)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x129e4c496)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xf7de83ce)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11e88c)) (leaf 0x13225444819)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x138840)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xee5d5254)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x153876)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd95ab248)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13766727e)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x131832)) (leaf 0x1aa33462885)) (.fork (leaf 0x14e23c43883) (leaf 0x12a24c42883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 1 7 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 14 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 34 6 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 20 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(cycle h [65, 66, 73, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x13a25446885)) (leaf 0x1922a444887)) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x105603262)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xd9dac356)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x140850)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xc2d7e23c)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11e635270)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x12b8a6)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x154878)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xb7567236)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10fe18268)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe35bf24e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1546a1540)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xd0d9a244)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13c848)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 68 [67, 84, 100] (by decide))⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 11 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 5 3 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 2 1 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 46 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 9 3 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xb1d5c2b6)) (leaf 0x19a24446885)) (.fork (.fork (leaf 0x1021041f831) (leaf 0x10a60d418)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xde5b524c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x144858)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc9d8c240)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x124e42274)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xf45e13c0)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x104a07) (leaf 0x2bb)) (leaf 0x1201c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xbcd722e2)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13683c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xe8dca252)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14e86c)) (leaf 0x1fe3ec7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd55a3344)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x130e5a4b2)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xfddf425e)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x14621441803) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [72, 66, 102] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 13 2 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 19 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(start h 5 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 16 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 10 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 36 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 22 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1c2374688cd)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x108609264)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xdc5b124a)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x142854)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc6585308)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x139842)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf1ddc256)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x15787e)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x11c808)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x113e2026a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xe65c5250)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14b866)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x123816)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12de54278)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xfbdf025c)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1021f430841) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 25 2 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 12 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 6 3 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 18 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 15 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xb45612c0)) (leaf 0x11218d)) (.fork (.fork (leaf 0x18220420821) (leaf 0x10ce12422)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xe05b9370)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14685c)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xcd593242)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x128e4a276)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12d8aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xbfd7823a)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xd212423809) (leaf 0x11a62d26e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xec5d1254)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x151872)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd7da834e)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1346614c0)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x101dfc260)) (leaf 0x1ca334648c5)) (.fork (leaf 0x11e22443883) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 1 2 (by decide))⟩,(bitC h 5 1 2 (by decide))⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 13 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 8 3 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 4 4 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 17 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 11 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 37 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c23745089d)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x106e06262)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xdb5af24a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x13be70280)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc458123c)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11f637270)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xf0dda256)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x1857032aa)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb8d6a2d2)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xca15424845) (leaf 0x111e1c268)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1288a0)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x15b6af55c)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xd259d244)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12ce52278)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xfa5ed25c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021fc3c841) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 24 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 39 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 5 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 60 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 2 4 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 48 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 9 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 35 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 21 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x11a804)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1338b6)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xdf5b736c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x14585a)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xcbd90240)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xba15429845) (leaf 0x126e46274)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xf55e33c4)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x11d88a)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11862926c)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xeadce252)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14f8ee)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd65a5348)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13e8cc)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xffdf825e)) (leaf 0x400608be1782e050040)) (.fork (leaf 0x3105209411821441004) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 13 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 7 7 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 19 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 10 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 22 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x119882)) (leaf 0x13a23445885)) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x10960b414)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xdd5b324a)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xea19431845) (leaf 0x143856)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xc8589310)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xa213424811) (leaf 0x122e3e272)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf35df258)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x2b3)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xbbd70238)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xca15422805) (leaf 0x114e2226a)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xe7dc8250)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x165ec4298)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xd45a1340)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xf216424819) (leaf 0x12fe5827a)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x12622c42883) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 19 2 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(start h 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 3 3 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(inc h 15 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(prev h 10 3 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xb65652c8)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x10de14426)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x12789e)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xd219424829) (leaf 0x14785e)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xcf597242)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x129e4c276)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf7de825a)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x11e80c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x11c63126e)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xeddd4254)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x17aeee2a4)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xd8daa352)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13f8ce)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x103e00260)) (leaf 0x19231442845)) (.fork (leaf 0x12e23c43883) (leaf 0x1021fc3e87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 1 6 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 8 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 57 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 11 5 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x16a2944a885)) (leaf 0x15226444885)) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x105e04262)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12589a)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x13ae6e280)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xc3d8023c)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11ee36270)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xf05d9256)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x15587a)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xb8569236)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x110e1a268)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe45c124e)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1576a7290)) (leaf 0x1f23dc6c879)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd1d9c244)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12c651278)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf95eb3d4)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021fc3e861) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 5 5 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 60 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 2 3 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 9 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 35 4 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xb2d5e2ba)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x1021041f821) (leaf 0x10ae0e41a)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xdedb636a)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14968b288)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xcad8e240)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x125e44274)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf4de23c2)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x2bf)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xbdd742e6)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11762726c)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xe9dcc252)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x16ced229c)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xd5da4346)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13165b4b4)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xfedf625e)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x18a23444885) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 13 3 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 43 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 7 5 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 19 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(start h 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 53 7 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 10 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 36 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 22 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1c237c6e8db)) (leaf 0x15623c4688b)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x108e0a412)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xdcdb224a)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd219431825) (leaf 0x14267d284)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xc758730c)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x121e3c272)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf25dd3b8)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x158900)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xbad6e238)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xca13422805) (leaf 0x11462126a)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xe75c7250)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x1626bd296)) (leaf 0x1fe3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd3da0246)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x13d84a)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xfc5f125c)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x12621c42883) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 25 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 18 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 63 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 3 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 15 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 10 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xb55632c4)) (leaf 0x1422444788d)) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10d613424)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xe0dba372)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x15069928c)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xce595242)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12964b276)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf75e725a)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xc0d7a2f2)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11b62f26e)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xecdd23a2)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x152874)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd85a9350)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x134e624c2)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x102dfe260)) (leaf 0x19a32462845)) (.fork (leaf 0x14e23c44887) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 1 4 (by decide))⟩,(up h 72 [71, 70, 80] (by decide))⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 8 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 17 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 11 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fe3ec5f8bb)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10760740c)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xdbdb024a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13ee764ea)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xc4d82302)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11fe38270)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xf15db256)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1568fc)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb9d6c2d6)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x18a15424845) (leaf 0x1358ba)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xe5dc4250)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14a8e4)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xd2d9e244)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d653278)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xfadee3da)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1021f43c861) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 24 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 40 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 18 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 61 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 2 6 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 15 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 9 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xb3d60234)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x18210418821) (leaf 0x10c611420)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xdfdb836e)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14ce9228a)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x121892)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xba15429815) (leaf 0x13b8c6)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf5de43c6)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021f43685d) (leaf 0x5a09406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xbed7623a)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x13783e)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12a824)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x150870)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd75a7248)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133e604be)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1308b0)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 1 1 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 26 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 13 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 19 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 4 2 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 11 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xb0d5a2b2)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x10413f) (leaf 0x109e0c416)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x12681c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x145e84286)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x120890)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13a844)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xf3de03be)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x10117b) (leaf 0x2b7)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xbc571238)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0x102145) (leaf 0x11562326a)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x129822)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14d8ea)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd4da2342)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1306594b0)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12f82e)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x14624c42883) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(bitC h 30 0 1 (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 42 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 19 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(bitC h 60 0 0 (by decide)),(start h 3 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 3 4 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 10 4 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 36 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11b806)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10e615428)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xe25bd24e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x153ea028e)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x122894)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12a64d276)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xf85e925a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xc1d7c23c)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1388c0)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xeedd63aa)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x1538f6)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd95ab354)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x137e6827e)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1318b2)) (leaf 0x1ca33462885)) (.fork (leaf 0x14e25c47887) (leaf 0x15229444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 5 1 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 11 6 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22d446288bd117e037c25187809a7f241c482894b129221ec43e80e1094a1e0269ecd351a7a251a69ac9391a1224ea69ecd3d1a6e34ec49a8937123e248469a88c711ce2ebc48b8d39920a1f4c4834baf975e23f269ac921123e22f43e688be9a7734dc69d88cc9a6f34dc69688b69a6f34dc5da88a69a6f34cc69b88969a7b34bc69e4d339a5e34cc4424d2f9a5e34144384d2f9a5e340c695885b10ba214c42a8845106220ac3d6882c9a7b34f46998d371a7634b45da891d175e23f448d8907120a221444b88a7116e233447388c7119222f445f88b5114a2254441887b10fa038c2548780975f34ec6978d051a6634dc5da8d2d189e2ebc69888cb10b6239443888ff110a238444b88c7114e22da69dcd3b1a5a22e269dcd3b176a22a269dcd371a76226269bcd331a6e2222699cd331a0a21ca699cd2f1a662182697cd031a5e211a681c83f1a062102698cd3111d934f669e8d2d176a34ec69b8d051a66240448188ed189e23945d788cb117222a444c888910e6217c698c8530f6e21525d7c8ed117a1f2c45f4c4f91da234c3e788d49a7b34f469b8d3b1a5a2ed46828d2f11d223ac46988d5189e21cc4448899115222e446588cd117a22dc4538897110a21c45d7884710b602b44294baf907e2ebc4204c4f9a6634bc42f886110aa211c62788409a7b34f46968bb51a7634dc6828d331a5e34ac46788d1117a22e44548899110e222443d887310be21844298849002e20ac4184d379a0a34dc43a4d0590d234144354d3d9a5a34f445d4d2d915a343c4574d3d976a34f44554bb5913a341c44f4d3d9a7634f444d4d3b9a7634dc445888d10f621d44348bb510d534f669e8d3b111d34f669e8d2d10f134f669e8d3110cd34f669e8d3510a134f669e8d39107934f65d38ba5105134ee6968d3710ed34b66988d2d10c934c669a8d31109d34d669c8d35107534e65d28ba3104d34de6968d3310c534b66988d2d109934c669a8d31107134d65d18ba1104934ce6968d2f109534b66988d2d106d34c65d08b9f104534be6968d2b106934b65cf8b9d104134ae5ce8b9b103d34a65ba879116e5347e68f8a9c9a4f347c54d4d259a3e2a62691cd1f152d348654a8d1f8f122a4a68ec0090fee002a68dc0090fea002a68cc0090fe6002a68bc0050fde001a68ac0050fda001a689c0050fd6001a688c0090fae002a687c0050f8e001a686c0010f86000a685c0010f82000a684c0010f7e000a683c0010f7a000a682c0010f72000a681c0010f66000a680c7930f161e8267fc7910f121e7a67ec78b0f261e7267dc7890f221e6a67cc6f9001533de37b800a99eb1bd40054cf38de6002a678c6f1001533be377800a99db1bb40054ceb8dd6002a674c6e90015339e372800a99cb1b8c0054ce38dc2002a670c6df0015337e00586dd0011337600586db0011336e00586d90011336600586d70011335e00586d500113356347800699a71a340034cd18d16001a667c689000d3336343800699971a140034cc98d06001a663c661000d331632f8006998719740034cc18cb6001a65fc659000d32f632b8006997719540034cb98ca2001a65bc64f000d32d632680069967192c0034cb18c92001a657c647000d32b632280069957001c32180049953001c3208004994f001c31f8004994b001c31e80049947001c31d80049943001c31c8004993f188c0014c9d8c42000a64dc563000532662b08002992f157c0014c958aba000a649c55b000532462ac8002991f13b40054c8d89d6002a645c4e900153226273800a990f13940054c8589c6002a641c4e10015320626f800a98ff131c0014c7d898a000a63dc4c3000531e6260800298ef11340034c758896001a639c449000d31c6223800698df11140034c6d8886001a635c441000d31a621f800698cf10f40034c658872000a631c4370005318621a800298bf10640014c5d882e000a62dc415000531661ff800298af0ff40014c5587f6000a629c3f9000531461fb8002989f0fd40014c4d87e6000a625c349001131261a38008988f0d140044c4586860022621c3410011310619f8008987f0cb40044c3d8656002261dc329001130e61938008986f0c940044c3586460022619c31f001130c618e8008985f0c6c0044c2d86320022615c317001130a618a8008984f0024189800a984b0024188800a98470024187800a98430ba40024c1f85ce001260ec2e50009306e171800498330b840024c1785be001260ac2c10009304e15f800498230af40024c0f85760012606c2b90009302e15a800498130acc0024c0785620012602c2af0009300e156800498030aac0024bff855200125fec005054e001a5fdc005054a001a5fcc0050546001a5fbc0050542001a5fac005053e001a5f9c29500012fc6149800097df068c0004bed834200025f5c19f00012fa60ce800097cf04840044be5823e00225f1c11d00112f8608d800897bf04640044bdd822e00225edc11500112f6607d800097af03e40004bd580f600125e9c07900092f4603b8004979f01d40024bcd80e600125e5c07100092f260378004978f01b40024bc580d600125e1c06700012f060328000977f00040318002977b01340004bbb809600025dcc04900012ede0238000976b01140004bb3808600025d8c04100012ebe0148000975b009c0004bab804a) (q (ReplayFast.packedGroup 6 0x3b8e03f8ee1812233ea76fc75d0f2a0e6c3c24edd8e6e1d4276dc2890f1d3b5e76b87ab1acd3b6639b836d0ea13b5e3bf8bc717a6006a76ac0f50f013b4e3c78ecf0c621e341238287182e0a3275cc8150f1e3b3c3bf8eb905f21e52768c2470f193b3e319829d0f193b365ff8eb89d97301460d8bc719f53b263c18ec30ae606ec3c24ec78d021d2a762c0c30f52031a761c1df0f053b062e985cf0f061e140dd81de9d7f30a467f4ebd8ace15b475dc1fb0f0937be6f787949a9304b46a44eb98f1e09541434eb786060bdc17f86cb1d6b18b43c74eb3826a04e43bf8eb1880e14a2757c7350ba61dea756c2f707613aae12382869d532f8c67f4ea78cda198c67e4ea58f0212ec40184b89d4706440cc8be3188a33fa750c0ed0f013a7e045807d19f53a763c185670bba16ca74dcd4b08f637ac0604e9987a21e5274bc29d0e393a5613a878c9d271e0425d8809097d3a461e882349d1f1c343858d009d1b1b2c366869b0d5233f2745c35f06c21622744c1dd0f053a1e38a87171a013a163c28781092a12e462e85c09d07122c24a87989d031e0471e8cfd092212ea6eec50f1bb939fe20e84250f3139f62f387869cf7136426a823a9cf3352c04785929cef1e541af83b89ceb1dfc21585f507d139ce3ca83c9072639c61dc87e9076d39be3ca82eb07220f1c1db4e6d825604b4098877f1cd7118c2c44ddf8f06377c2d94e6983921cb42c44e458f2a0bb47224e6788c6140c2c94e658d02398e16e878c9cc3076c3c14e5d8efe1ec472e4e5f87761e5272ec01d0efd396e3c685f5081618a43044e598f021a7426a84b49ca7394c58f4e579ca62c82728ce5116ad39563c08695093212e2729cb1b1a2a2c72728cb531a362d526b8c205041a35c2727c783041a076a726ce3d19fa15ac2c94dfd8a7e37f2725c20d0f06083410282150f0a159c2d84e0f9c1e2cba724ce0f1661391e3c084b5097232e46348cfc9c8b0e441da4e4389b213440644e419a320c8271fc5c50f0938f622b846919f938ee0f187829c731a843ca83010f1d38de689835d056d38d631b86311c6709ec3c64e31893603643c24e2f8f0e133c2f34e2d8e5a38ae1d887949c531e1c26a85e69c4f09e43c64e2585a20b2467d4e238b9a17b2710c2d50f19387e16682c519f538763c38e1b8ba617b270cc3b70f29385e3968e1587661e526b8c7850f0615dc6b84e138a3e054c3c14e1182e20d3c0c94e0f9656345c5964e0d89ba179a6ddc5471b75382e10682409c131e1c08882349883310462481969c0f06bc0e64e058a0a13cc701c71d0e3633a46788d009c031dfc0478135003137fe34b869f19f932563bd8779192a327c3cc4dfd8a7234026fdc5670b2137e66a5845d08b637de0768df580ae1dfa6f9c5670b2137c63ca8c051bdf0d741d84de99a321c0c6f44ded8eea333c3bd4deb806610343bf4de98bfe1b9a6f3c41b097d319e6338cfc9bcb1e0c2d985ad0ad6378e6628cfc9bc31a9467e4ddf9b6e377628e8d009bb7080410c8d689bb314ec2a18d009baf1a9434a86d09bab18a43c74dd3881e14a26e8c3010761373e17b82f50f0210bc3c74dcd8a1613dc6804dcb811e03026e4c50109e234026e3c13d0321371604380ec9b87065c6e0c16b02e233fa6dfc67d0cf619d4060803b0f1936f66a580890b1936ee2a4816d1a02346c67f4db98e1a1c8a6dbc7830a1e15a42d94db58c6218dc3c682c704ce36ba6d9c7870212179a6d8c5e70f0d36be13e878c9b5b2e645d44d0d9a1a2c026d5cd0d15fd36a66868afc975f2ebc4f64da7975e27aa6d2cbaf13d1368e5d789e69b432ebc4f24d9f975e278a69ecd3d12fd34fe69f896a9b3b34fc4b44d9b9a7e259a6cccd3f12c9365e69f89629a6b34d44a24d959a6a250a6c9cd351281364669a893e9b1f34d449e4d3b9a7624ca6c6cd3b126134de69b89149b1734dc4894d339a66237a6c4cd3311b935366a688c29b0f35344604d2d9a5a22ca6c2cd2d11612ed65da88a29b072ed44504d2f9a5e224a6a3cd47110136066a3887e9a0b34144374d7f9a0a21b2681cd03108935f668188429a5734ac4194d7b9a5620c26bccb9b103935de3c586049aeb1e441ce4d738f1209726b8c791037935be65b869319f935b636586cd196e205c67e4d6b8efe00643d1801a9ad317b43c34d6780461dfa6b2c5670ae6358e0f087829ac313f42c44d5f840207826aec6310e39356e39a874c9ab308ec3c34d57814a022416580c69aab144c2918d009aa71e34123829904e935463c6862d0c6e1e3c12382749a9f18b4383871a9a9306a40c84d0d95f2343457d4baf93be342c4f04d3b9a6e246469d8bae9a6f34cc69b8d489a7734dc69d88e69a67353469988c49a6f34cc69b88c89a9b22f445f8d4b811a1e0423380930efd352647188f911f6313c46e4d339a6634b445a4d339a662ed44524d339a5e34cc44a4d2f9a8e34bc4414d4790f621f46a0c0610f0210b402e877e9a7b34fc69e896c9a7f257c68889609a7b34f469d8d3712b625246a28d3f11fa239447388d3118e02ac45e4d3f9a6a34f46978d33176a34dc696895b1a8a25744a28d431262245c69f8883112a350445288b5119135164a589490fa223b26a1c94b1292247c3ea89209a8334bc6998bb51a5a252c4a489171232241448388f911c634fc4418895114a) (ReplayFast.packedGroup 6 0x1e1a684cd09099142762df8784a13717043c250998b861e1284bc28d0f1d425613b878ca12712ec3c05091803e1dfa847c01b0efd42362d68782a117171c3c250898b6a1e0a843c5b30f0542162d78782a10712dc3c050818c3a1e3a83fcd170d2141f668884eea0f7343c22750799a1203f283bcd15058541d60fb8784a0e7187c3c750718c1a1e32837cd190dcd41b61f5877e9a0f341c034506b846e1e1a834c23f0f0d419e11e8786a0cb08d43c3506384761e1a830c3b90f29417e25c8780a0bb12d43c0505b897a1e0282cc3f10efd415e0788780a0ab03cc3c0505385161e3a828cd13056d413e148878ea09b0a3c3c7504b81de1e02824c0210efd411e00c877ea08b341c21d50438c161e32820c6090f193ebe67c8fae9b7705d46dd503f836615dc3c1503d8f0a321464385c6a07704d40c85039832a06440b8816b185633fa81bc1a90a5140d63c082ff1df540ce3c384d50bd540c63948750a05f186c3c7502d811e40ae01880c098af0f44398874c989b313462b852ea0531c6c38e87051d1d409e6f5840b1e0e1dfa812c09d014a33ea811cd130ca5408638787110f31407e318871a9f5f33ac7d7501d9bba14c280dc4b51dd232b46658fb4a033116c6b050179a360cba80ac5671d91340e6818858a02727bc4f8501193de27ca807c9ef13e940365208a42a0172904522500994c62992803ca6314cd3e367c68a72a00b3e3453a500393de27da800c9ef13f13ffe5208a469ffb29045244ffb9482292a7fcca6314d13fde5318a6a9feb298c5364ff39f1a29da7f8cf8d14f13e267c48b169fdf3e2458c4f879f0e2cda7f6cf8716713e167c28b509fd72d645ad4f839f062d827f4c9ef13f53f9e7c68a7a9f033e045c54d3f9a7e25f27b0cf6116f53dfe7bf8b809a7b34f44cb4fe587ba0f643cc4fe38efe1a642fa861719fa0fa43fe83ee9fc300ec01e86089fbf017c7eec35503213f6e3c280a503b23f6678b81fa9faf1cb41af874a9fab1e0417880d101e53f4e6a58463018200bc3bf4fd18a0613f43bf80571b8d3f3e281877e997732ec65e87789f9b143427d8d009f97102c209877f010e03027e4c52b190214a27e3c7350ea13f162c88c6b0b113f0e74787229f83101c3bf4fbf9a82017c25a4fbd99d634027ddc09519f53ee63a1877c9abf357c3c14fb786de0e327dacc7519f93ece36784b50972334471e4fb18402081c3c187350ef13ebe6428d009f5b140c27e85070efe015c0c94fab8b26399c27e8dc70efd3ea67478f8b1f4f15a42c94fa599f234027d1c5690b193e866358e3e9f3f31b46388e3e9f3b02240604f9b8c5a1e3c02c8f949f33159c2c94f97979e33ea7cac62d1dde3e4e123878e9f23124424c8cfc9f1f049c0c98be7003d3e2e28284f31d1d363609a877e9a770fb43bf4d7b841e178c3c14d2b84fe0a0c3cb4d458f1e0d540b78169051a2fcc3cb4d358b2616242b487291d1d34163bf80190f4a007a6a3c4d509b208d2785c7811e1603cc06a8cfa9a8737742d94d319a6223d269ecd3d1a7f34fc6a18d331a9a34b45da8d2f1a8e3414681885910a634d44ab89491b1202c44694d439a8634dc69a89571a8a23d26a1cd3512b236544ab8d43125934c66988c4f1b1223da698cd311a0621646828d471a5e2ed46968d4d189e2362681cd031a5635e440d88191af620ac3d3882c9a6b34d469d8d8b120e24146c6891f0fa624827c6cf8d0f0a3e2c3c38a71040e29ba7c6ca710bbe29ba7c5ca711e1e29ba7c4cb131a262c527c3c7951f0e1e04599830316693e1e59a8e3916653e165a68d19169d3e0e5ae8d1d16bd3e065c48edf170d3dfe5be873716fd3df62288cfc9ebb017c7ae4f7b8e5a0ec27bcc40b0a0614a27bbca9f0bee2a827bac0a101461e5a7b9c4fd0a513dc639a874e9edf04d40c94f6d805e3c727b5c5b10f053da6205877e9ecf08e43c34f65810e1dfa7b1c56d03761e0a7b0cb770e5a2de27afc1fd0f093d360448f4c9ebb0d540ca4f5b84da1e5a7acc145029e33fa7abc35119fd3d564b7813912e13d4e0cc87bb032d3d464c0851f13053d3e28d87989e4b3c940cb4f4d807603027a5c3e90efd3d261028201040e1e0c7a3c7350ef53d1639b877a9e8709dc3d58dae9e8334146a34f3f84ce33fa799c78100ae3cca79eca9f0c022a8279dcaad155e099413887969e7317d43bf4f3788da11c467e4f3580b23cce04b8ea09e631ccc3a74f2f8eee20343be4f0b8f02021406780f29e1f3c3c7854f2d8f2a0bac1d84f2b86be1e52794c6310d953c9e3c7828b0f620a42792c7af03293c8e2e785d30f0a06bc3c14e6b8a0639aa790c5ed0bde04341204f1f82223c1c70f8f1d9dc202940614f1b8d561b3a78cc40f0a513c5e06680d119f53c560a5814319fd3c4e1da87949dc33b1406087c51dc13c460d781bb0b253c3e10c85d10f093c3610a821b0f0e3c2e2ea87829e13017c0764f07813a01fc0644f058e661d4a718c0d71c6233ea781c6cf19761b2a5d9c78f050e2ecc1484f01828e05243cb4eff8b9e17aa77ec4590ae2162a77dc78101de1f240784ef98efe0fc440083ea9def056c0af83209deb1e0c0dd81e09de73a3c38e4ef18dfa3402777c62d0c6e3bb6143878e9dd7056467f4ee9897e1e02773c05705ee03b2772c35906aa3ad438d4e599a82015c02d8e590f1d))) (q (ReplayFast.packedGroup 6 0x3bae1b2824b1c8143d61b290f49eb7098c7ad4de18d523782709ce131dd544e6825817b215144de05a8ec2a26b1e3c02d8eaaa2671ca43a551318e9a33bc298512f920e034c482512d955e09bc556512b9d8630f471d51298da2204c3664eab9d561e3a5edcbdb1dd531be2438c6f2239449e6738e8ea24b1c4c80b51239906320484350fba1f61c8a6f1cc6d1bc544861ab8e2aa23f3c54730511d8efe34ec4029058a2371cd47b550d39a82434a88cc5f520813df622f8f7ca22f174c6b451158e5217cc83751138e6e3a22888ce8f0e49443e3818e8f0e39443637d8d00a1d32cec8748b3c9d0f2dac7438b68a20f350402f8057220d442e78a8782a21334042b785392115441e7a585f50f1d441639487850afe04ac84581970a92151c880cd011d1e4402881cf151ac54406398877aa1d31acc87450ff982a38ea87ec33b066a33fa850cb6b0e262da26f4c7291bd1323664483dd191a0f647f29021214143ee40a871ca1f3095c72050f783ea064a87ac24b20a143ce701874ca1df0f4c87750f18c561e3a877c5cf1ad143b67478776a1971e3433f878d0bea102486550eb9c061d42868c7851dbe174c86850e98d6233f2873c78521cb36ec84550e38386358a861cabd1572430486150e18e621d4286fcf17215143763988754a1872b3c5658ae115ba2ed46c28b09160e430c6bc8b471f05436e6a08551032543661cb90d78b9e1e1286ac76d0e99434e2a88190a1a3159c84550cf87263a3c3bd50cd806a1dfa865c62b208134be3c1873521193fae041809919f534c63668cc31ad93e162138798a0172a8c5584d2395462ad2804d0091a4534868048d209fe33fc48054fed942a402a7f9ca151fe5404e8098a029f0f3e1c4db4e49933a26da707c99d13793f9e4ba89869b2f25d44c64d8f9b1e365a6c1cd831fe33fc47f38e0f1c923e1e7c38d999b323fb27d9cf031f6536666cc8f851a623faa681cd031a5d36266818d889a67340c6994f899a063e226c1cd031b053fc66818ff09fcf340c7f34e0f9a06383a724cd031c913e1e6818f869fdb340c7f64d999a0636627c2cd031f093fae6818fea9e83340c7a04f619a063d82698cd031a6143263a08606a18f0e8c06e50c587420e7a69bc3a1037d34ce6998d369f1334cc4874d899b123e227a0cf4112153d867b0890a9a5f34bc4854f899a5e2442698cd2f1a613e067c08b909eff2db47bf4f839f062d9a7f7cfef1f11430e7f78b409aff35fc5a04d0d95ce34326c0cae71b0143065728d80a17f2b0456950bd957e2b4a7facac115a9347e68f8aaa9a5b34b45554ffb9ff63fd2808cffb20213fa67f49010a177283451250b9941e289a728ca0d144d2ebe4e38bae9ca7271c7294d3d9a7a26ba6cacd3d1359362e6c58d949a6f34dc7284f419e8223c2697cd2f11e13d866978f60a16f2e4c5ca4d7d905635f285ac82d1af934a64158d28a16720b46944f899f122d0a6bccf89167d34be69788d89a6734bc6994f419a5e3d027c0cb851f013dfe5b88f7e9f072d247c14fef961a3fba6bfcb0b1fdd343657b8d0c9b032bd46864dab95e636aa5dacaf11b5536a65778da89b0b2bb46d44d1f9522347a696ca8f1a3d349e5468d269b0f2a2c6934d25951234926a6ca871a49348e5428d229b3f2a0c6914d21950234827faca611fe9404652f8ff49fef29747fb500f94b63fda7fcca591ff1400e52b8ff8a00f2954803500194a6401a804ca5120113fee51f8ffa9fd328f47fd4ffd94763ff27c6ca391ff93ffe51b8ffea00b28d47ff500b9466402a806ca312015360e6c1900c9fe728b48064d83945e360c5094ff1942e360e6c18a009fcf360c5024baf93b62eba729c9dd175d369e4ec8da69caf275c6d34da593aa36926d0c9d31b49368e4e88da29c1f383c6d05013939a36826c1cd832025383e4e78d839b0626d2724c9b91b07360c4cd4f87933e360e6c189849fdb26246c1cd8312e536666c189769b3b25546ce4d9b92a6366a7c2cf851b31365e4a78d989b07360c6cb4f859b0625426cac92f1b2939464968d949b2724ac6c94d919252364a7f5cfeb1b21363e4928d909b07360c6c74feb924e360e6c189089a63360c4864d339a6634c26c4cd891a61360e6c188ee9ec323cc6c1cd8311ad3d066c188da9a07340c7a04dad972e36b26bec8191af934a640d8d7c9eff3dfc6948f609f073e0c7f58e5116963e127f7cfef1fd93e267c48f869fdf3fbc7244f899f12383a7f7cfef16513e267c48b269fdf3fbc72b4f899f12394a7f7cb111fdd3e265878f889feb3fd47f34ff79fee3fc27fccff91fe5401e8039004a01340247c64baf975e3fa26d3cda7200136966d290029b47368c8074da19b424042809d0131396367a6cbc94d1b2d363e4918d8e9a5f34bc6a64d839b06361a697cd2f1a59360e6c18d849a5f34bc5da4d839b0622446c088571afd35f66be8d79105d42c616b86790f1942be6a580c09e433c848334fb39f661e027f1c6931fc53f6e0e98fda9d1b375c7465027881e409a7e9c45b1fa53ec61028fb09f97103c7e54ead9d5a1e5277bcd191ded3ace0958eb29dff3bfc3c34ec19e1e3b02748ce910f0d38367068786a15b35042184d518c623542855c5ed0f0d397672e8d66a15307fc3c250a783f21e12852c5c90f09428e2f58786a143342c2b2509f8bd2) (q (ReplayFast.packedGroup 6 0xbfc1ac80890a9e017c90090991dbe3854396926aa4f741a4832879506b20f448ed877f24f608043c1873524f21d443c7872d05fe017c70a81e9032949ee83490650fc21e541ac91db0efe0f4c1e88d7b011249ec17f805f1fbe3c240ca920101ee04dc09c8bef177649fc5ec91b519c21d2a8dac78506b236ec8da8cf3213145ee2059040a36b1e146dd8c8b1dbe1d6c70a872d1e0a1d3c8dc87310ec6340436991b50c623bbc8118bab84921e325eccbd91cca19d406380c10f1a2f345d5803922f60a5c8d29053043a34ac10f90c701b549fe3c286fb102a1c0c30c861519163b7c3ad8e150e5a49fc36987630e9d49fe3bf8e650cca03048dc8deb1e9549ee83490650fc21e541e880891af60f4c3c786fb102a1c0c93d927f0d961d3493a86d2a4ff399433a80c11f9e1e3293ac4a724e949ee044906520d21e541e9835923b61dfc3c7927707a235ec93c927b24fb0bc417e9024a4ef461c93b80c6a4f720543c2905524f61d343a586d30afe1cac6f08763093e38fa93dce650cea03047e7878ca4f31c0c37d91c10f0549de33e8e5aa4eb1d8c645527380be4802938cedf1c2949be31892651ab949b65928e65164549ae3a587511cca1cc40608deb0a523f2467290eb1a023a3c35c8cf30eed49a63bf86fb0e0644741ef8d009e130bfc78452359d42415402f8c1f0f1e2ba456b8f3d154a48d2933c81521f649963b586d2a4c715c42c7521b8672486a8cdc78108c641746a0842b0322466c7515261869e05c40ca525f8d9e2044368525da0ba31a482f525b9a8240e292cc05b2075495e3c0842908c6417292ad1750f1d494e3b386ce9f1f3e3c3bf51738f0a06dc8b952519c7a39346588588a46b2d1491a524f82e23d7a91bc353246d49367c5871ca31b3a748c652038f0635542888c891cc24594901524b955e1f945565249953e096455052479f22420a922c20d20c5490e1009062a48313cc2c9523f920e126c482523d9d2e414a91dc9fd036627fa91cc9b31b7626c2708c1931c2205ac67f5237866e0d8c09b9152a46b4134861523391a6029c46a4d078072341a918cad90fce2b5a917c6ad09961b3a916cde10d9d48ae3bf805b032148a60b780510329489e3bb87190da5489669483e11af9488e54f85fb1541488684a87e31c4d487e6f08ea70da5487656c8ad7050a0a043cb521b866633fa8fcc03b23f148665828637160533a66748776a21344243c24ce999d21de290bc3731d8548564c18d551301484e90890e51bc21dda908c7850e1a3a3c8a8856f2115483e1068782a41b2abc1358aaca41718dc31891a50f1948262b78e3ea3ef47dc78b9056a1cb1e142b890e4a40f40b43c652059a520f8c6be5203814e41ea900cea10fa603da8ffc2db0f1947f66f58fcf0a521e347c586310e3947ee2058deb0f1a47e616d80c0a3ef0bbc17d8cfaa3eb40f429851f3a07a3ef28f8cc1319f547be28284f31a01341e14d8d06a2f700e48bd4fcf9bd600c47e78528a3db19d46ad51eba04a03228f4c0c11bd6449a8f3d025018d47962ed8735210d478e469847311a9393e8128e4ea3af28648eb51e18f064094761837519f538c624e8e30a3bf3a5461b8cfea3bb0304712878ca3b7015c81d51d99aaa347470951d7a01a40046cf51d5a04a1e0a8d5d1ab10a5474e8dc846523394746284877e9c6338c42498d1519f9473e2fc9022a39b00ec71280c0a09b2cec3578b3c9887310c82651cb8f02352c047905d239310a43bf51c79bc21de28e2cdfd2131470e732874aa38337748bb51bf85a245328dec5fb208146ee6a0805f210546e622a846519f946d63c28f91236a33f28dbc78f232e46943f18edaa36b15e48524c8b9c7e426464591009b9745dc295877f1bd6372a8d7c491235e3e428d9d1af19f9378e6688de2a363115c234919d1c7946be6f087330ef146b631486750d9546ae6f58854a353451c3328cfca34f19a478251a58f1e414c7768243232d2ef676d8eed177a2fc43cb51a38cca19bc7c851a1892612747188d13233f33f48cec6652289466e1a9878ea33306cc0d7909aa32f028c0508d2b2049465620284012041464e7df84630efd46463c08cfd1f221154774518f818e461c763878ca31b08143c2518b8cea3ca28c4c0871f9e16228c3c0c70f6a03228c2c0a50592031a8c1c6650e9a330c36851818f0219bc3328cfd1c7a163c63a9092a2ff3e443c28cfd035e124c75d517d893a124c67e517b805a1e5a8bccdbd010e3f3a6fbc4591bed45de29887ff0a5545d63bf8031048e016c700517382d63d7a638c77f0f02115482d8c7320b145962449164a11b42346389086a2e31e0422a841b20b545be83487e120c945b67bf8f80a2d7123424b8798a2d32a7c1248aa0a2cf26cc0b989b0a2cb123c3cc51638c6a1c6a8b0c24700b6411a8afc6b50ef145766688cfc9e9f14547a7515b8f061cf4662908c9deb145428d8e829acb359477a8784a2b3086477a51578f023c5c82a4df99bf2116c3c051558b9e3c8c3c282191ac5454e1228e40a2a315242a38d00a29f33843a5514d848641428a5c67b1d6d3d0e7a1878ca24f14a47e49126a2931cac34c85fd2045451e6f09128a28b37843685143891e125c67e5141978a305467d4df588b611746fa8780a27f27f47b189fea27b260c0a68980a2771e140b581b72151) (ReplayFast.packedGroup 6 0x49dc05388d51b1236446cd8979131626844e08da11412288c6ca8baf217228ac7c68ffb014a0c0c82a8f3d24da48646468b630e5a0d9c1b490251e2e3c2c3c28a4d120e48e48078d031376347c6c78da31fce281c7248a1f2026401450d9003201a349c8008aa91a4a2a9c55e8ff5234e2b1491a8d9f14fe173c93551a78e061844309877f081619d48d3860f0e9e3f8c6768d72980f028c0509025180e2ef2705c67b1fad4a469488e0b03524a4c63b8783191a4a143c786fb102a1c0c926901ca5234a4c3c1879506be1cb439a8750a5274a4c6468c77251e4a441af8794a50306c49405291a5224a4c6468c771ab21e3c887c7951dbe0bfc7894d598112382c0d4929319e61c0c93a8794a34b1bec7de90faa52702249494f2b8e5a19ec3a55293a5263cac70581a9234a323463b8eb31c0e1e54942878f21f620548d28c77229613746ac8d7b221e3e2c81e8530a5273cac6468c771c553cae8d28f2b25231cb433d874aa4eb49d49338d00a34b022470581a9234a4a446f592931aae3cac2948507039a06c464a8794a527382c0d48089234a4a446f590371f9233942c2879521d60bfc40a878ea52303040648bff204a0bc43ca51a598ee32348d28f2b1c55469663b8e0b011232347158ecf835206b40d38c8d0e5a49d43a58e65018e03046f5903719ca43ac40a86310f1e1e3402f8ecf23494a1e943852ea51f3b7c830528d8dfe4a143c7528b953e094c5504fd99fb21e12944c5ab23b2358a943cc8922394a163ca82ff1c554a0e66e8d7b04024422940c09d1d8547266a08ea11d56472293ac72d1f9237ac0608e6517df0e1c3a54bd1818203246078bd119f5499e1af872d1fae1d447328cef1b9534ae2f8904098ef382c0d48c76a2a70cec8a94d8d80be101c6c68d2a98ef31dc646879507a20f4c33d874b0e9a499c3c782ff17de1dfc20385850a5134ae207878d080e34aa863c71924c934ae3bf8097236b10442038d718efe34de1239046a4df35542984c778f2a0f447058c7707a602246468fd70e9a356c933926f0f061e3c3c682ff230e46fc69b4d759db61f8c8294d378f1e069c0d68d36a4df0f4c93750c5a36e461a64ac2f105fa33ea63bc0891cca36fc33a80c11f9e1e3269bc05f236d382e7058d370f2a323433d90651fae3df2934c4dd0d953df63ca8e2b09ba3ada646c3590f2934de705879507a20f4c33d8d3720d21374368874d0ede17ba69bce0b0f2a0d641e983c91a6e1c1c3c782ff17de1dfc38286fd0cf635ec62b8d01191a101c7be4c8d8cf61e541ac8edf1fae38527bec7070f1e2fbc3bf84f90cf6489c35486ad0d4a1aac7be8c8d1a8210a40448ea097df19ec04b80591d4213448c58bef0d9532363bf9059191a136c31a90449a6f34dc3ca83d11c160f4c33d83c919c21e3c40a86cb0da6137426684db20d2315c9348d5b0f0549a66bd879506b2476c09581911a8233843c782010d521dfc3528f7d0e0619ec2038d730e9a1d8c3bf911d1e9617f46f0926918e60f6c1eb8c770e62325484e4d379c1634dc38487070dfa1e543c783d305fe19ec62b8dc90a523c64203878d0efe025c02c8f9b1d4213443654d379c161e541ac83d123b61dfc33d8407229e315c2948d738a0e13d47ef8d010df61e3a890d09918ea422a93fcc7318ee38fa93dd08d238d382e705927b0f2a49fc383878f05fe44847eb8c41811236fa705d27b048235ec3ca835924fe022467091db02561e3c3bf8197102a1c0c70591f906be39dc3c681cd1c563b7c62081e90bea1f745f282f105fa422c90d87851b7639046b9825f1a6e43146ba8d7117a236fc7f080c89c1702246df812b032e09046bd80890e963f5c3a6872b0afe07348308ead03ce3b7c3698785211638fc8828de322a2382c6778d2ea4f71e5493f927b01120f446df91b518ae34ac6ad87829a571c1c3c782ff0e0a1bf40448dbf06b23f5c70a8edf0256073479181af221149ce9398784a36b1e541e8927f01120f4c6df8ce10f1e499c3a6527980be066a939cdfd2115470e73280c099c304ac7ef51eb8a6214a46ee8deb23d61e0a93fd27b01121e5493f83590e0e1bf4382878f05fe3384890835f0e5a3f5c3a88e650182372c6f58cef1b9214a2670c22b07a233847eb8c571ab61d3427e8e151a021cdc2988edf1aaa358c3c19155035e40f2670ce650cea03043c68deb006214a427f877ea4ff1e54044835923b61dfc93f8ce119ca470c294527f81121e5493d927f048249cc1ac91db0efe49e48e08782a4e735ec6788cf719e61bec7a49272a4f349ec3ca927f048235ec1ac91db0efe0224705927906be1cb4935527f81120f241e883d324fe17948fe80c11cca1d343b786d0a4ff17bc93584d51e121e3c87d91271bd6030473292670e99470e6f591fb2386030293cce2b05fe0bc417e878f204a49da939d0990f1e0bfc9394e9999ee377293dd27b20d24194044879507a236fc74c82011ab61e0a74cc7951d3249ec04490651b7e41a43f08d7b0e0e1e3c17f87050dfa0d64044805f2402322c76f8fd71c293a6693d808920ca1e541e98dbf06b20f4483487e11af604ac7ef878f102a1b4c74c82011ab61e0a74cc74d0e961d8c882527ba0ca41a493d8e990f2a1bf4382927904021e0c6ee8d5b1cca372a93cc7e11d3249e25f7cf9b0f1949e66bd87070f1e)))) (q (q (ReplayFast.packedGroup 6 0x3a8c6168190a5771e1c2e690a2a1131e1c26e8db0981f030460780c8a55b1e0c0d792aca23f447c3c14c67998e319c84451d19a96021c8e885889b531cdc1c1874ea0172b0c925900a9f4331a47d04dab9b563fbc5838d851b5248c456d5071826605042984c538e6619ac3a7511ba2361e0a79acf350f012f365e68cfa9903339c6408d00998f421c6639088a08341046299070a57306a483252b7a04a389406152b58f023a8476a82fd1e2d3e4e3c686371c6618b47c952b39bd6030a905c781020a482a958cf91213549363bf90b5002a42ca6cdcd9b24994abe082811320bd4ab68128ec2a55737ac06051bda08246f4954c2590efd4a9e0a88cfea53b26cc2a089b09fdf2c247f78d7925394a96015800d21214a8e2b78592a54319943378cfca53f3e443c252478f0246e492351698a12118c2c45249a49245a43bf529d968e3e0a835c4d520d54a6694c8d00a27f27f44ff913f0ae61e1294dc5690b214a666e692978ade164294ac783211220348424fa599d23e943bb4c9586aa38aa6abce1313013566093816b033543c61aa90f09b3b0804120510780ae1dfc2819106975f0bd41aa8f2a9eaf0d347ab5191a0ba49ac7744e559caa1e048dc91910d3641728aed05f24ba4572840d0810da5360e01890250195488e0188f1ca187023c06551db9a963f4c22d80c11bd614a2949c19925260642620cc4123b6430a705ce0b2446360a6ccce0b244636626cacd95175d394e6ca8e529a07488c6814d89a44636227a0d2231e813d869118f609b2f382c6cb4d339a6636727c4d2231f113fc670592231fe13fbe8ed8fee9fcf382c7f34f8398823e0a6bfd1db1afd35e68ed8d789f0f488c7058f86a49b382c4bc4c779c1625ea69fcd3f13294a4e6228be519fd2ef65f0904899db19d472d4fe38a0614a2935cc6d199633f291ac5671ccd469e39b837f0e9945763658f030d9e19bc8ae4d559bba35546af4f0b8e5a3b7c70c52199bc233f43ad8778a4db1cdc39a8e609ff7144c0ae917697b31e0c39a8db6a2f71e342fa917a99cb1c6c67290eaa3570d643914e9d9af63a748448e3f198e3e428eec7811f22424a905c08920a947a602d8d489e573cac3ca52018a7a14dc3cc4d7380b20bfc7505271a04a031293ac7350ee946f63c6840b23794a0e27e8dc69993118c28185949b933d3c8424d8b9a8210bc0c84d3984a617dc3c65081999a42026b5d08f1ad62ede5db87969a7b048c0978cfe9bab0bfc6ea503f836a40fc3c24d959a7e36544cc8d3d13021f6c4c14d33a44634cc490891f1a72362a918cae924622baa8edcb230cfa2c92620cb65191a2d8a69fcd3f1c1725bc2838970a4472154911878d0826214a911c855007e214a69ec9931a79362e7c48d8aa2d345a4911878c9e673b3c3ca87070f1e323479992851c163b3c3ca87070f1e323479992850e0a1bf46204f339d9e1c1437e92911af61e541e48f33060632348ed8dc90cf6356c3c182010f0a37f47eb874b1c2a32d476f8cc9224233f2664ccc91996322a6e4c089191a3b3c9488795060635ec1e487050dfa3ccc6808dc91b7e3f5c6ad8e150f063b7c9414dc99d9e4a443828d7b0f2a0f2479986fd1b9202246808303191a49d42988e151bba3b7c9418782a3b71aa439991db0ef21cb49384f3399ba1c343988ef30d6e1dd28edc6651e0948ee3998cfc9883022462092749d9f3b3c646929124761e541818f2b86be38aa91dcecf24763234948879506063cac7154ecf9d9e06a43ca8ce10f1e1c0c9488613191a04ac0c88d4123b61dfc91d867b06063ccc62b845d1ae63d2a767c79524760f4433d92910606453c62b874b1d9e3ccc2c290369e673634203878f0efe1a747994ecf991a48ec8ed877f080e35cc2945239a2ce48e43c252679d1e1c7291dcc8d252248ec9338795060638ac620cc411fad499e91d8c8d25221e541818f7b1c560d7c93387350ea1499e93387952522323491d83031c560d7c0448ecf0f05499e3ca9291191a48ec1818e2b0112476c3bf8fd724ce39940608deb0a5233946b9523b81124a443ca83d1247606a490087351ab61d4435f8e6523d21c72900c79507a248ec0d481ad034e0f4c9488303011232343c192010f1e017c78484b123fa0304064867d24161d345dd871ca403323494887950606480470a8783247606a404487030d3a43ec7478ea11e6641540c1877f1842073427a81b1206e47f48ee52018f061e541e8923b035206b40d3929101120f4c1818c8d0e5a0da4900878f00be3c2486284b10f1a19d43188d5d0e9e2eee3b586cca403022437d870324e948ee3ca9291060632348ed877f247633843c7869d011241546df87951cb649dc7a68bcd1c4a30847eb8e14a4771e541e88089191a48ec6ad8e6501823f446f58528a4771e541e883c925220c0c0448c8d0f0648ec3c7805f1e12480407b819509622eec8d58e151dbe07d43c28bd920d242e62e785ee97b31e3c6bd82091c7e2f642bf874aa35748ec3c7879503923f7a91dc783191a476c3bf929101122dbc3ca83c921420f445c18b8f1b5a42dc7c08f7f07a60c0c34e927720aa027491d8fd11c2a3084294840d23bb102c8ee4f558e661d3291dc783247627244cc8f551a7e1c0c37d9215132626a44a491ab0d3a24846998d9d12f6263c4d289c51cae282c47680890efe) (q (ReplayFast.packedGroup 6 0xbc3bf530ba5ae08a485152a782aa4a9a984c42f20b94c1e386910d0e3545b601d80c4a14342dc850916c9aeb1e3c6228c4b1ae93e1620f8f84a1e332348785305a5721e1a96ccbfd17f237ac5e64baf975e1e52745ce8b0f2938e671c92d90f01442e86c85d322154c0e1e88e7ca5ff350497f5301835236c297fce3901d6417297ecdc103314bee6e782f720b94be6646870721c61e3a97bcac524962b0a97acfcf0f194bce64692849ff7017c750529fa53e1e52871d0e30f293cd6646928ea53f0d54871c2f51c553c2e3ca8f0b0fd24a3a93bd2d70bca35ec8314c1b98364b7493b8bff018147d67478deca5c30b4c5e84c159bd64acc60a8bc5018130566f592b3018230547dd5277a5ba2f32976c78702264ae2974c72d25d21e1c97684d524ee4b843c752778f021e541aa9284a5c31cb4974878725da137426a878101121e5496b85851d3238ac97082fd0f0e35a42e98783204a49dc06492dd0efd379639d8dde9d3332349734f4b8f06446c39a8de30ef1435e1cc90d6a30b0304064809d1c3d45562058528a5db1e5497487870e52161c2c2872d09ba13543c092d701124bb470e8d690f06173c7918785039a3f548aa878d230a461c95a809d204a350471282fd20a240b4060824f1bd63d2a8aac6750a62469c29491550816476409f877ea28733ec81280a922354b863c0879505e241546108e16a5db4ba43c384d525d9435676f8e16a5db1cb43c080890f0e04ac0e68f231ad13f860178f399e723f82974d2e902261cac394857f0e5a4bb464690d5251e38ac970878122861e0c8318d7b1d323d247d88cf10d4a1dac6ee8de49d3335ec3c1878521163a6474e514382264bb464687950e5a435471592e10f024a3c974872b0afe49148318d7b04021e148d78e3ea1ab435497681130f2a1ca42c283d122861e0476792910dfa47d436086c3203a14c43a691a70e3a1e0c3b68761221206bc6aa5143a1aa1e541e983d125da3234089872b0e52161c2bf84d109a6202c948914318ae356c3a691a70f061ccc86390e31af6088c94f8201214a420c3c291051e69438e3ca872b0b0e1614396871d21f63574294853123fa18dc313878f0f1a314487190831a8248446ec82ed1c2e480e60e90529bb31e0c81292b7230e2f2c761521185a2025417c914ca1c71e0c7c88785035e357c28c916b22ca33f28a1c4d125da044c40592910996435439585870cea19943628e650f1a40b43bf871d224e465420d9143210543569768c8d25d21e54089872b0e52161c86a83c907a2438c76781a902561e0483481970322202c6bd8d412106484494f87430d761dd294fcd5b0e9a1e0c3998201253d48466bd8e8f17b208043c2921123461d843a650e38f2a044c97490d507a24bb439587290b0e16142bf86fd23ea340487187811e6606a483450e38226134c26590e30d8a36fc38e8e790e221c3c3bf8fe50852416429391951bb241f2871cd5b0e9a469c3c18733220a08040d7906902ba358a882c7851bfa3e44852880f213547d666e8c570d8a3bca86ac11325d24ae2718ce31040242a2977c6751cca1e3401d80c2a2c740843cc86ab0ee94bb6974872d25da1e0c8b192ef21a9458e3ca8113248a0f443a290631af61c6c35e8ee5251e1de286ad0d522c61d32922c3c92489458e976878325d21e54089872b0e52161c2c2857f0e5a458c106820123ea441279acd4122a20652882c7310f2a1ca42c287231d1e1c2c3b08ee5207a44248828530a3eb088c3918e8f0ec24ae48fa5163a2c61ccc39b8783022641a480f87230e361e34388870f1d1e1c2c316878f1e6a13447e790e3230e0304901809d05da3892871d0e31ff645d2901c783237e461c8128d1719fa480c0d485309e6b1e0417f805f1e6a3a843bf8ffb21c5435686a8722a5db4ba43ca92ed1af64bca976d2e90f2a4bb4979c11325de418c978c3d11ab54bbe362871aa5db4bb43c7862d0e354bb63ca872b0e5215fc39692ed0f024bbc76f92f11e161fa483052f187a2356c362871aa5df1c8c38d86bd1f621e148458e3f1f5e46bc1068e9ca5db1e54089857f01120bfc1aa8f0900be385c25380f71dbe07ac71f52eb8c5a1c6a8dad1b50f194ba6974808909aa1e02974c795022613543c08f090f1e4ba43838ecea5d31e043ca8f090f1e4b9e316871a9d5b1e541e98eaca1e343c438d52e586aa1e3a971c09f22352f360648c0f17994b8696c9290a5bf3c1c71252dd805e37ac29452db8f0238e48ee4eb9991a3ae28cdd257233534fe69f89aa98ef34fc4d44d339a6631da96cc3030f294b5e084878109ae044c3c351d388aa474a944c7372511469638191a4a3ef47dc3c051558ba6455280dd01b0f014afe95f8780a3a302248e852a5a54a1dfa6b9cd730f014a36380928ca39702248e54fcf80763f3a8f2d1e50f0547ee20391faa29319bc8a451598b3a456286dc50721b5434e28390d29bd314346f45205a40a1dfa96ac72b20454b4e60c9060a5a30e541de52cf9ec63d7a966c7350ea94b2e3bf842b1e954436381910ca59318b438d87031d1e43ea805cac71592402c5624f8197062e3c7c050b185b242c43a552c785d60bcc81252c58e661d52961ccbd0ea139d63bf8463081639d2960cbb90f2d4afe231842b20b94af6096877e9eef49247bb878e985b135434e86ca9d47) (ReplayFast.packedGroup 6 0x18b46a58f5f26be38e496b8ea09b2b2b2c5598ae31b294d8616793609daf1c6c7e491a50a554d06483912f268139061ad833704a20d4409d8e4097a71dfc5e98ed6a6c3093471b535f8c5a48b46b78667228d39763678f03199e33f2620c5cf1b821e127afcde1245a11e43694df3a65237ca5efcbdd17be3d7a9a8d3511acd445e88b87869f7702047dd4fefa0e22af455c8ad115c22ed46868fef18822c1c97b8e5ca6bb19d43a5535b9bda33f29accf0f213d3bc63828ef0a1ff43fc6b153578e6e1d3a63bc6750e954a765a2904d1b55355e6ab89829b2b2b1c6d5d0711b55492626a85ee9b572b7c6d54d439a861e0a910d2210f19394e69f8e5324921e146ca929d1391492669f91671ca534fe6998d3f131e49243c18c771e7b44f44cc52499a6634fc7a8898e9eef3ddc3c692491e7a1e3a729c9c31ca54d5628593538e5216226b6c6a91ad9371e02d8dc69a6734cc77fc94b25ae2522860d071158a2af4567878d227e28448608c41154a2b846cf8bb520023fbc8068b07143236145038add1b462b2c4dd8ab7136626c48968efea51713f46f94f3d9e7a4a2c3bf535197a633ea9a7cf8f19fd45868b0877ea69b37747d78cf70e413b9e3c080871dcd4d2e33a874aa6931cb48304fa789e63e9a73ac77f0a0639d29a3c7850ace3e4471f53458ad24a529a1c10b05ee37e29a0c4a10f094cfe8b389baa4972af45678ad11586492c55b4c95992a1e5299ec35525094cee1a98dc0a55317ec9545071960a18dc5814bdb827e2f6c83853398a62321c2c953378e5241ba754c79507a63aa4088862d0f1e0bd41aa929f0e5a18c431b878d226a1dfc2818e6b0b121e046a58f08a66b46fc8124fdd867a4cb2999c6290f194cc699481cca327323494751c5a4aa1e32754cea90f2933a63c28ce9235e47126b5d21121893aa675486c71fae18b494f878e9d530f4c3ca4bd79e5e1e0a846c42b25c9456e8ad908d19f94cb6318878c9bef1e046a58df69887310c776514d85a20bec8a64bc1820a36fa908c369242139765598d85159a2b72732c39320c1476e2c091daa487490c3c34e638cf2398a8c6c20d2319450606091410185463e3c0869d26114b063c78eed1db60a5c9605329a6521e048c78787020a39926f2c78319b63792656cf1719594c961cc8f12995b0e6475d4e6586be072c396874b0cf619d43c68e651f9e0302994c1cb265232b433d8e65018219d47e7878c995b0d7c6565329a6520d7c656c72d0e954c7e76f83931c7d4ca699492d7263e1e3c8c7878706be07140e4836903960d9c39681050cea19943c68cad264a495c3bf82470cf6044473280311cba35c40628d41179e41748ae8e3d1a2e33ec6098e34a64b32b43c783550f0e19d43c68665020a4b5c8ba84630a0619bc7df8cc923ba064c0c8878502e2088499285310b421d42656c787195a19d43c68bc122ee33242d08750978345d43c74cad8cca4cbc6568e390cea1e3408292d70f1e2f049968ee90b2a33247c884fd0efe016c5eb4bc19c7219d43c6878f1a822f04214877f006235c25e0c7830f1e0d540c981911aea08845e08be9236e44ac7548e3a97af1e3c1aa819303222fa45e082211aea1e149928e110a0644ac3bf8bd7048e44d414b8d6aa6534b5c98f878f231e1e1c1af81c503920da40e583670e5a4ca48c981050cea32b43c68665265e4cc49998ee91a824cac0d48fdca6671e0c6658f9119fa1e14687849304023aec1cb83991e2a33ec87f8d5ea6631cd43a8532f8d2a38f2996c57d20354cae6a08429219b43346b8519386be1cb43a55329a5ae4c7c3c7918f0f0e0d7c0e4836903961cb43a5932903520d5492c919303214ca696b81050cea495c3c6877f006a091c6b88e5d1a82417422d81111cca45b43328bcf22ba38f471a8d1723e140b696b90b18c5a1b2a98fd31f231e42c298bc4f30a0a3a3c87d50b18f0e041498d862d0e354c9676e8fe2a63f0d7c98f918f06d2072c39693250b06116c234845708c61a7485891471cca199433a8e3d0f1a345c98b90250f061cd43a850b18efe1e1c08892dd21620302992c69d263e3a4c95f877f264a1cb41af918f0f0e0444990902d0e964c9e33a878ca64b0d7c396862d1e061b3c3a5875119a219bc67e8c750b2a13cc2828e02a647080439a8782a64319ec3a5531f86be072c396931f25ae36fc3a5531f86be072c396874b238614a47c590faa3874b5c23f8deb23853bfe0b68cfea05b0b548164fe38f06358c78a8e130a61423e6b387ab211d4c5e062918700624b5c95f877ea31f0d7c396874b231e1e0c98b835f038a0da40e5872d0cf619d4332866f0f1a3f8c96b8eff1dba36c49858ec304661e048128d171c7a45fc74990930f1e38e41aa8f12a63b362c3c74fe39cca3f8a98dc7071d9d463e1af872d0e6a1d4298cc7510b4a14c298bc35f262e3bfc96b83690e5a4c642f790d70b9e1e1476e92aca633174c2f7531787560d7c1b481cb0e5a4c5c98c918f204a1e0c2e985ef26361e347f180b7179a135482a4fe3818240b401d8deb1fc61dfa98dc6750e954c6686b8c210bde135482a531786be1cb433d874aa28706a484f50179eb6405a971d02525c6450a98ac7350e9d4c4e3c190251d854c4627e92dca61f00bc060530b820a36ca77fc22925ae3bfc98587850bc608643c1530d88c6))) (q (ReplayFast.packedGroup 6 0x2acc55d8ad1159636ae5638daaa44b48943bf53a18c621c6a6edc4dd1ec1405e80b8cfe9ec3174c2f74c4fa70639227a0cf41189e3d829c8c759272146f67cd877ea723176c7a35217814a485a8edc4fd0b112eee1e8874d07a618c45dd91daa39b473401d939100fa4ada918c08b204934366478ef89b033604686923115c14c3e2b88784996f35047765377a7221e328e6cbf717f2022c8e651e3a3c633f4469847711a9386e70d8786a52f26ec6bf4ff19aa21dfa9d7ce1b0f0d476e318871ca72f18c438e4ffba70a3b52903cc371c69398e7318675240d4a8e27b92a29c6f37d471b535d8cd63d526cfd08b207a3e928d8c1af25114e2e6468722a73f4e7c8004fc1826a3f029d6cbf527594e760b081909c6f38dc3ca4fef8cea1d5271bce371fde1e0c97886750f1a398c0828d4b1f9e03027f7ce3707a604147f784b3095e118c9ce938b23621dfc731878d1a2e488a7f7ce37020a3fbc1e88d4b1faa367c3c6935d18ed367e7e7918701820b44812535d8e52160471b81051fde08049ae906907a60f446a58d5d203e19d43858c8d25e21d348d38d9f0ed638e47fd905503e635546af815d0a614d7671b83d307a204146a5935d272e4e7473191daa6bb4d743a5878d1cc64eba9cbcd4b1fde38dc9cb81051faa08042c085ef1fe24bc48d392970f1a3f3c06082d11bb14a5e71b8d4b0b0204147f793970bde3fc48d383d10e9a1ca47ea8d5d203e1dac3858c8d252e385c82a8ea103e6015c6aa877f081614d29cbc201020a173c9cb878d26ee4eba9cbc3d11aba19d49cb4e379c6e32dc70e87829c6f12bc6d84cb79b6632dc1c58fef1a963f5406091e71bd647f47e782fd1c6e4c3c6df878d0f1e18c48de4cb79b6632dc2578db0996f32dc70e8782996f32dc7f78d4b0f0e4d743c68d691bb6173c9bb8fcf018132de65b8e1d0f054dde7ea82d10592455c1d39376996f352c784878f1d3216047f78fd51b6238746b48ddb1fe2469c3a6876f252e41547508e1703e6015c1cb8ec30efe3f8c8128e5b05a243d294bc2fd208640948c3878c9ff7385c7fd8eb52719482e60c8c2124153cc667e92a11e61470e65d8cfca667398c16d93330da53fbe3ca8fef0f0e04141e991c3096612bc8c5878d1a96118c9ce877f1cc600c406051c38f0a1e547f7878707a20f4c8e183c91a960414784878f0c5a1e1496490fb0e364c6c7c59297197232dc9d08df71f4238e49294cb79dca352c65b8ff11b3e1d328e1c787020a352c6bd85db0f0641a40d681a71dca470c74d878f05fe3c2402f84b301ee462c3c69187272a431274dc10521f61db43a68f8b1cc63a6c81b51c39a9612bc784878f21f61db43a68f8b238640da65bce39196e1b046fb8d6f0e661d3c86a91c69fdf1e142e787951a963fbc11983d107a6492485c8f090f1e4b9c96490fb26364a5c2c08ff10e9a1ccc86387611f4235ba7f8cdbf238614a26cfc743218d3fbe3c285cf1ad14dce908878c9fcf4b243c74d919a7e395c9b5935f1f12364477f898b134e26fc6d0936d144623b47a08d8f1fce268c4dd8da326e6287c7fe900f1b0e4d9c724901314363ffc8018d4d26d23fbc9b88d9f200240347f8923314514ebe7e780c09a6f00c469b5281a5021e0a9d6c2cb23cd4eae33b8f28a7531e3c575921d1fdd4e9e6c88efe98d731a463590a4a38f3e848e353a59e1e08ac84f53a39faa473288cc77f007637ac88c878ca74318b48a3922d0cca35ba9cfd00d137635fc50c530fa3f21e34318838b1b7e4c3a9cec4b3095e375c8d8539b8e6a1de2698c6751a61493e1cb924ea7331ccc3a653978eda1d329cacbf7180e453297ec333067234f497e53939a96141c4039160a723461c04e91cca1471e1c2e990a2a71f39843ef8e8899833c3c2e78ec303721e12821cdd5271942062fa90812086330467e538d9c720bdc369538b88ae11a425993899bc2497a7fdc2ff1ff54e1e7918f630b214e1616582d31e2d35b66b686cca6cb37bc8f34f39979e423a9a1cd2126863fca91fd23f1a054c3e9878f39018136166c29364a707363c7f34df588ba1dfc6fa878f00b2116c6a593830f2a0bfc0828ea09a6318c4698874ca70737d43c7845b1a961e546d98f08a70337f484d537f806a35429bec2551c6d4b3e9678784a6f738543fc8f129fb3137485c4fbd99e23ef29bbc78526ee3f62617cc2f208d4de633d9146a3af4dcc8eb9370a6ef06e467d500ba14e2f9475d50b59b3e4dc455c8d22a53734046e6929aa1671dfc85990b5001e004c3cb4d239a462b348058dab95c634346d553759a9a4da285dc9b322a226c26bfcda326e543066a68d9f26d2430294bc4f3252d382e6cf93709b37093482850c1a6e23fba9a0d341120937e68009007149a3fcc8b393439c92404a847d08f0efd37d63ca8df505ee4d0c6d98df89eef3ddc860500b9eee402a77fceff1b3544fe89f8eff1c15366677f8d989b1f3bfc6c74d1f9eee347a691cf771a453fc689f8eff1fe141c68388d7e9f0f3bfc7c34d2d9eee34b2809d13f2025394e729913f2175394689f8e531ca14dce89f8a06a6e33ddc5524d3f9a7e270a699cd3313214dbe69f89c4a6db44fc504536ba27e282a9b4cf77154d4d9e7bb8aa8a6cb41c45835363a0e22c229afcd33131d3d7e396835f0b2142865b790a09beb37d422d846108a6) (q (ReplayFast.packedGroup 6 0xdc47c15429835e38eaa13c45b248132de7748e93196d50966eb8e3ca84738e417f9256a8431e0434e915ca83f1e0428484292036164a7f0cfe10f1d507639687550e961ccc39a838706ba33f43c18d1723cd506e6688cd50ef13dc6395866f1ee150663c08e7f20b9505e71c8e2aa1831e549948c94a48f199433792469bf31c443ba86b90e393fe68468bb0a10f421c62c911a9763350421481909aeb1e3c6258d751762413c14b829b0f2d3fde2b88592a6df241c8be8904a39f19c48e7523f84aa02448234e0f9b124e9c4c589a11376383c8b39383247e1e126d5cabb15662b3c6d54de78f02123c6f3535fa6be36249d3898b134227049b78a211f1a369450e90051fee3e846bf8a19201a3fe46fc90c0a82b0954a09c09120a150465668acb25ee2aca972ce390d3a4b9478954098d365022a07d0d30b1550363c090930d3642d2a05c75b1c7d50263368f28a2af0bb41de4f9f9c723b7c70c4e319c621e1293fc78524fe3e7c8ab54058d9a1aa43c28e8d1c7a50127e9c4571fa611a4088922ca2af3e448ab5407a57a362aa02d27f1f3e12448ab5071805e04b40b34f7f9efe2b6483851859a96116c8c252bd88564af2a01c5090b2550063c381a920cd397e1c882ed1cbd42d63c08cfd0d2a47729a1c785149e459c9a150079a42401c85a53ff9c5632549fece990f1d30b63168c2c9ff71e3c14c8ffaa7f71e541aa82f51c2946d620791b4a49f493c3c24ffb8f1e0bd489a4df9a00237e4527923f27054fe604a9024a7ef0d7c3ca4dd587aa044412053f5997e46427eac2491d293dbe02d8f6ea4972af4925534f86624d3a70dc79507a2386a7dbc3311f6d396e8ba878ca7c3173c26a85eea7734f4c9dc5089a61635a471490890f2a4f8472d872d06ba3f549fa4e5b8f2a38ac94282f124fa1e3c8e692ef0f1a396c6ea877f1fc24fda9f0d30b1ad238a4844879527c21cb41ae8fd527eb173c3c253e1a61638a484487951c56418493e93e10f0a4fd429493f923fe4aca8abc57120f54fae9c282cb27d53f563ca91891faa4eb48f391571c723fea9fcd1d70efe4b749fbc08701914fd62818fd11f5a1dfc0bd81f5010e3b529f8c2d10f6a0b2481293f0a7e71f248b653f19d3e0322709ce131ac94fbe1ef906ca463030491880c2a7db43fc74f53eb9d3e41529f4cefb03ea06529f3c1f31df54f96646871aa7c737ac24080c0a7c3173c6b453bd81ce0652909c785242643b49de8196a7bf1cac3aa53db85ee4f6a7f3c3551fcd3e8e2798fa2a7bb17342f753db9c720bfc75a86cea6b715a42b58e8f26b54f660b78f3aa7af3e642b393d5a5d216529e9c72d26521622891d1231d1d4f46994858ea79f18ac38d4d53880e103c3bf878d006e354a9e6c9bb2706268a620c37118814d8604c9360a7971cb49948d60a6b31e0c9ac8fe2a79313742e985eea78f06e475d4ea79bc23a9c36653c58a0e140c69b533b80be4cea883c50702561622840cd4b01121622815c2db20553fee33e82d905b63fec3c68d4100ae017c7b4877f0f1e11ac84051899a9602248c45081a66618a48fd845921013da602b8f69220d47de31286ce989f40347f68a2b20263d4462752418ade49029cbc70d272d4cee99d91f6a78718b436753c19a36370299dc08b05f63a82930c05f24c234f499d51f7a3ee3c5c03e8ed4a77f049c09d8cfea77b141c0958592a1db15bc2b890ec9af313cc99c4d859f161c8a838d07115ba2d1c6c28d78a6ef3f549bb53bb9e1e08ac6b4533b80be066499d8190a77316242ca8089025640fc0e65217a42e1e0a9dbd3ab0f194ed60689056a767140c74553b18062354286ac51b080214ca6b7d0a70fbe41d28ebc503081614a26d6c78d00be015c3c78dad0efd306e76a8c1b1d413d8e7b187849b474a843a5529d807603026e1c5071b8536b6315917aa14342846d650b7a16e36b277fc9bf26dd423e4c58d3297ab2f548474da78cfa369a9b6c785035e080465652d186964b42979d2f30e0e1e3a7dbc2c71f6d4dae69b878ea6d3022493e9186a6cf3d3c2985325a04a49f49924c2198423c4a88cc02f223141162029044a6b308049ac4e5781a2301a6d3c637061a1b2a69bcd370efd3e0e0ac8d62a0e341c47c1536fa6de369a69fcd3f1cad4dc69b78e569a6734cc4d34d979a6626929afd35f1349363e6c78d96a01340249b84d279a4e4d9a692cd2526d1369e6d3936a9caf395c9b54da59b4a4db26d0cda126d9364e6c98efe9d3b3a743c24bd38bde418a8d8c201236133066608782a5df19ec9774f6da5ae3db2731c67b1cc54cce16c93329bcb335c6f24e6587923992922d2450f0d39a62838e68a71f4e3c3c1537ba6f61e525e3cbc717a54b665e392d8a29b022c8a64f0b8e5a3c2a784cf090f01452623591489ef738e47bd4f358e5a3cd26a6c7030e353656646871ea08b108c822520d8f1a2b149068d94a52f28644d092969b0f394c69f8e5726d628848088d2d1a6626944df8da126da28747fe900f1b0e4d9c80290031a9a4da455e8ff5159e3604613912d1aae2adc4c58acb13422b8c94e89bb158e368c8eb8ab2a4972b3c9258ac4a1db37848764fb59bc633447da9084a18b3f948365395a5ae041484f4e9b8a0e04ac29652538cf6356a9b1c7310e992ed65da93629f43361c9b3529383220d449494df79572) (ReplayFast.packedGroup 6 0x46ae77287949f3b1e542838231044a08bc7ce85030a0a13cc3bf91ab07263b9473293491e2643ac60186311d1e1e3487d878f1c8a016c67d807f1a6d2f2e5e58bd4a357140c3bf87951f161c8c38e90fb23561e3c02d8feb1da63ae467d8d0f1b2a1cb43958f351ef6438c26a8de11f7245127cecbfb0f2a140c28284f30efe3e747c587230e3a43ec3c78eaf1b2b1d2c7e3867d0cf61e0c31892230f193abe28387951f1646ac27e85030efe016c0c9863717f62fd49a48f3503e23abc3c186310f1a3f3c1648247204a38cc6088ec29f3b0e4c7ce8ee526913e763a5875121d61b143b88bd2990332043ca82310c5a1e3c75a872d192932063ca822f210232049e98df503523e727a6c0c10c623f3c3c65291a24603045f7c67d17dd3e7629491231f3932063ca82310c5a1e3c75a8c949f3b4aac5f780c0a1470e1c3a551239bd605942944d43841a0814a214e1d9c3a04143c187350eaa46246df4e1d9c3a1e0a70dc7290ea13f366808fcd26a5499e02b80871d4137eea1e87870f2a37ec3c18735078a40c4a2183930ea241bc3c185d317b2499a6fdd43d0f0e1e0c2e987351bf61ca43958e1b0d524d6c84f86bd1a861c2c38e53159706428270dcdfb0e5250f43c387830ba61cd43ba8bd91d1d37eea1e87870f06174c84f8dfb287a1e1c3c185d30e6a38dc70d8f7120624c5433286bb26b61dd4891858c9c37386c3c14dfb8f0650f43c385d320661e540448dfb21464b5c26e8f090f1e18b47e3838b1f3a44648fe50a38f0650f48514dfba5d2428aa1ec7950f060f44a1e8dfb020a320497885850f061cd4818867d0cf619d435c86b50f1a4a447a687250e163652640c78307920f447b88de10ad638dca1e87350b2632046ad86b90e393206386870b0ece1dcc640927a9bf71e0c71b83d10e6a40c46fd8fa921a2337c3c1943d07a21cd481885851b2a02245e092f09b2b40743c14dfba1a21e0ca1e83c91e5e3b7c8378dfb25d24f6c6ca8e169bf738dc7d38782a1a31e0ca1e83c907a21cd48188e8f1e5e3b7c8378e8f0e3931ae3ab8f2ea0df18b475a878f06aa385a95dc70b0e461c7467986b91e5d3c5e3968f16a887510c96b87830f0a041495d536185fa4d828f2cd4b0112164a60dd31b0efe015c60d54438f061e142ed8783288647948378c6aa63747ec2944c6b8f0a159c2ca908b214a31ac66a92a10e6a1d528f2d06f0f0647943ca94430f0a159c396872b267a1e3c98d85cd21a2422c852862d1c3233546fd8f6b0e7a1d0c67e8eb718d24f5a6fdcde318da4a849c6531b8f06510c8f2872d267a1e3c39487852636407437d92eaa6374c6c832506fa0de1e0ca2187851bf64794396933d0f1e42743c187850ace4c142ed873517b24e446ef533da67a1e52982d3050f061e14a2191e5213a41bc9a687950ace33dc75a8f671e1a37946fe915120ca3c3474c8f9927ba35a488c8197032a4d246a58d9304260844091812f02b6058c029804f1b5a0e3c1e083bf202d3d9e7b385cd1e4133de8f28e2d191a18b438d53058f061e1484e9443269a1e54982901d19ee152467c8f5d0e4e18b43c7534da636407467b8cf90e454c1629f9434a63706a4711506fa3ca41bc3c7909d0f06510c98d93050a6218b49a6531ba3ca41bc3c7862d0f061e142e68d6926361c6a84ec78323ca510c3c2909d20de44543c7506f8f2a0bfc86051158e5237a4381877f222a41bc04b8057026a1e341298031208d427639485670b214f569ea8592a3cb510c3c287831c6e47949eb92baa3cb38dc3ca94430f061e142b383d123ca3dc439a9031213a3ebc2a78ecf0b2542763c183c925e21e143c185db22361cd4332921918da42743ac8d429f5f0f4439a90311f5e49d4392544b9bea3e62a24ccd919be4852a08cab928213e5e6b38c0f1f2e0322a23c1a91d214e467479390a887510c7c5871ca23300ec9939118a887510c3ca4eb585fe3ad26bac6310f19510e31b86310c5a1e343c782ff288549fe22b927ea6db2fec9b6534199464d029afc78709ba36c26b9c4d50f02021c96b8d730f294aae23d867d1a964aaa6bbc78f0efe09646bb4e0f9c1e4d7a6c3cc231b0d50166eb9404988b31146ba527f994a49fa7f5cfeb0f014db65fb936ca76b4ed43c0523fa47e1dfa99dd33b0f014b4617692d09983174c66053e3a5ae4f8aa22c72d251d4eb65fd93ac9ccb39943ca4da98cfa36a29a0cca72681510ea1585030efd49d61e883c90bb6356c35c9274a3cb1e0c2b391e49c47388c3c354419ea2423a9dac2f1276939f63c384d51cf950fe6bd85cf20cd50f61e88c4e99173e44645543b8b12320c2c754398efe13ec2ca8c8f20b150be8c491fd0181364e96b867d0906030260bd0972092305c7cb5341a6824dbc3c04d899b124e9c6c9942f124150de6828cfaa86b13f480e4df588b637d282bc331066e37026facdf50f012efe1c5867d0e954f368028fff145628647a893cd1afd4ea669f8e511b1e34cc4df8da11446404469689a1137635fc50f8ffd201e3e8485f9297143240047ff8e0b20064dd455c93a928222efc79d8daa9e2f4ca42c64feba56a02647f58f1705e2415aa19c6751e5147de35591f6a86302ec05c9094989f1cd43a852979b1e4a5c627542fa6de340a78dc6271e3531c6638922ca85b098483b542b8f1e0d5489a4f838f06))))) (q (q (q (ReplayFast.packedGroup 6 0x323438d529ba5363f9c1e89007020a4a143c782ff267a017c789872d03d6462407b5285a5364b2260dcf8b0e394a6e1e89007040235ec5ec4cd999be336480e8782a21f443c94d82db203e1e327eac03b1faa408a94dd29b221e4e843c68fcf183637d427e93d298370414060872d23114a6e1e8910f0e36353c75a878f06aa38aa887c3d10e0e1e3c646910f25e60d7c39686fd0e0a401c6a18d7b25363374880529b9af64424100929b0f053ce604380571da948be0b88f249d7b08141c98ebca3ef1a743c191f70d9e48bc7a78de10ad64a529a2c7830a1e4d126d2c4f325913fee3c783551ff54cfe99f8da4a75b4eb48f38cfb0cfa35d416c8d0f1bc21b4a6b6c4070a5147ae399877c9f971cdc1b6874ca29f506c8d94c818f0e08141e49066a34b0f4c7044c8b99161e128b4d1690efd4ffe9318784a5cb3b74956525387a2494a638c77f0d3a10ac3168c70a61f4654247917097f71e547728bfb07324b4c70a93a51d963aea992d3f124614ef60fa93bca5c34b840604dbd8c621e543c283d10d9a3a34248874d0ec61dbc71f4cbd8f0a159c2ed8e3e99cf1e541e8867d05a60b2c80387810f2a0f447eb92d70d963a3471c8f7b1a1e115c7898cfb07321e142b8858e98171cbc811513f992a1e3a727ce4f0f05401e0828fd69fff1bf494c4e498cf642c26cccd3f1f124e9c6818d8f1a6626fc6d08a231b32268c4dd8d7f143e3ff48078fa11ca240446968e492026286c7ff900326ea2af47fa924b252e401c6cc8e4920263fcc89f8f5114554726316869d1fa641727ebcfd704813446231877f1bea352c98880c0a3571e1c0d49066a5874b0c3a553d18e5a4f42948d3d521253ace6ea8d750d9537561ea8dd502223f5e9e79062a5f738e497d4f9d9a9637d489180c097df1cb45f753c998c21e626dac6271b6a1c729e7d3cf279208947ce81a90f2a14c49e78529090a11f4758877f1e321e347eb848104623acc948874d23561e1477287370f061e547158f7b0bde3c443b78ec3258e1b428d5c22f044a08c47ce81a90a624f3c758852908fa120478c878d0f2a12143bf8fd71d664a443c191230bde46ac7158f7d1ef6424c2db872b25b6460c16a92c71cf2032a8d5cee50f294a463bf91230f2a4a448d5878306e21dfc72087850e524764788924f1c764efc67f80af22c234448e4878ea5231e54720878325221e1439491d91e22358a948c5cf0bdd3ace7738eb3011e07347b185949faf1cb47eb8ee6a79f08bc11881a90f2a3e7489193cf0e5a2fbc772852925664a446058ce71dba1d2c3a8822518ee1e3439a87831bb2345c9508cbd0f0236f4992930e997b08bc11293cf0e5a339c63b878d1dba08c47ce91232522302c3ca875117de1cd46ec8d170f061d2c3378cbd1a96135492490d721e64b948bf918921254f3e67382311f3a08bc8918225279e1e3496993ff0cfa0b443a687371ab637629ffc23103524b4c9ff93cf0f1a3e7411791230a6208940608c05228237642e991a50e3632049248780a34b143c3ca85d327fe46943c782ff24921e029e7cce704623e740d4822f224614c4294879522aa43c43bf8e2b20c238e460c93cf2316453c26a8fcb0f014f3e94f8f1f0f1e1e0c9e7850f2349453e33e8bff1c7245543bf83070c624e848c5871d229e135467891eb010e1e02673c2311f3a06a411791230a521e546738d6d0f1a4554878877f1e7219f460d4f399c56418460c8fcb1e3a1e043c185d3249135b667382311f3a08bc8918795044a0b6c0608d6d0f023b946f88f391c56418460c8dd90ba649226b6c2311f3a06a4117912305b6030467382251902021c99e808b0e364f943bf878f0df63ce46f492d3203a3762673cf9d045e0e1c6734c1b8f2a0b646ba82db0f1a43c460d878109aa3ca4a0b8e8b08ae35b260dc52908161dfc3ca90f1010e306c61684d50f1e3ca494284b31d153d8e2b98f62a19f3b7c8674f39818238ac8308df118324502708c7850f0606bc5e3d24f26b1472674790fa982f1dfc6a0878f048e305c8e451d59ce238ac60c85d323a9384e7098782a76f398439b874d0cfa19ec9594db5993e1b3a672cc0f2569339e39693f721e73b9c2c48d4b22460302773cdf50b1139c67388794980718c43c64d7585b635d27cec22f044a08c40d48f9d18061e1477390f30c5a353476b84f30ffe1dfc6738ce51c061e34396874d25a619ec9118db4a1e73e743c2878f1d4242e2673d34b0c6219d467390f29d4335cc281877e9dcf19f43a5874d19ce140c27985810e561dfc701867d0e961cb43ca8ee5282e4ffc3168eb5060e1e3c6b9918323b94b4e3ca8ee525a64ffa5e9ce251ae9300e3c28c0317a60b6c3c686311f161c725e9c79517a61e04281877f1dce021c02b8ea11c7249f417e82f11d8a360c26e93b697a713542e78bd298071e143c194430b9a49243c04db5a8861e043c287830b9a49228d5c5cf0bdd3e7611882250f2a3e748d58db520c238ac60183990a0e18c475a878d0f022f1c2a988150f1e0be492485d30f06140c3bf8e4100b6064c70881f118823edc7618cfb178a3ce25e3cf8b0e4536d611782311f3a46ac3ca8507044a140c27984fd180618c43c692c90c6e1dfc1ad835d0f1e44d402d824707560bb40c98e111ae6415c5e990b91b6a174c67d8783178e4f1a601cf8b0e39) (q (ReplayFast.packedGroup 6 0x50f408291fd1dca14c46439339190a47949b490df1c2a0e649b6920b1dbe4ac2a17d2270f1a1e5479c83d11c6e4f4ca1e8105259247f4772878f05fe017c70a942f0cfa4fc4899923ca85f1e54964878f05fe50bc9188729247b3074747923ca44f3ce43ca83d10c6219d4899874d1c063ce491386311c6e041438d8ecf2671489e3ca86750c6238dc5dd90292297321c9ea4f398f2a30848c482ff0f1e369479c8edf2296489c3c18d5b1f8e1ca46728fa3a5764072913c79523120bdc67282ff0f1e369475a8c211c72041493e90070a524acc6bd871b0e3a19f4913876b0e99452e3ca9189229612042944f398f2a462417f878f1b4a308479c8fa30a5212048a54f398f2a1e0c7e38ee526913e8e3ca918905fe1e3c0828da524fa14a49598ee51a872fbc8304ce58f2a33946a183c9020a3f5a672c7950f0e33947d183930f0a173c6b44ce58f0e33943ca8f3905fe1e3c75a82f71c7249a417882fd1a9a1c6c37d8ed71bd61f24043807d0efe470467692b70f053e8e3ca8f391d6a0bfc3c78ce51dae37ac38d86fb191a35347d18783288637ec80e91c120c23f447d68d9f23de30c49e04fa38f0e1e5479c8eb505fe1e3c6728ed71bd60bdc71c926924fa4c943c38f390f2a49f475a82ff0f1e339476b8deb05ee38e493480c899cb1e5479c82ff0f1e3ad417b87871c7249a488c8ce507263e8c711927d264a0322711cf390f2a1e1c75a82f71c7249a417f878f223233941c98fa30e36323471482fd05e21e0c6fd8e23269243ac97091f9264d43ae3c387830ba64e528fcc78323f23f1a7d1c7870f2a3ad417b8e3924d20bfc3c7911919ca1c6c6468d4d05e2352c3e480e50112021c3bf850319da47343c18dfb1c4641849a48f171f463d8c875910d20ea0d6c9e04ce58f2a0bfc3c782f1288636cc93e91cd01923d966768f64a5c34b849a4874aa5c31e143ca92e1018233945e6907517de05fc83053258f9240b433e80c4a04f1e5409783510321321e2798c869aab35542984f399b661e548c487fb1e72409c70b93250e95371602b8dc4a04f1e541aa8e990f1d4e8e3ca8e2926be47449d14f398f2a0f148c4529b8f2a49bc80e878324fa4e3a617c52918a214c276ac08700ae3b52618cc31185d49e601880c499db33b43c64fe78276064a934c67b24d1437e9f880c0a42f1e1490b90dea7fb0d549fe4ead8d8a1d329a9c50526a54d9639191331d1d46263ca918906aa1e3c646862d0e35445e1008fd69c1b07c49894c87990e14c2851c67d2145367e0bd8faca31346240828db2a31338b43ca91891842367c3a551899c563c4c71691890f2a1e1c9928bef1c1a35a488b874b21ae4d943c14d9f9dca38b4992c67d0cf619d43c68fcf2312030299ed2a30f0935566438f169b3b36746aa8c210e963adc894878f0e9a1cd43c1872d06aa017c70a933d0e3a357431b8eef0f1a414c12392d9183a1dfc2948eb1020a37ac992533d98421d2c3968eb722661d3499e83551c2a3b7c1e487851f163a3c3b5876d0a6215bc6cf533d8e5a4cf2894cc210e961cb43a690fb0ed644a47728eac9aab36746aa90fb18421d3439a878304021d2c39687371d6e1e3c391871d191a18c470a878d07323e6c96c805f0efe14a47778eb1048604146f58dd89aab3084899870b0e9a1cdc7c585311aaa1cd43c18201200e38dc7884d9d98421d3439a87830e961cb439b8eb71b3a0f4c0d48ee51fa23854a1f82011fce1dac36691290c6249e27f3c783040206a47728fd121f6357493cc78f0f1a49e48a981f11fc550fe0d48785217250fc6bd810520d150fe08287851b3a06a41e48e3718421d2c395872d26c644cc75b90b91dca41a47e88e151dbe43b4a1f8f330b2550fe0d4871b0e4618b4385878f22123f7a6cecc210e9a1cd43c181a91b3a1e14a1f81050bde41926cec1051b39302e6f086b70c06302a6a4c0571a914b663c782ff0a063e2c3bf8e97285530861e88c2125b23f9c94d8785020a3ce481380f71a964cca813c1051fce308496c83d11c56015c3bf850327a6352c2319054a66738ac3968f2b0b1e15bc9644f39820a3f9c61092d907a238ac396878f00be462407b52d987a2308496c929b2886041471c82f705fe0bc475a878f1e7219f416d82cb26661e3467d86a51a1e409c695921e9e73041479c82ff0f1e4a6ca21927d1d6a36949438dd30f1a3f3c76b80cb080e3d92943c2ff0f1e3ce40828da525924a6ca21927d250a3b1495992869e730f4480382ff0f1e4a6ca21927d1d6a0bc46108fe70f0a35ec082944703523f449248fd91e7247343bf917b0cfa4204082911925de3df40614c2186aa1e3c3168c8d0e353f9e7f38c2106aa36943c74c219fce30849e78fd098430f4496c8c211fce141c94d9443020a4ae4281877f010e015c887935123fa2f3296cc2fd1bdd443e0438f8b1b061e34318871ca6a30b4c16580bf26a13f9e1e881051fce19f416d8d750f1a443c96c939d2572374a9cecdf527a63df296ccc8d0e35443e1e88fe705960b4c16d867d2536510c88781051b5a3b94610902519f63a7c96c80c90a5206a49ce50818e5a0d7484091e69fcf3f9c1e881052536510c3c293c71c5649f407280c701963f648919064a78f0f440828c212536510c1ae9025250a4f4a610c2f118414a166a58df5018d3f9e1aa878f0c5a) (ReplayFast.packedGroup 6 0x17c3c7862d009e38a479c81ab0fb21e1c1e7833d20aa4b5c3e480ff272a4e9489c85d30f0606e41bf911f1dd633ec81293f31cc21b3478086af2859447e8c4837f270a1e541e893610f0644ec79c833d0f0a3a640c3937b072e017c3c7862d009e06ac0d28f15223e33fc38e8f7504c6449282ad1890f2a0f443c393610f0a3a640c3937b073238a49c290551d3e022c02f878f0c5a013c79c81ab079e37ec1bf91cd204a137433d93a522861b342e986af1cc241dc83c82611e014e168c4879507a24d843c28e99030e4dec1cc839700be1e3c31680570efe3ce43c380e101c64e140f581f31bf60dfc88c9231019613748659025228643d42e991029d3346243ca83d126c21e143ca918907a238a477d933b1e721f6474c90f726f53a667728794a31346243ca8e990f1e0bfc1aa8e2d1c393a6679c8e990f0e06a49de4e999d32462470e87290f06174ca2187350f2a4d245ec90ce9c3b387479c53bd8f0e04148325189a3121e5417b8f3924fa4fcc17f878f05e238e49de92b91d6a40b475b911920ca137406180c9239a3a7c3c682cb21e24d2476353bd8f2a4ef471c82f724fa3ad46a193f30d95350e9de8f3903521e1c96b84dd1a854ef695c87951dca3c4a6a1cf3925721e5417f82f124fa3ad43c791cd22321e3406190f11a854ae699d8f390f2a462471c82f705fe0bc41d583ad0f1e49f495c878726c21e1471493f3277a1f647be8eb5205a446406180c901d23a7c0c982cb181a07a40f88d5b1d854fce79c867d0cea19ec97793f30f194ef63ca82f705fe1e3c1d683ab1c7240b47be8795075a4cec9de839724fa3ce417f878f05fa0bc476a91cd0efe1e348a490431bc2343c67d8fe1032a064481381e903e234f478a935f86ee07927f0c79505fe1e3c3148f3901d23f8406452b9a3121e5479c82f705fe1e3c1d682f11c724cec6a4862d020a1dfc95c9269239a33b299dd33b0f0e35a42e787850ba61e0c9af8db31c524de479c879527421e348e68bfd05e20e649da93a3031e385a99dc10526761e3483791d10f2a308499051d19e721e5461091d1253a19f43a5506fa0de1ca479c81a9020a41948348e371bf608043c2943f25464532a1fcf3903521e54082906920ca37ec1008089025636fc974943ea29b4de47478722a0df1e546109379020a3ce4396933b0f1a1c6c31b8eb51a9e3b94837878f1c56017c8a68dfb04563bb48298245183a311c8e690251e2a19ec936874ca6774e849bcd379267604143ca8c8d26761c1c3c782ff0aa638dc9e98e151dbe3ce41e88dfb0dfa1c140d48ce5272e41a46bd82011e664cf488053978f2a323499d87070f1e0bfc2a98e3727a6385479c8dfb0a9e08ac9dc872b272e1e346b9914d239a409426e8ddb1fb219ec2f7878521b23c446ce815b1c7535ce3ca8edf19ca345c1cc90d7224246ca9cbc79526761c1c3c785530aaa38dc9cb86751de22eec9ea8d731a194cee2a98e371e721e1c6b493611b6238a46fd878525ae4f54383878f2676029497791a71d814de69bc8e290f0e35a42e787850ba61e0c985935f191a3ce43ca92f30e5a42248e88c7726ed4de69bc8783275e041480391171e6635ec3c2928d22121c147ff51098e621d42946cc8d1e721e543968729288a38b4946910924fa1cc4977874ca75f30843ca53798f2a30847e3872d25e531be26e8c6f26f14116317904498df1dfc26e867b080e31ba6c3c9990f0628ac6c34f399e724ebc8a54ea18e52433a8a5cf390f0e47f43ca87832296462471c82f71d6a49a49f8c79505fe1e3c93e82f71c724c949f8514b9e721e1c6d8914b1b4a3a843c7514ba2963ce453e878726c2293c51589991c5224843c2912f1f124e9c6cb91671dfe26fc3c1923326be23b46818d8f13424cfc5118f8d201e3e849dd8db31b6239447f48d2d171e339481a8b8321421e547728e3719ae41349ea8f11190e493c964878f15d60bfc7848d7301121dfc508935323ae3f3450e8e8f0f1a2b1480287230e3a42fc8018ef119ea1b24777937513922b645a282451eed452e79c8db11c6e015c02f877f0f1e140c8a592c897eb1e545fa8bf717f2022c06092b50cfa38946d653618f0e173c6b450358f2a1fe41bf838b1e721e1c7728e371c521e1481a8bf505fa022c828937b072e4d843c691d71ed218c43bf8efb1fd61c7412d81f325ae3e2c9ac53618f2a0e5c17e8f390f0e022c8288e29229a4d8487a878f0efe3694964862d1dae45dc3008c8927c641b49ac8d4127cd40d63c28f390f2a3b943c18e29206a1e3c6d292e7259214c438186fb0a264a6c9c7937b0732409281ac7850f2a0bfc02f903526f607d40f981eb242d335e66b87951e721e1c672870d0e3a3ad48c493970f1a3374964878f0e46323402f8eef04864b647cd877f1d62336c80e863720a614c467791fd1c5240d460f8db125ae1b1435e91a70eea3c3c6ec53f18f2a0bfc178927d0f1e48c406493f11ec950be3c18201035e4c4a913d10d22213ce679c85070a0636947c5877f0f1e021c02c8d370e3a18c43c64f398f2a3ce41e88e37244e1e34a17867b22661d346c68ee51c063ac475a91bc9b1b321c9ea85930a521e546c691290f1d3f063e781cf090e3f040e6542f820a50bca1e867d190e47948fe80c0a87b1e5479c83d10e961cac3a68733285e489c3c68e3727a6))) (q (ReplayFast.packedGroup 6 0x1cdc97a874d0cf6492476e872d1dca19d43c68eb31f9e488460892111e46450411992d323aa3eec06251418f0a45045fd80c09b874cec1e88c2d1d664bd46e18ee527ee505ca19878d08ae11a42318fcf1fe248b29fbd33b1dca1cb49fb835b06f639ac6e3877e978f4ec43674dc7a6764ed461692491af64bd49e793e1270e13f48698dc70f1e50863169420a70f1e142e99387178d370e1e88eb3279e3b946e1838d1cd24f2c9d981911cb21dfa6e1d3b5267630b41e892490ba61e0c77293e10f0a35ec97a93cf06e20dcc6e1941728664174849878d21a646846ae8f232152310491b8137263935769da933b20ba35048498fab0b1231d43a4872b2289370e39693f706b63a2c6b08dc2985b04441e992f50bde35ec7eb4eb3a67619f497a85ef1af63acc3c78c2d07a632d60888fd69d672fbc75983d3253d3ace97a8eb30cfa1d2c3a68cb50bde1dbc3684cb5a6760d545f785ef0cfa38e47bd8cb51c2a0f4c86b876d0e66375c6ae8cfd0f1a343c7124eb3a67617bc6bd867d07a20b64616878f06aa3acc71c8f2b1aea339a759c5ef0cfa35ec75952f589aa4cea963d33b258e030c7628e7525e9393699d8ca91956393274cc3cf175d511ea238786a3134ed448f533b8f024ed69da862d26761e1c8c48e991bf63ce43ca92e71b4a4f949b092c921f61e14825877f19da44643a6874b0eda1dac3969395213e4e3470a84dd0732473288cd33b26c21e148c48795276a18b49f28f39223237ec33d93f127e6345c1cc92a11c2e15d48bc8dbea7e746246fd933b0f0e3ce49f980a5276a18b488c867b27e219f4825877f19da1c443878e371d3e47348128dbf1b26041c9ca872d208a1dcc2ec90511fca1b3c300861720d9412e99d93611c524ed479c862d223246246fd80871b7e1cb48258dc50cfa19d433d93f30f1a4fc46cd90249b8b4cec7148e990f2a1d343b6876b272a4e346e24dbf9d323ce43a587511b7e1db49ca533ba6763f7c8c493b50c5a38dc6a692610ade306c9ea533b9fbe04148c48dfb1e724cec0d487950f0a080483484d5225e35241d79266a25f293c99d89c90f0a459c69f8f3923123a646fd913d225e3e247ef810503521e54100906909aa24849d3908f137e3684511898b246613744768d032706268c4dd8d7f143e3ff48078ce5276a18b46a692611fa215a451590052006349c71b8c8327724ba45088a19201a4004692924b1ca2404468f8abd1fea36046478f6322322e3c5c190a107a62d14826877f1a5244747c390131fe6402455c8ced08162fd48e6920d195949869da8e8f21f53f469da91891fbe38dc6d293d49fbf4ed496491891bf63ce49da8795267618b488c81a91fbe3f4408292611d9e35243bf914907a638dc9f7867d0cf648c468b91a90aea164a9f7cfdf1e724cec0d49189276a1e543168fd124c235243bf914907a638dc36591470c26185c9f75261a76a18b438d4fdf9dca1e52855d07d1d1d4ed699d87950f1e4ed48558fdf0a0e0d5417f91891c6e498481393d31c29409e99d90ab0f2a3b7c7ef9027231238dc8838f38a04f3ce499d805f2156409c3ca8f5d0f0a1ca46dd872b05fe33948729099236646bc2508efaa4c346246fd8f3926761e543c793b521563d7402f835505fe49840a590ff27d20e640fa81f103d240cc08280f701163a7c812935ea1ff1e543c782ff26760d5470a93b521563f7c8c48e371cd142ae79c81a921554ed699d878f00be1e541aa82ff23123a646fd8f39276a3c3c2e985cf0f0a43fc0d487d9034a06ac71481931df603440f781f51c2a385c60393f326ae3b0a87fd3b50b9e1e1499d878f00be1e541aa82ff21fe4fb471493e8a7db4ed43c793ed02064cec3ca8fdf0a0e173c3c28f5d02d23ce493091891bf6174c787805f06aa0bfc71b8e151e2e3d8c75d8e5722554fb68c4933b0f2a3f7c1aa82ff1c6e4fb47348e14a7db46246fd8f390b9e1e1499d926102961e547ae85d31e1e017c17f90d703ea07c49f680f6a1ff46246fd8f390b9e1e1499d926102961e547ef85071eba174c787805f06aa0bfc71b82331cd23c4470a90ff21ae07d474f80f6a76b3ce43c381a91af604148344e99a31238dc99d8f3919ca1e541e887871d324ed43c782ff06aa017c6708fdf26f6409c28385891dbe1ca439591590f0a173c90951599e7246246fd933b0f2a3a649da878f1eba0bfc1aa937b1892017c8138f151fbe141c6708e370b260dfc1e893e922b240ca9dad3b523121e541e887871e7218b488c838b1bf60f3c71c927d24d24c9406153b5a3121e541e887871e7218b488c93b50bb2175c9b087851c520e2c6fd8e99079e38dc99d8ee50e36369487d92c926f61c3c3b9839927d2350402b877f229231bc91892d70d9e411430990c4a76b46243ca83d126c21e14714838b071237ec74c8f390f0e1fe49ca909f09ba030491880c301160bc41cc93b51fb638540c68166a0971e143ca82f10732034470a904b02fe35ba74cc7951d320bfc3c7938525ae4e549ed877321f54e169c287951d320bfc3c791891d6a0bc471c8f3907a21e1c1e78dfb223249a491853858716462274cd1890f2a0f449b087851c521e1c74c818726f60e649c2837d05a60b2c9f58cfb016633049ca5385a3123a6471b93851ed21e329c2d38523121e541e893610f0a3a640c3937b0732) (q (ReplayFast.packedGroup 6 0x1e146e1944725ae424c2dd8fd523ba41741e891ab1af606a40958ff90efe496c3c79407085e0d441a68be5011e07325f2c12b03322f9490d8cc70f063c540178166998f2f9490d81d1198e147c838525b9dbe39c2736d3b520b93f563378fd4a3d30d548f44fd5a676370c1e881a91c121a6ca2392d70d9618dc7ee862d0f1e35d479483550f1a51147ea4cbfa67631b41e887351b86511c96b87d91bc61de466a8cfd197e38248a394451cd9451e1aa91470f1d507e31686caa283370c833504f8c6e413a61acdc31c121b2a9b5d33b1a8210bc9b54d8ba676106c8ba4e2f8f2a4cec6e18e2ea80f501c99d53f5a76a4fd2614c2f306d238aaa10d3b528413d8671c8edf1e2537469da933b0f0a47747c8857b1c7d49269da905d21a61622697cddd1a5d42be9e992dd215d370e99d8dc324914ff61e981111fad30b662887989b874ed46e1878f185a17946bd8ee527fa4f3c6e882331ec2173c3c187851852362c61a91a70cfa19ec33a86650f1a3f3c06080c31a9607548a0809124221dfc2c9941f24b6406a6c5d33b1b1631dc39587291ba20f242e787850bca3d843c185d70bb20f4c1198dc30f1e30b46bd8ee527fa4f3c6b18c2b02c63844298852923b235942c992ab0e9a1ccca124d63a676358c6a5845708c634c43bf878d25ba45826b1d3b526761e0c7888d6302be49bc298870b0a421c8c38e8cf30dfa189c31a81910f3235047df8ee90d2a1adc247923b0ef931de6e885cf0466362c6e1878f185a17946bd8ee527fa4f3c3a8874b1dba31dc9c3876d0f1a0cec38e85290d7e4aac6ae4c298b9e1cb461493c3270d37466c58c2d1af64ff46e8872d18524ca49e187510b223d8c2cd8fe30b9e493a6e8d33b1dca30b46e1878f1b1635ec7eb81110bca4ff46e8918323161e3489d8d4b08c638f43bf91751a2e04040878fcf00b6091c6b8904902c614c486c8edd0b224c646b28ec10f062eb40ab91d5a04a0be496050d9a69238b486c85d305f24efc8ea8c39186a398289dd3b52676362c7728c2d1b861e3c6bd8fd7022217948c5878d27fa36d48c193cf2126417463c8c5b1aba4d2439590d90bae174c8ee917d0f0644ec87e85310a5231449e44d5da6764ed47df90930ea21d2c76e85890b2a468c8ba859b1aca1e1492b8c392071362e6bd8dd526763b941e88d8b1b861e3c6e885cf0ba630b42f28d7b27fa4f3c1c0918b0f1a0cdc7088d5d270e115c23487492289362e1c293fca7871cb41bc8edc9b874ff47728c2d0bca43ec6e1933b07a61dcc34e93c29b874cec2f28d7b279e370c4048d8b083e109c0b185310a52314465a90fb193636d4316879918fe1b3a6e1c5e51af632d47d9d33b276a3eca616cee5279e141c28184fd09e614143bf819100b61e3c74790fa9f671a743168fb2a7fb4ff499d8c2d1b863acc97a92491f0a1e3c64f8e4722ba3c8c3c68bb10efe016c8f4937f006a433438d8d4b0aa6442c39691750b11442e71c93cf2216059a791c6310cea1b343b7874c97634cec61692f51c8e4f3c64f915d1c723e143c792490076059c885872d265239aa885d153221638528aed3b52676391c64f92f5185a3e143c78eb3279e45743bf8bb108c641728aed3b523161e348f4937f22ba155438d4e47a676327c97a8c2d1f0a1e3c92493cf1c8e1dfc02d81911e464a0c7b9853118a2325c8dc4f23a67630b471c8c9f279e4bd46e18f231f0a1e3c723877f00b6066c0c892491d664a0c7aa82331a224f842e993d30f0a385487c81f102e24d627aad33b1c723dec86092c3265e16228dcd33b276a4f3c7c2878f0efe016c0c89249231617643c6803122c2352c6da94189c8f140c99d8c2d2492370c8bb8c97279e327c5d892f50a5210142008e470d2a1a6c2ec91b90cca3d528dcd33b276a33f48dc8de70f324084313871c9c8f4ed499d91831d4a41748ae91b90c4e45aa64fd33b25ea370c79192491af6141c64f86950d36391c86b92c3263233f47e281372172384286bd33b185a492464f8e391c8e141c97a8f231f0a1e3c6bd8eb3279e1cb47bd8e150466436486b85d30f064f843c291550efe04ec7f181f11e22344479251558a523ac48aa92b30f1a37ac81280c1181248446a58e9526a64ce47478e969c8f4cec6bd8f23025604b40ad877f1cce174c6b24c9fa67649246bd8f23193e04ac096815b0efe399c2e98d64993f4cec9da92f51d6630b46e192490bb2460c28385290a62325c6288c9f24ba457482f86270c6a45ac9508e470e95327e630933b1b6a462c3c6879908361dfc0188d510d9e1dcc38e4f85a76a4cec92493cf0c5a1a748ae86cf21a6362c63f92bd0a5214c464b8c510d563e12791d3b5267630b497a93cf24923b94791878f0c5a43ec34e915d0d9e326c64f90d31b1631fc7c292bd185d3c8e97a90b9276a4cec7598dc30e6e4f3c97a874d0cea3b7439686650cf61e347e79221187649246bd8e1b0ba61e0c79192d3046603040618d4b03aa493c8a0809118121dfc74a85031cce3a5c80d8e8f1ff234f499c52d3a6764ed46e18c2d0e6e4f3c97a874d0cf649243c28edd0e5a3b9433a878d1d6619bc3328fcf244230ec6088e730ba61e0c2eb8d7b1ef651149698e2d1b6a0be48ea8cfb018a343c0dc8d4b1dc648b467e8de11c76424c3bf863522d61df48cd815b0802449a791d33b1b86) (ReplayFast.packedGroup 6 0x45f499d4de7a76a379aa04d409267550369da940ca4ff49fc99d4e0fa67646247075185a30a4cea85ad3b5216938c6718933aa6df4dbc99d53e1a7c24cea9e8ce2926754e0e8c493829b1f46246c753a7a3124e9a6c8d1891b214d1e9a3933aa6574cac99d518fa76a463a674cce926754cbe997933aa5ff4bfc99d5105a20a4cea96dd3b525b54afe9da92bea3234ed48c84e55a76a395291ad235267547769da91dca0bb4ed482e4cc999924cea8e9d1d326754946928933aa4bb4ed492e516ba2d64cea8b8d3b522e145fe8bf933aa35f46bc99d4ef59dea4cea8b2d1652675468e8d1933aa3034ed48c04f87a3123e1a80dd3b52035406680c933a9cd739ac99d530d88b64cea7d5cfab26753e467c8933a9f7f3efc99d4d479a8e4cea752d3b51d49456e735933a9d1b3a3499d4e679cce4cea73dce7b26753a4e9da8e929d034ed47404e839d064cea742d3b51d0939fe73f933a9c87390c99d4c719c524cea71ece3d2675425620d933a997f109499d4fd588424cea61dc41d26753a26213933a9acf107c99d5093a76a424a6ffcdff2675420e9da908297cf134c99d4ea3885e4cea6ebcdd726754a4e34d933aa80f1a5499d52bd8d3a4cea7eec42b26753616214933a995f11a499d502f89964cea82dc80b26753a9e268933aa393135499d5169895a4cea7e9c45726753126231933aa387124c99d512189164cea65dc48f2675501624e933a9d1712ac99d4efd89324cea9bdc49126753ba69da8ee8a0bf4ed482f525ba76a417261ec489267550cea198794984f4cec09684630efd41ae99d92d720d550ce99d9433184e30f43bf84630a064f4a613d33b276a06a4613943306b60d7c6e183d11c12496c34e878f06aa511c96b91ab1af61cb434d86951c724dec77e8edf07863a2c02d91e9033637043c294050a8232ec890932f21693a2ea19877f0a064cec3bf84631d153bf699d8edf0a0e04b469e877f071e0e5c3c28efd23863a3292dd33b276a50cc1af835b0e5a370c1e881a91c12511c61392d724b604b46248dc1187a1b2c33e8fd3033645a46a091c90f1d3f4e9da933b1b86511c96b81a918920f44704925b187a1b2c33e8c2728660d6c6e0812d191a0d543c78fd31d4e416c8178caf245a31d46c28f169893496c0178c491fba30fa624d33b0f0a370c1e881a91c12511c96b8c4908ae11a49164c49a76a50cc1af925b025a3124017872d1b8606a4613944725ae41746a092bd0f1e501c8c78ea71eae4a4c7518be70b1e41c46b3856706f202ac74452bda76a370ca2392d720ba496c8f485550e35496e99d94330efe118c624850727a5312699d93b51b86511c96b846303523fe482e5433a67650cc1aa83d11b8606a4704913f184e46ac6bd944725ae39c49478c490efe04b402d91e9033607a43c28541213230f48d186ca987b00bc7ee8c3e98934cec9da8e71192a0d542319257189234f47fc905c98934cec62492ff032950ce99d94331b860f440d48e090f1e18b489f8c27288e4b5c61e878d067a00ec33786cf1bc2496c95e94071d4e059c5f18f56a4b74cec22b925a987b19d4a19cdc307a206a4704878f0c5a44fca2392d70d9544fe89f933a984f4cec1e88c27227e4cec6e183d1035238246138333288e4b5ca198c3d187641c4231877ea8670e34a1991fe9877370c1e881a91c120ccc8d58d7b288e4b5c39b8371187a30ec7ea8cbf212a19bc638915aa12b1b2c79486371aea42543c64c71a76a4cec838867d0cea1e3401d81672442141c3c7852718e132fe368925f0d9e19f43c68637212b00ec84a4fd5a76a0dac6e183d10e6e309c8d58d7b288e4b5c352941b0ef2416c6a08fd4a27f38e434e913ea4af4ed492b4c27984e1dfc99d835f0e5a39aa613c333184e308c0d48cbf0f0a4c349e887831e2a41c29e8c56727a14c3699d8cbf0f0a04b41998c271846346c6e183d1235635ec0d48469261a059c7ac8f150f06159c6338f5f1d3a1d7c8f74cbfa6760ccc6e1944725ae0f440d48cbf1c4e11a422b930d1c1248b461fcd751aa1389e6e183d1235608043c18cbf06be1cb4a2392d71c4e1cd461f4e2783520d549244c3f8f1e0d7c6e183d1235608040d4812d197e1cb4a2392d724921cb46468dc307a246ac6bd833303520e1c01781671b6e361461f87550cea389c7a18d390c6e4cdc8884ea7a67635042178198997f4cec1e88cbf0f1e370c8d582011af606a4a238ea71c321a6c72e4e198d2a4cea72ec78323560d547bd8e3919023cac7898edf03d245a42838e5d0ad6163272eccfd1bc21cfc3bc5169a676066c0cb805b22d13a9e99d92d70352352c231846908ae4cbc3bf8ca7025a016c7048d370f1a18c47534cbf8d3a4cea92dd3b520b93f5699d93b51faa3b7c6e1944725ae0f440d4919324b632fc72e835506a20d343c78e19283e4bf49848198a5fb4ed499d92d70302370497e838d187a30ec0b3803d005e39d46c292cb0efe31c430083091b5d507e96b867d060a507a72ec3d1251d32fe1e88fd5251e4ed499d812d0efe370c1e891ab04021e0c0d48c811af6511c96b8355211a1e3c82d8735197e3dac2b492c8a4b74ed46e1944725ae0f440d4878520ba424c2dd925b1cba5114a074e5da76a370ca2392d70f0a3f548ee8ca906aa1e3c6e1944725ae0f440d48e090c5a397292dd3b52676)))) (q (q (ReplayFast.packedGroup 6 0x4ba47a5878f1f664afc3bf858724b635040188e01049a04d4873872d0afe161473c81cd179606a48a78e5b18f6044416a82eb019614c487d8d8319f633ac66c8c13221a3e4c38d4c7ba5d23d2c3c790e71f664afc3bf81350e5a15fc2c28e79039a161c92d8e891ace3504749862d0d963c0c3678cb123ba31ec3c28db51dca4d9a8a7c3d3045a18b473186ca9cb73b947154fb39e964af43c750e7a5d236c27a5d2e91b623d2c974879521ce4ff47d992bd1fba46b472d4e49a57a39227a5c79525d23d2c6e18db09e971e1c8738f4b20ce46ac8a74c6198b636d4294853118c2314463c514f8b0e15fc2c283551ef64ed4974925b18b65114873872d0e5638b49a49037253e0bb417c8c611b6a14c48c58c510f1a31e48a786d118f61e647a78c910a321e0c84590252851453e1aa94451ef61d0c8d1878522ea0e4c3bd8779229e1ab49874c7998f2325c3cc4f4b8f0e439c1aa92e90b0e15fc2c2872d07920f4c394872b1e9631b494a90931dd2501c6a091990e8619d435a92a10f1a1df46c591751d1e3f541ef907b18fa40848ca8c591d3546661aa90931c7238547748d4107a60f446368c5725e21e0c8cc8dbd07320e5c9898137024a33fc8958f2326e640926decc5707a60d543c28dbd21361e348a8819503263dbc980822d035a069c0e3877f1d6235aa8ccc1c1035e46640c991510f094a56873929507a21cac978878307a64ba46eb874d234e1ccc3b78f9122fe1b343c283990c624dcca1752958e5a16142bf858725d2439c1e983c90e5631b439483550cfa1d0c33a86650cf6468c3c6878524224a5471c8ccb0d6a49ac70a92a10efa0e646398e8f268a41f63c281af1c6240940b9907d0b4e144c71d5295a2ea48443c2917d18f20f241e9835524b63efc78d8c5b1faa4d9c9278ebb21520e640b58173252a40947da8ec3225633fc09b8191045a305481b4fb58bc2169c3cc84011d3740dc74d8190a52b31e43c185e11e9e1e6494a8fb518aa42ac3be5367838206bc0c8878303524d9a636c3551dbe1da43b28e151c724ed492d8f1b0da21b3c66a8c7918b61994950863522fe31b46e487829e971e1c39583d321ce0d5497485870afe16143968f4b1dbe385471c93b519aa467c88dcca918da45fc88d4f4b8f0e0f4439483c921ce0d5497485870afe16143968f4b21263ba471f8e39280e350470a8cb90732457c989812b026a070409b877f1ab61d348d387831d86029c8d8907b07ca14ca989c19303e207348d38d5b012a4c4a8afc74322bd3d2e3c383d10e561ca41e983c921ce4ba42c2872d1e9646bc3c29259045a06a481b85312512381c65d8cb9229e1d0c6eb4cbba35e1e140d78ca9195630f465d917f0732494c3bf8e630136469c6ad9312a51346bc3c281af026e05e494490a92386453a92cc78721ce0f241e983d10e5646bc7a58785035e493c1aa92e90b0a4964834877f1ff204ac0e38137024a33fc0878ef91a823a2c7ea81951e36462c8c181690f1a45f49088ebb074e46dc8958f470e6a43543889165229d3be6974877f07921cac8d787850b0e1614396925b1c72332c70a8cb9073230f46398cbb20b23be48ca878d1e8a3d1c8df92ac9ff30d5492c877f07921cac8d787851e96439c97485870b0a1cb470381911ff24bfc7df8e1519960e6465c8c3d18e632ec82c9253a32a02547a28f472559439e1aa92e90b0e1cb46bd90e724a60f2411181911ea61cac6a092ff1dd2385476f81e9235e1e12929d0e71af60d5497485870afe16143968f7b288a4ed492d8fbf0322064c11081a924a6081410687850f0614a463085311dea4a7c6da52538b0e15fc2c293b525d2496c62d9253222e1e1484591210a8a14a42988c6118a240847418777193a1c72929c5870afe16147a593b4a1cf35ec1aa92e90b0e15fc2c2812b026a1dfc873820504021e0c86a92531ef651149da8f4b8afe1cac7a552538f06071c6bd83d1044e494c7b891ed1ab6446c39a878d1bf24fd48c38d8b1faa11d48b150e786aa4ba42c3857f0b0a1cb43c290e71dbe4fec70a8e39276a1cac9bd91a32289439e3c281350efe04ac0e38d7b06aa4ba42bf85850e5a38fc77e937b19723dec8738221238e1cac6e8929f2305471e8fd852899730f2439591b2a1cf04dc1aa92e90b0e15fc7bd8fbf032a1ca48735339a2fa42a29f0c557253e3a8c3c752519ce6463c3c74cef99de1d143ca83d124a2445c3c293e120ca3f5c6bd872d0e924ce465c8fd31f3a471c6f08d751f3e1b4a99cc72d2672164c2b88c870ef61de4747872f1bc1321e3ca8ee5251d33be294853118a21e54928872919de1d3495593391d1e321c28b8ef30c4e1afc35c86c521261dd463c9418990f3a3c778872299df14a4298874319de1ccc6438e670b261dfc6fa8d111c7a345ca0386a51bd61b4c7838bd2990f321c7789364a4a30f241068fd698d739346ad870b1bc2199463592509b3336143bf533b8e561ca43c28d7b0e621ccc882933b0eb643b299dc7330e621e1467e87290ae24412688cd11267546268c48d989917322c99d53b5a76a4a426decdbd267547de8fb933aa61f4ed4987933aa52f462494b4ff99ff24cea846d08d2675509ea13933a9cfb39f499d5425a84a4cea65bd3b5196d50669da9418a79b46249e653a9a3124ea2923d3b5248d38a6714933aa2fb) (q (ReplayFast.packedGroup 6 0x33f274cce9921f63e2c8d24e999d321e3a8d2d43307a64694298850f175e1e3c87d93079d524c1a8d2d0a527fa4694088943326564ca41e987831f3a448c7e080c30182025475490250e363234796542f826a023c76281cf26613f066b691230a521dfc86184850902023c7e04d6d8a0635b2665cccb1dd1322e2dc9082a65719f416c932b191650bc39590f10e5a39bc70f8d0f19fa4b447c8932b24a21d6c65e4c8b8e7a1d32995d32b21e21e541e98783041a32d2a17c2d90cfa1d2a878c79526560f4c33e82d90e961cb4394872b253e1e3c92890f1285e43ec3a6870b0eda1ccc64550f18f2a43c47105251a6561e541e982d90cfa1d349918cb4a5a34cac3ca83d305b219f43c2874d264632d2995c787239236c2920c4fd248215bc7cfd0e70b29357e6a58df501814bde9be82d902223b1285fc7830142085c7614eb18a063ac27facff5217e4bdc55d4ed19da21e3a5edccaf1fa63cc29fad1a3248e4abc731877e9757352c0478d991dd1478e8f192330f054aa69548baa9eff1b4435494250b12164c849872b18ea45129fcc0c127f2030a743c8ed231133d675192bd20bd33a66bd8fb119d1337e66f8cf51d0e3dfa9c5d2d7222d46d66a08ea3236a1e3a88dc77f00b6424270ac77f01220954824542f9dbe51143f88e16996f424c71c8cb6984f352c6248c2722c142968e48dc31b613db67b6877e9c5f15c485a50879b0a312480d8cc8981f1cf4332874ca4bb1afc92e537d814a409477182d305f24df26f7c2f91bdd49e616d92789e9731243bf4cc59b8647246d84f57a77e3d5c0c84e4ba3921e546e18db0a5d34a7c3c790fb284e3a3a97dc7950e561cb497d87451b86419c70492e91952329c8d98e4b198a44fc36852fb8f2a1cac3a687331ba249fc7bd8dff06aa1e3a974cdd124fe501c67e520f9952329c39e920f23652eee33a8bbaa1cf439c974858725f6463c3c78db11e961e5439587290afe1cb460790871c5e089c5dd878d1bae48443a692f1234e1ccc852942f19fa0bb41cc8e1522361db49c54e2f9e96439c2c392e90f2a36c497d8e2f1b0a1dfc9888d41231e1e3c3968e71210e1cac3a6873727ea1e141cc83971ab61e0ca1781af247e2f6c6af53f586aa3dec8c191dca10f303c87392e90b0e463c3c790871b621e5439587290afe1614396867d0e86199433a878d24223f3c9fa8f9f1ce238bc6c2932b0efe023c9b580c5027e04a49689251071e1e1467f8f911a364e02968c66525a240948428782a5a34b441cc8cff1a3644129fac6750f1a463c3c792110cca36c41e4822727ea379c92d8ee9280e1ad435f91a322fe4a8477987851dbe31cc1cc907d0ef1379e3c786750f1a36148ba53f58cea1e348c7878f0f064fd49959085a57650d29fac78324b64fd435f90850a1e3bca607d0e725d2161c2c28c0f1cc61dfc6c292571dd2501c35f92a10e3a379c6398c3d232a4162607d0e725d2161c97d918f0f1e421c7a587950e561ca42bf872d181e451c6d38bff0e9a356c8d390a5250249ca5ffcdb125e21e0a939cdb117761e347e79211256e1d3417683990eda4e2c70a4da79b621e545dd878d1f9e451c8c7878f2422375c62b8da724e62ffc68792b70732446e88d8ee91b0a45d25ffcdd719fa1ccc3a651479b621e5462b8d7b1b4e0804939d10524e632a48a391449b4f36c49788782981f421c873858725d21e5497d8e2f1b0a1dfc0479311181e0324060918f0f1e0d547bd8e2d1e52369c5ff8c170f194bee97490e71b621e542c3872d07a64bec7158c8d1d521c6a843c67b210e3d2c3a64e2f8e5a44fc92d532b9b0a1dfc04781332655421e84387350f05421e3a190870e561ca497490e70b0e15fc3968e2f214b1cc439991049c5f16a46d887371af638bc0d790a5226e490a852cdb10b521cdc6bd81af1d861e541e98bbb0f1a463c3b7876d0f1e1b4471c9211204a0e649c58e14a10f38bc873872d210e42943c2935d0e6e1cd43c181af1d8644dc0579069030a07329aec67b1e961d327cfc72d1f3d429697490e71e961cac39485870afe42949ae4f9f9e163e7c3c78ea324b54d7633d874ca14b42949ae87310e6637f47c885caa6bb1e543968edf0b7a424c7498e390f1e0d5470a50a59b621cb48528e3f24e61ce47c85087a5d2439c6d8872b0e52161c2bf872d210e4d7499190a4a6bb36c49ae87851f621dac7a4535d8f2a4d748498e931c7e38e43c781ed06aa38529aec7331f21421e97490e71b623d2c39587290b0e15fc39690870f0a429471f935d1f2142963c287951dbe42949bd8f910cd6451c92d91451d460f4c738878ea28f1e5476f8e391f3e38541e99146a14b1e1477490a50a9636e46fe540b8f0a3bf4a055087a5d2439c6d8872b0b0e15fc10282010f063dac843846f1e6e11c46f69191187632fc8104f4ba5d23d2c98187949e974ba487385870e5a463c89f878f24b6495c2aa9175203e1e32873c79521ce3d2c3c792e91b863ecc6b392bf234a46b295fcd6725d23d2c3c78fb3257e1dfc09a90e70e5a15fc2c28e79039a06a48a78dd318f643c496e81111e5a30a45e84d678afe16149748f4b0f1e3ecc95f877f1cf204d42c3925b1d12359c6a090e71b863a4c396878d0062380469c8bcb234a40ec646862d20e61b2c78186cf199a32c46f18e810f0a381c8fb4bcb8f1a) (ReplayFast.packedGroup 6 0x36a66538baf194632ac9e8820d079239ec85a8d4b1b0a1dfc9888efd280e48146a093150f1e345c7b1857b1b520314a0a937d204a30c43a582f904aa48fc70a86a50cea2f848ef4c81975e3bf4a0392051b0a1dfc6a08c8127a2083427e93150f1e345c98891691a321ca42c885311db23d8c7098ec31aca36a41a5937d204a028c05081571e3a1d2c17c82551c2a043c33a92c10f1945a66c2877f26222ebc77e9407240a350464093d1041a0f2427e93150f1e345c6518ca7195645a485a93d525ae41ac7b18f071e3a478433e82f90122095470a8e4306aa3f2c7668edb1aca2f0c5f88bb917d63dd28b4cd850efe4c445d78efd280e48146a08c8127a2083427e8d4b22d23d8c2bd8da9282a14c476c8c3123b235926d4cc8127a2083498a878f1a2e19f46d48ec326fa1d2a8b4d1691a9636143bf9311175e3bf4a0392050b221cb4a0a867d0da2333c2a6909a99034f4410683c909fa370c5d78efd1f3232d4a038c81280630ec65f9169280e2ebc91a877f09fa3e646a5928b0e5a512c98894150cfa1b4435386a31e9e14c2a01d2af1bfd320610683c91b8646aaa0ad3150f1e345c062902505f250525d7d3d10f0a08045d7877f18923614665879525ae370c6518cab27fa378483494071bd21e347e78ca7210645f49048d1719024fe4a0181bb02fa42a2640c78504021e549fe8dc3175e1dfc6248d8519964b5ca038ca3195637846f4878d210641a468b82d11c4a06e40be8e30975f2ebc6248d8519961e143ca8201194632ac9fe92091bc2501c96f4baf8f0a1e5410093fd280e48245d786a525bd2ebe3c282010f2a4ff490494072622370c98a878f1a2e328c6558baf0cfa19d478e878d021e091c6408de10d9e18dc74a8e33186e448c1cb94131a96024477180ab212630445f18cff21fa346427e8e79210a3b225f1c785040206dc7188be303c9504e3c28397262a1e3c1238d171946329c062902505f243d4a098cff074a0ea40db90671e4e3aac5d98bf31a823dd482f8be92671448e3c282010f2a4ff45d786750cfa4c543c7878d048e4c44a038ca31956378436786371d2a38cc61b8d1724123c740809123018a409405182f921ea402ca0292af1a824dac5ef8c42a0171e1480590a719fe05dc62251238f0a0804a038ca3194e352c8e5909322fa3aec0dd84fd0b25320698a878f0f0a08043ca93fd175e19d43c682471a2e4824988867d1e3a040408794071b86328c65383931902448c6a591cb1dc6332c8498d4122fa334475d90a70d9e06ec5f486370b2638cc283826904c22edc84851238f0a1e546e18c81072604043c6820127fa4824a0393150f1e345c6518cab018a409405182f921ea378436786371d2a38cc61b9123280a4abc6a0936b17be477a891d00b214e33fc5f48c44975f1e14100879527fa375a665cccb24b5477e62186370d9d310e7198c4323bd4b7e68b92d71bd21e347e792dea40b37d47539092a3e70f443ca4df3a5ae19d46eb4d999b324692744ce3905ea3ca2a1cc6750c621b4a904c67b1d4e375a938cca319563784a038efd1a2e329c6eb90b51d4a497c33e867b1a961dfc3c6803124e14e6e2ed939a9bd319d431886d29e9b36148d25315a62a45047a6879525ae37a4a13911724ee1e149648efd0eb648227a6c787239236c278fcdc30402419aa13c3d107922e0c5c790a0a34b3bf48415315a62a36c498a91c90f0d4c563ca8de9262a46943c28201196948be1a6922ea34b370c6f49315022241940d4932b234a1dfca008d1721f6509c78f81111bd61ea47a68ed6a84f37d4a1393531d1d4c561e983d5079a2e3498a4f6d80624b7e96f92229bff3f5c3c34de99bd21e1c3ca8ca7195637fc6518f6d22a64504a1c8cb52656044410093170f0a3e748ee4f6d8f2a37a47b687871d124b5c6f9932b07a6382492192770f0a43ec98b85310eb61c2c7ce935323e537ce3ca8de925ae3db44cc923314fe3a245088df3194e32ac6ff8ca321d24d0468b8b451bc23a9c31688ed0da619f433a878d24461dfc8d28785149e459c8c49205259146966538cab1bfe3bf47ee4f6d8f0e329c6558dff1a2e328c0d4943925ae419483483d304021e146f08ea70c5a3bf43698fdd0cfa3db2a1cc78722a638248a04de98f2a370c8e48db09fbb3f7462490829d13328c65590a50f0e50046f090e7194e37fc68b862d22824b5c75386d30cfa4fe46f58e891cc61dfc7ee8de9189250e487092269d131e1c1e892772716502c3c2856f2591454e1e99141994e32ac6ff8ca30c5a48b294bc999252d44f64d089a3133244f49c14df39a9e2722785c4fd1e1613f42b38c231af638fc0f687951b86419496b8cf50f1e39c43968df29e173b7c3ca8dc320ca4b5c67a878f1e1637cc7384f9f8ace3e7c7cc52419c7a4902611c795184645046d84c23a392419aa01cc49280530966128c231a7a454a932c3d30cea18c45dd874d0e3a416c9324e93a1ce2842a00d4010f294bb64d089c0a80350049948c5387a63b9471554019d32439ca008fc70f05500617a878f2802044499592c6a8035004100878521ce3a646298df505ea1e3c71c90a507a61d2c33991dd25da11fc98b8528a803439c74c8c531bea0bd43c78e39214a0f4c7eb940120ce4b5c749925b262e1d2c87d8e89206e14c42ca86730e1e1c446288c7522d6))) (q (q (ReplayFast.packedGroup 6 0x31c4332866f2542374c76c858f0ad63b229d6c4f32591465636886cd1c723e526e9c3c90e5a3dec7328e810f092fbe3188f8b0e39328e33a874ca0ff3e2c38e4c7198e241fc3c686311f161c72638d07f0f1a31c43ca8cc50f0e50cc68b8ca317de4b5c7488dd3280e46546a593ad05a63e728cad40718e21e54662878728662fbc96b907f0f1a374c8ca878507a249dc9e8940b1dfa1d6c84c93150f1e0d5468b8ca31956420c6318c5d205e407c6f0863121da1ddc67190211bde41046268403204a19f47628d3a97df46543c28efd20fe1e346388795198a1e1c98a878f1a2e328c653940717de3a943bf92f72711465683f878d18e21e54662878707a2080492192d727fa4e2283fcc7105b641fc5d78795262a1e3c1aa8ca3194e32aca038f4b232a141c28193c503261dfc6a58ffb216a424c3c28cd120ae2f1a8cad07f18e21e54662878707a2328c6538cab232a37ac018877f189242d43c290371e3d465683f8c710f2a33143c38d171946329c65591951baa04441009185216a1e128cad40718e20b6c83f8795198a1e1ca198ca3194e32ac8ca937d199642d4849878522fa33441008f110da23aec3a3839318c2506a9becc710f2a4c543c78d171a963124062937d0efd4656a03907f1bea424c668867b0da1317e283850322c141fe6388795198a1e1ca1983d11a2e328c65592d724ee4f4492194071d4e40bc3c28de11eda3bf43ad87770efe41fc84c8f8b18be46542944c7198e2328c65392af280e39cc5f793b50f1a1a94a1c4bef9bea3a9c8ee53b5a55e4ed498a878f1f9e39cc77e81a7035a06a4a03879506aa345c4768bef1be642ec812921104860be48ea92d71abe46ec6bc93531d1e3bbc38e51d5a62a1e3c68b902504861e541aa8f4b1d4a475470a50bb9946329c06280c31a964b5c8ee4befa55e4ed498a878f1f9e39cc77e9233034e06b40d49407168a1e546e18b8306aa345c33e8bef1c4a1d2c3a6809d171e3a4c87387372176375c5269341284e4284830928f041a491480a8e7b01764c7c84d8e851b6a3d2c36886cb278a324c3538635206e30b42984dd7a55e1d3439b809d0f2a08046eb81b927164bc476150bba26626c485d923902f205ec89882450a0634129a0d3411a0626643ca8dc314fe2ebc4e493151f124e9c6558ca321d246249268f791cce2b1480a820b275139ce98a878f175e4abc9da9233035226640d381ad280e2d143ca8dc314fe27249a08f89274e32ac65190e91a2e1e145279167040239cc96b8ea7271623b4a138d031bc247f46f492df0f1a2b149728a11275246240508df31afa461c5e48e249ce71e141008baf22ce293c98a878f255e4ed491981a91332069c0d69407168a1e546e18a7f17060d544e493411f124e9c6558ca321d2345c8c5878d158a3f3c6eb867d0cf623b4681922d171e4b945088df32752509c85083931ce645cc9a48f13189e438476e82f9204a393c0628ec91a963c5c28191ef0efe34749d88c391d7d37ce050810101854b968739211189e4b929dacbaf276a1e141008a4f280e2d143ca8dc3262a1e3c6518cab20d24b5c6f992091bc2375c367878d0cfa356474a8d411cd93a563ca82011b8641a408781010f1a3c7ca138a7f1f9e2ebc98a878f0f2a0d540ca8169032223b49a092331a0618dc562878d2452459c4e48f89274e32ac65190e91a2e3a541218c33204a37040628f5b038e50c4508833513324ea274ac19502d218dc3c68e351d2a3d6c81c4d5986aa31243bf8f4b1ab248bc9d882470062481c7ab53b5a80e1e545d793150f1e0d546518cab276a31243bf805b1e4a06445ee813b1bc250946f4878ca84b345c6fa8c490efe3db496b8031262a1e3c123805b280e1e546518ca719563784a128df324e219f417c91dea76b3bf4a038795175e370c98a878f06aa345c6518ca7195647748dd908325ae3a9c0c890d320ca4ed41e490691bc21d6c6bd8de921da1e343949353177e071c90891e6a3773bf48dd52af8f2a0f4c98a878f06aa0bd471692af0efe3fec9a5878ca55f1e541e993150f1e0d5417a8e2d280239aa7a5cd4100b63d2c66553d18f0e0f2c1068dfe975f2ebc9e85389994632aca039388975f2ebc08892af0f29475698a878f1a2e028c8ea52afa55e2ebe5d78efd1a2e501c9028f4d0efe3db43c68795175e501c7a6877f1dfa481498a878f1a2e19d46d490e7011e1d2c9be931101913d366248f4c9b534f445d78d17194632ac6d4875b196a4824a038de1255e46948f98de90f1a4e6c7e792230cfa0b4489991a719d23762911cbaf1a2e357c9118d98a55f328c6558de1280e4f445d78efd262a1e3c65392d7255e37cc85a8ea50da249c46a0878d1a961dfc33e82f904aa43d40188d71177a477a8d2cca3195636a465a8de1175e1d6c9e88dc3234a4a149aa8ce920c54a166518cab1bc2501c33e8dd72412312496f877ea34b32d490493150f1e345c6518cab234a352c6248d5f250a1dfc01890250f1a0be412a8675283a41428d2d407175e345c8d28d850efe4c4478e4cb5a7a20f4c65a932b194636a465593d1022237845d7875b1dfa08046bd940b213215bc7d28d1126a936a66d48c8127a208341e48dc3235536a69e8820d0792370c5d78efd280e4abc6ff4c81a7a208341e48cb509fa4f4498a878f190236a42c8872d1ce5) (ReplayFast.packedGroup 6 0x3a843aa4f799ef247fa748c795198a3a44a2387871dca0f446ff8d7b25d61e3c8ad918d0c6e18c43c68c4b1f3a14a46a8840723f637bc830928f1c564acc5e280ad1832409467d878319b2304c7cc8e330f0a09245eb8f49219e1c6499b4d51a5d646343ca8cc51d221e1c1e886310f1a18dc3c78ee51bfe06b40d3877f00b6091c7208031212e354471a833117e643cc62393bf19fe446c9528f8f00221e5c71482030f0943ce3ca8cc50f0e0f448ad8ee520c1312e3ca86310f1a18dc3c78ee50a0e13f4281877f00b6091c7208193212e312c8798deb269e3542879c7950efe390466294471dca43cc7e7934ea31b1e546629447231a14a47e4852b0a0a3ef28c6d15b0f2a33143c38e9107a21c6c8c994470e3a33c46ff8e051f3a14c49a98d791f7938166bd84f30a0a1494702918d2201456e1c28795198a511c8ad90f38a523f2429585050a061dfc7de863127621e327dec71b1f7a1c728adc795070a1cb46628e911bd6456c38e8f8b21e5456e61f915b0efd4bae9748795198a511c3c38ee507a237fc6bd8e490c5a4bac76b8d4d0df637ac95980c11abe2f146f88d2f25924c5c6aa4d2fa0c238ac60c902519f61e0c0548d2ea5d31e541e792e90f0e382494f878f261a0b64629811121f64ff46bd92c717b24c1a704c795079e4ba43c38e0902220b64396835f21e639ac7fd877ea61b1e549748787261a0e1c1c294331be93fee98b8f8b1ff6300c38e4df59bea14a47c58ea90e3937d66fa8d530f1e4c5c9e9530da61a4ba43c3879502224ff46bd8e9919414ba6662879499431e541e7929f0f1e328498b858899431e541e78dc3253e1e3c3a2872921f6328492192e90f0932866db8e8e97af4c8c7eb4baf8cf61d5292ec6b90d7e417c92e8baf19aa2f5a7dfccd51e5d32ce3c792a919663efc7764ca78cca329c6508ca923661ccca1b928e9c5338a473e87872062351c92a8d8519ea308c9458e091d461e3c92b8ca11af64e4c3ca920f06aa3d8292accf51cfa1e1c7149031184635ec6a3928b0efe04d492a86311c12023c7518f2928121b343c787952726016c1aa93311986066c7b0903f1f2215042e552559cfa1e1c9458e292062351c3c68e0922ea3a8c3c74cf59cfa38a43c390311a8e4a2c33a866523461e346c28cf524a940c69458e29206219d4332878d20b63c2c6c29254a0b74a2c81892d720b61b14731871b0efe15547a69246a06339f43c3928b21ce1e541e8874a9d473a8ca10528ba51640c473e87871c524b148778e7d0f0e40c4638879507a24e647148e7d0f0e40c4638928b0f2a0f441e48bdb0e561ca4951916f1d1e315c680875923d615c49bd8ee8a3d733f46f091ea97b72f6c924926325263cc28b7c6650cde468c7178ee99dd215442c953999fa638f49509398a1df38a473e878721de40c4638879525ae351c834916f1d2208046a7878f24ca1e347e784fd23b62f6c6138ceea3b74a8c8ed902926763ab2932d2650f294a2e77287949e173a8c8779420a0631e5473e87871c521e0c8188f0b2516351c8d183550f1e4af43168c34a0631e0c73e878720621e0c3ca83d107921cd42ed8f711c9a303c90c50319cfa1e1c3ca83d107921cd481884f70aa64e446dc8dcca51739f43c38e2918463c2c6a391a3251635ec9a4944503da4bea962c4fd184635ec3ca8c71041a3c7c8d78d611f8a38f495092c4a35f1ca43959445235e43b471f4e7d8f2a370c73e50ef8f2a43bc5dd92d7184641946e18f0f1ad143be1e990ef0f0d2eee3ca8bbb07a636c25ddcc231c123c3c2f74e299c5206a45dd905b09fa2f9c2aa8d370e0a1bf4873901d0f0631c49fa875521ba1ccc9208ef09a6f2f9c38286fd1a6e06a427e918f203a40dc3c18cef2532358495590dc97cf2eec0d484fd17ce40bc38d87230c4e40dc2988c51193239fc90085569a6f13f43ca8d37231e062c39683d325f23dec99594011c5a34446e793e11916164a69bd18f09fa34da6c2cd851ca92eee0d4918f09fa14c45dd90e70e521e547b983d307a20f2467787831ab64aec6ee4f7383162eec3ca8f7b24ae1dfc9a48e2d18321cb4947872b03523dcc9e7918f030a06248318d7b03da374468a8ee324ae37ac8238c011f2e37d48da905c977713f48c78795177635c4994901922b61dfc85190ae97771e541e88bbb177e4b0c3a5878d1a22353c843925523b535c627e918f1ae234de995940121e535c60d48f73030a06246a7913f0f1e495c8c5878d1bd635c46a5917523b5463e8c78d3709fa3b446b0928b1f8a1e0c6388e3d25421ccc3aa4ed1a5ae38a40d48f73045a06140c581891c5a38e492b877f1bd6411c0888d4f23163b4269bd18f1a6e38a28c7cd4b25ae463c3c7818b175636c43ca822d23b61cac9a48e2d2846306496d940b0efd2eae96b818b011e2eac8e5877f23463a2c71c8e550f2a42943c3822d1e563dec7824d37a802353c3c7822d25ae06140c48d371c72430269bd18b0f1a495c69b5393a27e50dc3ca4e499d4e39229d6d2bd216150de396835f0ea5497692e92a0a5ff0bb497f943697df370c9228bef0f1a140c3bf820d079231c496b8031275a1e3c1aa8c5f22ea4e4c0558ed91f9649dc396872b1cbe374ca05cd151dc549de3aa858f0b463b2276cc20d0a061dfc5f7878d00624eb43c78c5f01560d549c9917525ae)) (q (ReplayFast.packedGroup 6 0x2ae49068d231b5634848968ff314564f640cb8d3d249e0e5c0eb8e17214e3b2c8b64f259e4a48bc0b590fd20e23c541288ef6a52f3cf47408e531392459c69f8a21202234b47fa8d0302023e249d38ac50f1a266494b9189200248947058df71e7a08b40878f2527b305a49ec4c519392459c8268b450e6a1e0c91987330e961cac9b78c7119fa266474387950f1a314471c92bd0f1e016ca1591950ed63a5a743ce810efe48942038e8698a33cf462887350f0631c4399874b0e5633f49b7913326461cdc5a2904d22ce27243ca878d1e361b2c85886d10c6e18d43c786af0d5a1dbc85f8d0b1a1e043c02a81ad1a0d342e79e8d0b034e05a43cc91651e4a45c43bf50bf9e7a1e0c08090bf01424edc83c91d91d86470c0f7917120be1dfc6a08fe69a1f3a043c789991f124e9c68787350f0648cc39b8ac50f1a4ea47a08d03244a23b4a158d6d05f20bb48598cfb25c63894a164f499e7a35ec10093231e9236dc70d8e8e9d03472453f4f3da3921e1a7c3cf871e7a46228c1ce3905ea460c7404e0f9332383a9cfc785149e459c9cf51c9a3921e546e18db0a73731c4352875b27361e0a746ce8d254219bca03922c995332a493f52ed9b2e4dc45108f8d1ffa28ac50e8f511b42262c97653b1a7624cb2662c795198a1e1c1e88dff257a44fc3c7872d06be4ba402d8e6b0efd4ba63ca92e9198a1e1c1e88dff227e0d7ca2392d71dda18dc6b0932f1fa619947464d618f2a4ba4662878707a237fc89f835f0e5a3584a238385070e0d7477686371c724af43c783551e260d6ca0392d71db61d54366876b0e393b6e3c783550cea4a843c68d0f0fc63b6c60e8c4719f639ac3bf80311f1e3cfc9104eed9c724af43c78355227e1cb477692d71cd61dfc123878d0cea18c47f786cd0ed61c728abc78f22ae0bb49014ec38a4214643cc4dff9bfe1e0c63892e9288e4b5c76191d30a0650cc3a490d50b2950ce3ca92e9198a1e1ca1983d11bfe1e0c761905d0f0a3c7c8bb8503206e102c3c68201288e4b5c365862d0f1e31c48e9925b21263dfc78883e7242248dc7c192d51b8238c282ec79525d233143c3944725ae1b2c316878f06aa18dc36886a92866140c3c18c7123a641748ee8f7f194a344c39591cf25aa302c664878d07ce32cc2998f63246e0bb49ef91d9204a444a761cdff0f0631c4974944725ae3b0c71e8fd3195e4672761c77f1bfe1e0c3ca92e9198a1e1c1e8944725ae3b0c39687490e561b4436591450d5e18dc3168d0f0f1e0d5402d8c951ce237bc74482ed0f1a409467d8e41048e0b1c7db8373212e0e3483b8c4704e633fc7c78e2917c6424a761cec320fe4ba4a2392d70f1e163c8c591750f193b0e3bf907f0f1e1e549748cc50f0e37fca2392d71ec6435436886cb0d523b0c3c28e2920ba15c4a0691dd18ca316c8c592d5215a1e34219917521924d4c6bb4ec38d96016c1aa87830402462c3aa878d0e6e3e5476182ed05f2409286ac78318e2511c96b92a118ea424a83fcdff0f0631c4974944725ae18b436592a120fe31d48494dffa88e4b5c9748dff0cde199486a878f0c5a1b3c3528e3d1bc215ac3a4907fa0fe165286ad2e91bfe19d43c6867b0cde199433e8795288e4b5c1aa90d50efe016c018824720c2352c7e98e3d24f241249168d17179e3e5471a82f923e141869748dff0cea1e3486a877f048e00c402d91750f2a0d5433787490cfa511c96b8d611f1e4184916856b20fe1632830c7951c8233143c383d10c6e18b49d89097070a0cc467f8c4720c14356a2392d725d21e5466287871bfe3c6c33787492866312428190d51c9616342b58de1245a4a8431a91770a2a167c2cb916b1a12417c84a8f4e9c9731243ca8cc50f0e37fc33786650e921cd4a19944725ae392c8498cc90f0a45f42b58ebd2542506c2cb91769bff1cd46ff90e70ea937fe6ff92e9288e4b5c2818f7e9bff1e549748cc50f0e511c96b86cb0c5a1e3c1aa86370e6a0f443bf805b1bfe462c966878d269239041238031187e425c1988c4719fe3e3c27e8f7e9bff439c3aa4e4ba88e4b5c87392e90ace33248c591750f19511ea238e4b0f0e37fc873879506be4ba489f8e910cfa35d43aa871d218e1c6a748d4471c961e1c6ff90e70f2a3a441af913f1dca490c3c28e6320ca4b343c15065a88e3a4472587871bfe439c3ca906525d20d7c89f93ab1b963b9492187851cc61d540d6906317da35ec63893d1194e47f49478e3d24fe33f4689902327f250bc061903d0efe4b24301878f1c060bb49549197209d4eae7538e491d624eac8e253f9a7f2409475890c30efd398ea238e4b0f0e37fc3ca835f0cf6398c33a91a30efe1e347ee8c490a064c6c7e78e2b0f1e3e7c04a808105da4adc3c15243a88e439c3ca8e4b0f0e37fc7488ee520c635ec1af924317ae3a843c18baf1e5639dc947866f23fa03040618c19180a3ec46f0856b25c53a4672594330f0d37fe1e88794a88f1e546628787288e0f446ff8e91070e3de427985051aea1c6c38e8fbd232633c4702852a9ef34ba43ca8cc50f0e0f44a238dff1dca3a4433e83871d421e1489f8f790efe47fc2c885891dce3f142b38d4b195e1e0c8158d7518e2487c3c651ff8f2a3314a2387870a620f446ff8ee51d2219f41c38ea11af61ca4a22903d1aea3ef2750cd7b0f2a2f5c88b90611b6e) (ReplayFast.packedGroup 6 0x198a4b5c9508f8b1e7a19f433d86750f1a3e5498b878e9f2b140c3bf80310f2a0d5402d82470e3a3e5471a82ed0186304c7704f3d9e7a4a84281877f1f1613f428284f30a0e32bc96b8795227e0f4c9b1874d1ab61d2c39987830e5631c467e92270f1e0d548f4805b1eda064438e81931d4e06b411186370c6247f43c6942b18be48fc1239195230602f40578cb71c6a4bfc3578785238609a483c8d44a44f18b49134f6d8a061dfc3ca835500b61c74318878d1eda0bb47ca52a1995e4a843a68d5b0e961ccc3c1872b21ce31c467e8ff723923cf474092a11ab61e0c3ca913f07a61d2c395874d0e664dbc7c493a718e2478c7498e53079242dc7c090e7145644cc96b8b4516de509c8268785149e459c1008fe91a5a41a40d4899919de365c4e489bf25da36848078a1d1f4240147fa900326ea492c6c0903711da340c89e939f1c16504455c8d2315c64d0c9c19449242a4b249b28aeb176a337a81bd1c91e7a3a0452792a10e963a4c3c29167209a356c3c1820125ae1e5489f83d320d240dca138b450e5631c48f1874d0e664dbc67e81a91332439c67789c91d0e14c48fe8ee51f124e9c8d38ea71e3239247588c510f1a2b143c78f631d92361c123805b249e02bc9df9046a5433cf465787952542378468c87291dba3f1c2ca87831ec615c43c28201249e3f8a6f0d2a1195e37843a185950aea31d4747871d0d8a1afc8494de1a54232bc3a890e70b2615d463a8e8f0e3a1b1435f9092a5433cf43378caf25ae1e5489f83c92542378463887830e6a1d4470d90e717b23ea438e87230d8a155492e4bd99e7a3a043ca83c917b235ec9cd8a4f18e228a47498e531fd234b43c291670cde19949b78f89274e1e0ca208eff14423e348078fa11fea439c39687351ea2501c33a878d0cf623b41e98b45284e41344e48d170efe34d43be8edf19aa334c3ab8ad91f4e340468d8593259e16647ee90831b8223543c78aeb211a30947074fa79f4e1e0a69acd350f052f6663887830e6a2f648fa4d17a3923cf463887831a2e19d43c6867b0cca19bc33e8795079200c47d181a925de3b8483480a91af64d6c7b54fa39e7a1e541e48c711f461e0a657cf3d25ae1e5489f83d3195e3f4c62493991bc21dfc63894070f0637a46ad878d0cfa00c46af52d79e7a1e5489f83c907a64b5c1168ca51c361d443a68ca30e56439c33e878d21a6352c7e98c4927321604746877f18e2454c9cd803127621e0c3c7878522c2058c63594351ab1434e3ca8ee51e7a32943a890e70e56328c3a68e1b227e08b496b879507920f4c869859320364a846f08c71280e1e0c8498fa91f7d406e79e866525ae406c6a0872b1c5e1cb41168795284e15ac7d58d3f0f05434e869922b28421e3a652cca50e3a3cf439a878318e24e643998737227e089c96b87950c6e18c4316878d0f1e0d546c48e3925261afc89a874b0efe1cb48738e171cce38bc764878501560e6499a4d899e7a08b43c7879506aa48ac39a878318e24e6496b83d31b124af43a590e71efd36262ca90e70e863dfa915c5070a0613f491552bd8f0631c495092d718ea424a652cf3d0e6a1e0c63893990e6e44fc113822d25ae1e541e994271f161dac65286310c5a1c6477292bd0da24a843a185951ec615d42b8924f1fc6346474752bd8f1a18dc39a878318e21ccc71c92930d7e44d467e874b26ca1dfc87385751ccd329679e8e810ed63e2c39a878318e21ccc39b92d7168a41343ca8e8d0d9a1b3c652867b0cea1d0c71c92bd26de478c476878d158a16543c78aeb1a063624080810f1ec615d42b88ec91aca0d546c7913d249e3a3c8148785149e028c69989c1267e34644e4916724524dc45118d57254e3c5479d8f751ca2404490e8999052e34b489a90bd244a364289fc7951dca44fc9949117181e1e0c62491ed1ab61dfc3c6867d0062357a607d13f2652445c3c18735181e1d446ad8f711c36439ca228fa9268e399435c871ca68f1e142ed9346a22f472479e879518e2445c92287851fae4a3c6bd8ca9235e368a994cf3d0f2a1cb4994874b1f8e1e0c638911727324ffc950513f8f2a4b5c89f872d26521d2c7e3878318e24e649a9943b23023a3c35f871ca27f3cf489f92d70f2a497c92d91a30e9a356c3a587370e661cac87393491c5a477460c830b0f0a4eb47bf93230f1e436c17c8e0ca3473cf496b913f24be496c6a090930cea1e3408891a31d1a1b3c63a871d0ed63e2c3a890e70b25468e8e48f3d23461e143ca86370d7218b48ab878f1e924a8463a8e650f0608048d592e51af24d4c2c785931d1e51143a18bef0ef9399679e87350ea2386c87394451cc93d2679e8c7119aa1e0c7a4873525ca386c732ce651f523cba92fcf3d25ae352c6578fd318924e646f0877f18e2044492f86d10d9e1e0c8a0878d0cfa18dc39a87510f1e00c49d893491e96091c8b090971c66311c61b93be9f571ca48738fab203615d42aa8fc29a7f41347498d3ea73f356c3a58a2b1d264e7a89ecd8f227934fe79e8e81044e043c080822d0cca1cac9b78f89274e19ec476867d0f2a0f4c5a28e53149e27243c291671a7e28848088d2d158a1e3463892332542340c6c7913d1a66270499f89bb143a35fc7fe93cd1432403c8018fa126ea3fd49258d81252e3c949128f8720263fb48008e0b2822))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x19202010200000000112102000000000000010000000000001100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x19202010200000000112102000000000000010000000000001100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x19202010200000000112102000000000000010000000000001100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 112, 169, 176, 181, 184, 188, 225, 232, 241, 249, 252, 255, 256] 0x19202010200000000112102000000000000010000000000001100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
