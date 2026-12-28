import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10d1b3)) (.fork (leaf 0xc21642b849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1521a414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10a20c02803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1171bf)) (.fork (leaf 0xc217c2c851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e474879)) (.fork (leaf 0x1a626c4a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1e43b837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1a2334648c5)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1842e855) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23d45a875)) (.fork (leaf 0x18e29c47887) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235469895)) (.fork (leaf 0xe21bc34851) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xe21b41882d)) (.fork (leaf 0x15a2a452825) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ae32463847)) (.fork (leaf 0xde19c31847) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1b22844c889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe218428849) (leaf 0xb9d6c2d6)) (leaf 0x1622b4558a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(bitC h 24 1 0 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 2 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21842c819) (leaf 0x121892))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x110a1f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3584f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3205c0a813)) (.fork (leaf 0x1c629451883) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1c619431823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2644a885) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1d638c51863)) (.fork (leaf 0xf21dc3a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb3d60234)) (leaf 0x2e0580a914c29044028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1842f857) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1962ac4788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1d638c35863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d21e438869) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x64048)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23a4648a9)) (.fork (leaf 0xfa1d43685d) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xbed7623a)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 4 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21642a819) (leaf 0x120890))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1121ed)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1f43886d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb21240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1822c450841)) (.fork (leaf 0x380400610bc16028020) (leaf 0x12681c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xb0d5a2b2)) (leaf 0x1622a452829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1922a448889) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e21c436851) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x19a32c2684b)) (.fork (leaf 0x16a2b452825) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x42004)) (.fork (leaf 0x13a26c4981b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x10317b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbc571238)) (leaf 0x1622bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 3 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe16c2981b) (leaf 0x122894))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c476871)) (.fork (leaf 0x3105209411822042882) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1b635469853)) (.fork (leaf 0xfe1c43782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x14226410819)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa33462885)) (.fork (leaf 0xea19431845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16e25c49817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11b806)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023e47b879)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f236464899)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1da374668cb)) (.fork (leaf 0xde1ac3184b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1422744a88d) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc1d7c23c)) (leaf 0x16e2d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 5 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x16a2cc52835)) (.fork (leaf 0xb215c24819) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1e23b45686d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3a05406805)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x2023045f8a1)) (.fork (leaf 0xc21742c821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a62cc4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ee1e43b867) (leaf 0x108609264))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x15229c44829) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ba1f43085d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15226444885) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ea35469895)) (.fork (leaf 0x1e21c437851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xa213424845)) (.fork (leaf 0x1ca2a452885) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c63847)) (.fork (leaf 0xf21c434867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc788c1)) (.fork (leaf 0x17627c4e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xbad6e238)) (leaf 0x1da2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [48, 62, 110] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 3 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x17e2dc59837)) (.fork (leaf 0xf61742d853) (leaf 0xce595242))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1101ef)) (.fork (leaf 0x3105209411021441004) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62cc558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x19a32462845)) (.fork (leaf 0xda1a432863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023fc778df)) (.fork (leaf 0x13a25442815) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da394718c5)) (.fork (leaf 0x1f21e43a869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb55632c4)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1be1842f84f) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15a27446885) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1e43a865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x13a25446885)) (.fork (leaf 0x16e2a453827) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1d63346584b)) (.fork (leaf 0xde1b435863) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf3)) (.fork (leaf 0x1422744d81d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc0d7a2f2)) (leaf 0x1822c454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 1 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xf21842c849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12223c0880f)) (.fork (leaf 0x1822844c821) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x400608be1782c050040)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x10ea1b)) (.fork (leaf 0x16a25449885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1d639471863)) (.fork (leaf 0x106a0b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229044028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1842f85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623c45883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be35c69897)) (.fork (leaf 0x1e21c428831) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23c4748c9)) (.fork (leaf 0x10c17b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xbdd742e6)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc21742d81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c458871)) (.fork (leaf 0x12e23c43883) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1b634c49853)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x10613f) (leaf 0x15229c14827)) (.fork (leaf 0x16a29451885) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c44819) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x134838))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb8569236)) (leaf 0x1d62ec5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x10c15f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d4748d9)) (.fork (leaf 0x14224447889) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1111d9)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x105603262))) (.fork (.fork (leaf 0xce12423807) (leaf 0x2023c4608b1)) (.fork (leaf 0x1622a4538a5) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1422744681d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3785f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc3d8023c)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 5 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x16a2cc52895)) (.fork (leaf 0xc21642b819) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1521a418829) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1dc3783f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x9211404805)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc588a1)) (.fork (leaf 0xc217c28821) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc33857) (leaf 0x132834))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1622a453829) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742681d) (leaf 0x123816))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x19222443885) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e21c437869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ce32463847)) (.fork (leaf 0xee19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1b22844c819) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23c4748e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214424811) (leaf 0x11c808)) (leaf 0x15a2ac5282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x17e2dc59897)) (.fork (leaf 0x1b216424819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x3105209411822042804) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1c43786b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1a624c29813)) (.fork (leaf 0x1c62cc538a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1c619c31823) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2744a885) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1f21e43b859) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb45612c0)) (leaf 0x1762bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1be1842f857) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1181f7)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c64899)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422805) (leaf 0x15229444885)) (.fork (leaf 0x16e2a453887) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1b63346584b)) (.fork (leaf 0x1d21c434849) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x70060)) (.fork (leaf 0x1422744d88d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f23a454869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xbfd7823a)) (leaf 0x1822c454891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 1 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 4 4 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1ea2d452835)) (.fork (leaf 0xb215424819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1c43682d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11e22c0780b)) (.fork (leaf 0x1822844e891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x20230450841)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13a25449885) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb1d5c2b6)) (leaf 0x1d22c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ba1f42e81d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e21c434851) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe21b42884d)) (.fork (leaf 0x15a29442825) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21a432849) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x5a034)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10817b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbcd722e2)) (leaf 0x17e2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d84d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023c474871)) (.fork (leaf 0x14e23c44887) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69853)) (.fork (leaf 0x1de1c43784f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x19a31442845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16e25c43817) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xb7567236)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1fe3045f89f)) (.fork (leaf 0x10915f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15e23c4580f) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23644c859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1622b4548a5)) (.fork (leaf 0x1101a7) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61ac3182b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1422744a81d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1f63ac718cb)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xc2d7e23c)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 2 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21642a849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1c43684d) (leaf 0xf35df258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x9a11406805)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f841)) (.fork (leaf 0xc216428821) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ee1e43b837) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x119882)) (leaf 0x1622a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfa1742a84d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1922a444885) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3646b8d3)) (.fork (leaf 0xe21b434851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xc216428849)) (.fork (leaf 0x16a2b452885) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1d239c648a9)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x104151) (leaf 0xbbd70238)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 3 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x16e2cc53837)) (.fork (leaf 0xbe16c2984b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234464851)) (.fork (leaf 0x1de1c437867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x16e25c1b817)) (.fork (leaf 0x1c62cc51883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x19231442845)) (.fork (leaf 0xd219431845) (leaf 0x12789e))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023fc6f87f)) (.fork (leaf 0x16e2644b893) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1f21e434859) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb65652c8)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be1fc3085f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a2344280d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235464899)) (.fork (leaf 0xfa1e43a835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x107145) (leaf 0x16a2944a885)) (.fork (leaf 0x1ce2a453827) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1b632c4584b)) (.fork (leaf 0xda1ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e07c)) (.fork (leaf 0x1ba2744d895) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 1 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1b21842c849) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x14622c42883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1f43682d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x15e23c1780f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1c619c32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x101133) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1d639c71863)) (.fork (leaf 0x10c177) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a804)) (leaf 0x3a05c0a914c29044028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be1842f85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15626c4788b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1ca38c32863)) (.fork (leaf 0x15229c51827) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21c434849) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x43)) (.fork (leaf 0x1b62744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4648a9)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x11d88a)) (leaf 0x1e2304588af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xd259d244))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18e23c43883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1b2354698c5)) (.fork (leaf 0x108a0f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15a2ac1682b)) (.fork (leaf 0x15a2a452885) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1422644a819) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1f43d85b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8d6a2d2)) (leaf 0x3542e8570ac1562884502a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xc217c2e851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23d46c879)) (.fork (leaf 0x340580a012223044010) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1e43b867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1d22a4538a5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3346288d)) (.fork (leaf 0xe21b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1201c02803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc458123c)) (leaf 0x3643c85d0b616628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 2 4 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1141b3)) (.fork (leaf 0xf21842c857) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1dc3785f) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3205404805)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x118a2f)) (.fork (leaf 0xc217c2c821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e46c879)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x107607262))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1d22c4548a7) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1842e84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15222443885) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe21bc34831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2a452885) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce32463887)) (.fork (leaf 0xde19c31827) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x14226444819) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214424811) (leaf 0xba56d2d8)) (leaf 0x1622b45582d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 2 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf216424819) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x117183) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3a06c0a813)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1aa334648c5)) (.fork (leaf 0x1c61ac33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1f21e43b875) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb4561234)) (leaf 0x3a05c0b015229852088))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2b81f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x112a23)) (.fork (leaf 0x19a2744688b) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x130830))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf21d434865)) (.fork (leaf 0x15e2a453827) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a424829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x6604c)) (.fork (leaf 0x1422744d895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a464869)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x11662526c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xbf57723a)) (leaf 0x1e2304588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x16a2944a835)) (.fork (leaf 0xf21642a849) (leaf 0xc958b240))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1181ed)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b42682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x20230458841)) (.fork (leaf 0x380400610bc17028020) (leaf 0x12689c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13a2644a893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb155b2b4)) (leaf 0x1d22a452829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ba1f42e84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1922a44c889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1b235c69897)) (.fork (leaf 0xe21a428831) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xc21742884d)) (.fork (leaf 0x1ca2b452885) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21c434865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x104a07) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xbc5712e0)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x17e2dc53897)) (.fork (leaf 0xf616c2981b) (leaf 0xd0599244))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e23b458871)) (.fork (leaf 0x12e23c44887) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1aa34c49853)) (.fork (leaf 0x1de1fc3886f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15229451885) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1ca33462885)) (.fork (leaf 0xea19431825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11b886)) (leaf 0x1762ac5182b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fe3045f8af)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x11e22c4380f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f236464859)) (.fork (leaf 0xfa1d432835) (leaf 0x131832))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1422744c895)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac3182b) (leaf 0x12b826))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ba2844e895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc257d23c)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 5 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21642b819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da394668ad)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5a09406805)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc50841)) (.fork (leaf 0xc217428821) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x760d419813) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1a626c49883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x119802)) (leaf 0x1d22a453829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1842e81d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x19226444885) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e21c437831) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x19231c24847)) (.fork (leaf 0x15229442825) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023e4788c1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xbb56f238)) (leaf 0x15a2944682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 3 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xba16c2981b) (leaf 0xced96242))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x114a27)) (.fork (leaf 0x3105208c11021441004) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3382f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13225c0c817)) (.fork (leaf 0x1c62ac51883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1aa32462885)) (.fork (leaf 0xea1a432863) (leaf 0x12781e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023fc7787f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1da394718a5)) (.fork (leaf 0x1f21e43a859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb5d642c6)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1842f81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x19a27446885) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1e43a855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x19a31446885)) (.fork (leaf 0x1ce2a453887) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19a32c4584b)) (.fork (leaf 0xf61b435863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x7c078)) (.fork (leaf 0x13a26c4a88d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 127 [128, 119, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 1 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc216424819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x14621c42883) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1da1f43684d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1c629c528a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x400608be1782e050040)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x110a1f)) (.fork (leaf 0x13a2644a885) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ca38c51863)) (.fork (leaf 0x108177) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb355f2bc)) (leaf 0x3a05c0b015229844028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d81f) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x60040)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23c4748a9)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11d80a)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x14e23c43883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x10716f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10b13f) (leaf 0xe21a418829)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x19e32463847)) (.fork (leaf 0xd219c31847) (leaf 0x128820))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1b22644b819) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1de39c718a7)) (.fork (leaf 0xfe1f43d86b) (leaf 0x10f617268))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xb85692d0)) (leaf 0x3543a8570ac1562884502a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xc217c2e859) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1f23d474879)) (.fork (leaf 0x16224447889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x10a175) (leaf 0x105603404))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15229c52889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da374668c5)) (.fork (leaf 0xfa1c43686b) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3783f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc3d802fe)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 2 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xf21642b849) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x1521a414809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1c436865) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11221404805)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742c851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1a626c4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21dc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023e4788e9)) (.fork (leaf 0x1d22a453889) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfa1842e81d) (leaf 0x123896))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1111f5)) (.fork (leaf 0x1922a444887) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc28831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x16a2a452825) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19231c43847)) (.fork (leaf 0xee19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x11c888)) (leaf 0x1da2b45582d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xbe1742d853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x3105209411821441004) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1a233464891)) (.fork (leaf 0xfe1c437867) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1322540c815)) (.fork (leaf 0x1c629c51883) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19a32462885)) (.fork (leaf 0x1c61ac31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023fc7b87f)) (.fork (leaf 0x1aa2744a885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf21d434859) (leaf 0x10c611420))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb4d622c2)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfe1842f84f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x19a2744888d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b899)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x19231444885)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a424829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x73)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc057923a)) (leaf 0x1e2304588a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 21 [17, 5, 85] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 1 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 4 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xf21642a819) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2744a893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ce39471863)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb255d2b8)) (leaf 0x1d22c454829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x15623c4688b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1e21c434831) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ca2d452885) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5b036)) (.fork (leaf 0x13a26c4581b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1d2394648a9)) (.fork (leaf 0x10a17b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xbd5732e4)) (leaf 0x1de2fc5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1842e85b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023c468871)) (.fork (leaf 0x18e23c44887) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1de1c43782f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1c628c31823)) (.fork (leaf 0x15a29451885) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1d239c718a7)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb7d68236)) (leaf 0x1762ac4582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x12581a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e47a879)) (.fork (leaf 0x19e23c4580f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x1ea1f43a835) (leaf 0x104e02262))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1131a7) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da374688cd)) (.fork (leaf 0xd618c2582b) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1ba2844e88d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc357f2fc)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1ea2d459835)) (.fork (leaf 0xf21842c855) (leaf 0x120810))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10e1ed)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1c43682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11e21c07807)) (.fork (leaf 0x14227c4e899) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x202304588a1)) (.fork (leaf 0x380400610b816028020) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1a62cc49883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xb0559232)) (leaf 0x1d22c4548a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15222442809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1b235c698c7)) (.fork (leaf 0xe21b428831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe21a428849)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x112201)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1f23c4748e5)) (.fork (leaf 0x102a03) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 0 1 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 63 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x1ee2dc59897)) (.fork (leaf 0xf617c2d853) (leaf 0x122814))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e23bc74871)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1c43784f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc216410819)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219431825) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea394718a5)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb6d662ca)) (leaf 0x1d62ec578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1be1842f81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b446885) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x109145) (leaf 0x1d232454889)) (.fork (leaf 0x16e29c51827) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da334658c5)) (.fork (leaf 0xf61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7f07e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13783e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e88c)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 1 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21842c819) (leaf 0x121812))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3043085109211421841802) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1c43786b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x105133) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ce38c51863)) (.fork (leaf 0xf21dc3a869) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a884)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217c2b84f) (leaf 0x124898))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19626c4788b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee35c69897)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19e3346584b)) (.fork (leaf 0xf21c434829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc3)) (.fork (leaf 0x17626c4981b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23a454869)) (.fork (leaf 0xfa1ec3685d) (leaf 0x115623444))) (.fork (.fork (leaf 0xba15429845) (leaf 0xbe57523a)) (leaf 0x1822c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 4 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742a84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x18e25c47887) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe21bc36851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ae32463887)) (.fork (leaf 0xee1bc33863) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1f43d83b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb956b2d4)) (leaf 0x10f1ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xc217c2e821) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x2023e4748d9)) (.fork (leaf 0x1a625c4a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1e43b857) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212423845) (leaf 0x2023fc608bf)) (.fork (leaf 0x15229c52829) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43582d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2a04c02803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x138840))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc4581300)) (leaf 0x3643c85d0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 2 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31c4185cbf70617314c185cc09061730e4185cc191851010e021830b85d230aa021c04306170b9460d404385e6010e0218c0a85e70b9c179c2f317f50b9e173830b85fe2f92173c2e305cf0b9c5e942e385aa0b8e1718bb885ab2ec416ac2ad1765069e0d38c5e805300a416ac2e905ab0b9416ac04305ab0bcc16ac2ff05ab0b9c16acc7305ab31d416acc5f05ab00c416acc5705ab045c16acc3d05ab30ac16acc1b05ab302c16acbfb05ab2f9416acbd1034f2f140d3cb13178d045e62f8117985e045e5938c308063317c018cc4500632cac6234029805200c61798031808600c6174803185ca00c617f803185c600c662d803198ba00c66228031988e00c60d3803197ca00c65fd8031981600c660d8031985600c661e8031987e00c66178031985200c660c8031981200c65fb803197c600c601881179772045e5e68117822e2f12018cbb1006300c45d941a785ce069e17181a797a2069e5e981a7978e069e5dc81a7834e2eca014c2d500530ba4014c2e50053010c014c2f300530bfc014c2e700530b8c014c2cf00533104014cc43005330bc014cc2b0053306c014cc0b00532fe4014cbfb00532fb4014cbe500532f44014cbd300532f14014cbbb005300a4185cb9d17450bce17f82f385e62f9a17fcbdb05ff0abc5ee42d585d20b5616a8c2c85d3307c174c00318410b5617282d585aa3072172cc0f05cb0ac460842d580860b5616a8c0c80870c2c021c2f300872ff4021cbff00872fb4021cbe700872f6c021c04317b90b5616a82e58616300216ac2e505ab0b545f542e585d20b961728bd885d30bfc174c2e917850bfe19082ff85fe2eba190cf8706433e145cd430b85aa0c2e1798be885ab0b9416ac2d517ad0b9617482e585ca2f02174c2ff05d30ba45d642ff9f0a0bfe7c18b9885e70b54179c2e717a90b5617282d585aa2efa172c2e905cb0b945d542e99f060ba67c08b9685cf0b54173c2e317790b5617282d585aa2ea2172cf8105cb3dfc5ca42e385aa0b8e1678ba685ab3dfc16acf7d17250b3e7be82cf9ef62e42165c2cb1e850b367a082cb95ce3cfa005c00b1c490b1e0058e22858b002c71042c38016387a160c00b1c390afe70d800b95ba3862004c00900172d8400542bd80120af65af800a800f0024003cb5d00150016002800796b6001a15dc00505772d6400342b9800a0ae65ab8006856f002415bcb370015000e0028003964a001a000c00100072c7c00142b580020ad658e800285670004159cb1b00050ac600082b19632000a157c001055f2c5400142ad80020ab6587800285572ba4155cadf15f50aa657382a995ba2be2153cadf054f2ba457b42a595ba0a965738af4854727e400542a193ee002a14fc9f300150a764f6800a853727ac005429993d2002a14bc9e700150a464e0800a851f26fc005428d937a002a145c9bb00150a264dc800a850f26a4005428580160a164ce80088507002c141c99700110a064c4800684fb261400342719306001a133c97f000d098e4be800684c325ec003425f92be001a12ec95d000d096e4ad800684b32554003425792a6001a12ac951000d09164a78006847f2534003423b9282001a11cc93b000d08d6003823592720012119c007046724dc0024231800e08c649a80048453001c114c9330009089e003822792620012112c007044b24bc00241fd9236000a0fbc7d7000507d63e9800283e71ca400541ed8e4a002a0f0c7230015075e38f800a83a71c7400541d18e36002a0e5c70b000507263478006838f1a3400341c38d16001a0e0c689000d06e63438006836f1a1400341b38cfe001a0d7c65b000506ae32c8002835318ec00141a78c66000a0d2c4f50011068e2798008834313c4004419f89de00220cec4c70011066e261800882f713040044179897e00220bbc4bd001105d625d800882e712e40044171896e00220b7c4b3001105b6258800882cb12bc0044161895a00220afc4ab00110576254800882a700240a9c4a7001505460048151894a002a0a3c009028f128c0054139801204e624f800a824b0024092c49d0015048e2198004823f10c40024119885e0012088c42d000904361fb800481fb0fd400240f387e60012078c3e9000903be1f3800481db0f9400240eb87b60012072c00501cb0f6400340df800a037e1eb800681b7001406dc3d5000d036600280d987a6001a06bc00501af0f4400340d1800a03461e78006819f0eb400040cd87560002065c3a7000103261d28000818f0e8c00040c584c60002061c25f0001030612e8000817f095c00040bb834e002205cc1a5001102de0d18008816b068400440b3833e0022058c19d001102be0cd8008815b05ec00040ab82ee0002054c1750001029e0b78000814b033c00240a3819a0012050c0cb0009027e0638004813b0314002409b8182001204cc0bf0009022e05d8000810302e4000407f816e000203ec0b5000101ee059800080f302c40004077800201de056800280eb000403ac0ab000501ce00080738152000a033c00100cf029c0014051800201460528002809f0004027c0a300050136000804d813e000a025c07f0001012603e8000808f01ec000404580f20002021c0770001010603a8000807b01cc000403380a20002018c04f000100be02680008057012c0004027808e000200fc0430001) (ReplayFast.packedGroup 6 0x12de57684b78b7a17b225ac0070969065e0cb84b78e2604ba259c50f0bc512c629384b18a3e0aa2257c50f092112b6433889c8957216456c44a98d2e12a635582a685c30b8456b44a78572129e2b583ea889f2bbc227c60f089f113c253c5270551129657684a58a1a179a0a6c6db029b053456c44a395b6128e389889689430aec250c593094311841ff449f8aca127e59d855e893b290424bc5e315d91246563849195da1246577848b8b7e179a244cae509130eec24943898dbe0e2637082a6870f2b841c3c38707132d3c1c44409882a102620482a4890f218444e448388362b8223fc41108ff1014152447d8b7e2bb223dcadb08f72b1c23cc86f113911d62f48aec88e725cc239c971025d079e3b481e783ce2b5a22aced108ab001476943f78f660fda229c3190699114656d845183260d12227c60f089f067c309444d837e2062225c98d0897263c1534449957e2bba223c7a7055511163f5881c8887038c221c6a108871a74220c163087f023c568443d951210f65c48a84887725c421dc97508772b8421dc3c1091d10e63f5881c886f15ac2f14431800e10c650184308337066c154443592d610d64b182a68867018c219c64f15a110c645989b2836706cc153442f87e210b63b382aa88570c34215c327070110a6287842784de156a20ec3c915c9105e52b8417949e105e56b84178b2a2bba0cbc19715c9102e3a7840b8e6a0aaa203c1cf0491100e2e08403952a2bba1fec25107f7084c1fdc21b05510fe630a8aee87ef1ee41fbc21707ef0aac1fbc2bd05510fd620783f588060a921f9c61315dd0fc656b83f18eb60fc63f6884087df2b6c1f7c189112d0fb644b8ada87d32b2c1f4cadb07d3062c572438b87162b821f3ca4115a90f967bc8f8886530ca474e43e386523a6a1f0c3291d310f7e1948e9685cf0b9c6b043dd85ce357a1edc2e71ab90f661738d5a87af0b9c6ac43d585ce355a014c02919e1045608a8cdc87a7045466d43d1822a33621e7c11519ad0f3608a8cd485e70bcc65b43cb85e632d21e2c2f319650f0e1798cb0877f0bcc6574043808632921dec0431945056e0ad8c868767056c642415982b231421d8c159189d03a60748c34875f03a461942e985d230921d6c2e918450b961728c1487570b94609415782ae301204bc09717e50ea604b8bf085ff0bfc5f043a785fe2f7a16ac2d5176d0e9616a8bb4859f0b3c5d243a3859e2e8a1cdcf7b171d0e565748a6087272ba43fe439195ce17321c7cae70af10dae56e836a871b2b441c6c035071b2bf401b4381913a2b6a1bfc82d05bd00fe01f8ad086f31fac1bcc37506ef160456b43758fd60dd63fb837185be2b5a1b6c4dd06a10da656a83678e7620621a8c3c106a3143c1a8c2730ab50d3e56a834f86320d3e188834f95ae0d3e56c834f8fd6206a1a3c9d515190ce63ac83398ec20aaa19ac75d066b1db415543338a4a0cce29682a886533a4c194c0011d290b9e6a982e7856a355208bc49115c9010e0ad80439916010e021811685c70424171c10b05c72b5c171c2a505c71adc171c2b9054d056e0ac815b85c6056a021c2e30087010c62c415981d205660ac8c3685c70564171c2e7187503a661780e99862038e07180e995a603a635480e981d22b420adcc5502b731ac0adcc6d02b700c4627415982b2056e1748c2682b305640adc2e5182d05660ab815985c6301a0abc09702af056c5fa409797da025e5f78093812e024e56980938cda024e0498ad080530454014c02919bd04566688115856e334a014c029022b010c08ac2e7022b333408accbb022b0c8c08ac157022b31bc08acc57022b316408acc45022b30e408ac115185d055e17981578052055e0ad815785c6055e172815785ce055e1748157999a055e1918157999e055e65b81578642055e65181579912055e0ac815797ea055e603815782ae0ca660b8329984e30ea191ccbd064732ec191cb3118bd0c8665e832199760c866488321966a324a0abc15b02af0b8c0abc2e502af0ba40abccbd02af32ec0abcc8902af322c0abcc7702af31e40abcc6b02af31540abc15902af2fd40abcc0702af305c0abcc2702af30dc0abcc2f02af30c40abc15706431b8c569415998f2056663b8159997a056665d815997da05665f7815982b20c863728ad280530bcc014c02919710bce65582f3856632b2014c02905e70b9c179c04305e7329c179cca905e73244179cc9305e70bcc190cc3906433164190c11706433224185cc7706172ccc63c4117822e31ba179cc9305e73244179cc2f05e72ca4618404385ce010e0218c3e85cf0b9c179c2e918510b9e17382f385ca3062173c2e305cf0bcc604402982b600a2171c15b05c70b9c5fb415b82b60b8e17f8be282b70b8c0adc2d502b70b3c0adcbcd02b72f3c0adcbc502b72f1c0adcbb702b72e8c0adcb9d02b72c1c5cf40298052056e173815b85e6056e021815b85d2056e172815b991e056e08b815b98de056e646815b98f2056e63b815b97ee056e604815b9832056e614815b987e056e62c815b9872056e61d815b985e056e618815b984e056e60b815b980e056e5fa815b97da056e5f7815b82b60c2e3758ad2822f010c08bc2e3022f0bfc08bc2e7022f0bcc08bc2e5022f0ba408bc031022f045c185c1a7061730f4185cbcd0617315c185cbe30617)) (q (ReplayFast.packedGroup 6 0x2b44184caed06130664184c41f06130f1c184c3b506131804184c6f306131254184c66d0613153c184c5e30613179c184c3e706130464184cad506130d9c184c7e906132064184c81b06132274184c607061309a4184c1cf0613211c184c33106131874184cad90613020c184c5bf06131984184caef06130c2433ac86f0ceb02a433acad70ceb2bc433ac0550bb919b6151866d853a19b61dd866d879219b61e0866d95c219b6334866d95a219b6576866d8cda19ce30386268cdb0a8c336c29d0cdb0eec336c3c90cdb1804336c6f30cdb2bb4336c3670cdb0f9c336c50f0bc518c61508631854618c614e8631879218c61dd8631878218c657086318cd218c6568863195da18c60cc8631853e18c61398631869a18c632d86318f5618c656c86308cd32b8c334c66b0cd3229c483466595b6199613984508cc70664331c7130cc72b6c331c273068919863f88661852a2b5a32fc1b50cbf0734258465d8e76207a32dc6070cb709cc313c50f0be9059e569816795c6059e0b3862782d2189e04986279612189a32cc81f15a9195e7b88f728c9f1fac25541bf837e2b520ccc1990c9f1c5c56d46459e9a191620b8f4e8c873d14321c3e71e8d17463f585d08c830c1c56c463f8a320932220c81b08832074220c0e308832db4220463d8a1e18f61e4863d878218f6126863d8c522b8231dc50f04a105c62af817182e2156a31cccf30c731da467a46378eca2bca2fac5f504a118a604a862889cb139431bc9e315c118d65718635920a18d65c089028c67106c319c069024d18963128ad08c630c44318c30d0c630c4c318caef0c632b5c318ca4d0c590e2e1c2838b960a0e2a317c2ff012d18b65608aee88331064247437b9c4e0dee45a8e2886e738ec1b9ce3d06e70dcc1bdc37b15e118a65718629812618a60478627920e188e4538ad08803100408b440d89261036247840d881a17b230dcad30c37058c30dc1690c37024c30dc0950c37023c30dcae30c372b4430dc9070c37229c30dcae10c370f0430dc61b091d188657686218a1e179a30fc6ad0c3f1abc153461d849618765a082528c37100430dc40d027d18565618aee84eb09d430ac7e915b509e613c86158a1e0932306cad50c1b2274306c847103d181e3dc8607843a2b62302caef0c0b2af4302cb7d158518064828ae28b972af457743318662172a2fecaed0bc517de3268798873f2b8c1cfc39d073f2c341cf45f5961609322f6c4590bdb118415245018e8614022f2c08f0bcb06d412445e18326177e2e485df88fe17762cd85dd820e04a22e9c6530ba727843cc413f827604fe09f82a48ba32b5c2e8c8611081077656c81dd86060776052830683ab07740eac1d50551173e2f38aec8b3715e42cdc1270b372c842cd45cd91ba17364738af286630c9c198c86915b10c7e18f83318662173656d85cb90e22b5a2e4c0f70b93035409845c3916e170e45f852a829305242e1c14d054907660ec85c383b62bc22e0c86711350b7e56b82df85ba0b7e16f85c1820217060ec8af08b6f2b5c2dbc29505bd0e661cc8ae286cf0d9c56a45b5816a16d610985b586ea2b622d9c1f1055116c63838ad28b5f1c4c2d7cad30b5b023c0b145098a122b5a2cec0d50b37039c15245998b32166e2e58aee8b332a542cccaed0b33172456c459793b6165e20b8a8c8b2b1254572458f8af2163620f8ae48b17105c2c5c58115191626568858981361626051803680c72b44031c09b00c7028c031c063007d161656b858585ba16163fb8585852a2b622c1c9730ac115e60948579960604b216ec2dd15ad0276437809d90ce027656b809d95b2027614a82dc81332b5c04cc09d0133026416e4305860a2b6221bc43715d915de0dd82488aeb2bbc2bacac70aeb29342bac86f158115ce19985738ac615ce29c8573945e10c22b7c1bb0adf023c278456d86a60e622b0c9d91509155e0b18ad28aa3144c124454b81c2152e06982a48a932b5c2a4c7eb0a9321e4420438387062b822a2cad30a8b1c0c2a2cb710e0d14fe188834c8a7714642f34539943214e650a82aa8a6f15bc40c42db85b62b5a299ca1f0a672884155452b8d9214ae3698af28a532b4c294c4a90a530a9c294c6cf0e0510b63ad842c8a4b038c40f427f84fe14963ef83448a472b44291c66b0a47229c312452195da14862de85e88a3b2b5c28ec33105b1146e56b851b95b2146e3f5851b885e146e3d5885a8a2b09cc28ac50f0ab514263f58ad8837f06ec0dfc1bf0a132b44280c6a5103113f6258856289f311fc57244f7836213de0e284b0885f2b5c217c42f108113d6520881889e71a94279c743103d13c613984f18a1e0922212c973084b109457042d985b22b5a277cad109df2c3401c44ed8bda2bb201cc03915a10dae571836b95c20dae454836a89c3138476044db89b63c42275c4e11d8513a62708ec489cf136c78944e19d7a138615d8ebe89b73c3426dc2bd1e1d111e3d5844689a3116424a44cf95ae133e43084cf8fd6133e36c84cf8952133e12b84cf84aa20fa22ac4551da9131e22a8ed6898b115476c44c3890a130e304855e88db3b94236c46d1dcd130679684c18a663cba25fc861097f219c25fc869097f2b5c25fcaef097f160416c44bd8ab612f62af84bd82be12c225dcaed09772b1c25dcaef0977143c25cc5bd0bcd) (ReplayFast.packedGroup 6 0x3d42375c6651ad91b9e3328d6e8dcb36e46e046d59b72370a365cdb91b891b066f08de88d7f37846f546bd9bc237b235dc3131bf11ae61898dfa8d5b198c75c46a98cc63aea353cedb1dc11a8e76d8ee28d43196c785469f8c9e3c6a34dc63f1e451a563328d708d270c4c6fe46298c523d92021c04319dd1a3e3218f4a8d1b19147a9402980523422345caed0d1716fc345c50f0bd501ae034806b80d6233a344c0e30d131a94344c1270d13017c56846878e861a1e39d868795a21a1e04784068d0b1d0c568423f95de08fe11f868584aa2afa210c42115c91a0e3a386838e861a0e21f84f08d031934340c6550d032b44340c0dd024d07463cd81d183a21e6233fc9db0cf71f9c3cc41b795aa06de40e81b7836e206233cc50115a919de0e382a68ceb276c33ac9e50ab505fe0bf8675825a19d6055834c8cdb0784155466995ca19a60c9848e8c271d0c309c73b0c271d1c309cad10c27023c1254495849a12561248495839a0fda249caef092716fc56c41c1837207060e084aa877b1fac40f43a38d9e0e8e36c82a686471d2421843218e8a0c86398853886370c6c190c87d15ad0bfe2498ae485e716f430942d5903e2b520d3cad1034f00d40d3caff0075050e24a8ae48237050c1524115885a210204bc1a718cd00a60148043822a010e16a804382b2010e074804385d2010e172804382ae010e04b804385fe010e16780439796010e5e280438086046e664811b9976046e1d8811b8236311216ac2d505e7056c179c04305e73324179c32318cd0b5602182d599960b561e582d599920b561908c9e834f069c16ac03105ab0ec463441a7834e0b5616782d597960b5617f82d5812e0b560ab82d585ca0b5617482d581d20b560188c4a859f0b54167c2cf05e70e6c179cb8d05e72e2c179c3a305e72e74179cb01173d010e179804380860ef61d983bd98f20ef663b83bd877a19a664886699666324a332cd630ccb09d46b243138cca0c4e56c83138cd20c4e56d83139be20c4e1898dee8ccb1994336caef0cdb37c4336c87b1bdd19a66f88669866237ba332cdf10ccb0c7c6f746639d66198e15c8eb48cb73c1432dc0071e0d193e78b864f89ca3c5231fcf1d0c7f002478f46298c5218fe56c863f95da18fe7b0863f88063d7a314cf610c5316647af461b89620fe22f3c0950c7d0a761f385e2839f105c0e7ca4d07e506663ef85d2831b389c0c6c8a91c5104ee71d813b9c7a04ee463813b91762bca07ecaed01fb143c07ec0fd02770f0409dcae1027704ec0c6c973031b06340ccc9e1150906361f385e28277063409dc2a302770a7409dc3c902770eec09dc3c102772b8409dc13b033319a40cccad103332bb40ccc65b03332b6c0ccc713033306640e7c579039f27840e7c18d039f0a8c0e7c29d039f0f240e7c3bb039f0f040e7cae1039f04ec0e7c669039f2b440e7cad5039f179c0e7caed039f0f9c0e7c601039f03f40e7c65b039f20640e7c1cf0c37206c30dc3c70c370ed430dca8d0c372b6c30dc6070c3719cc30dc61d0c371fa430dc2690c37020c30dc89d0c37209c30dcad7064f03ec193c10115e109fe13f864e831b04ec0c6c29d031b0eec0c6c2a3031b0f240c6c5e7031b0f9c0c6c60106d1058e39d87988277179c09dc3c102772b8409dc3bb02770f2409dc29d02770a8c09dcad30277063409dcad50277290409dc163027704ec193c61b15a1058e56981638782058e57081638792058e14e81638546058e3148163864e058a30dcad30c370a7430dc18d0c370f2430dc2a30c371eac30dcad90c37037430d465d949a2a2a327c7df15b518f6570863d854e18f621a863d950e18f612d88d08c630354318c0e70bd9183602f85dc8c031bc4300c6f30c01179e57685e78a1e178a193c0e3064f181c193c61d064f1d1c40c40fd81fa2bb2183c83f15ad059e3268ad082772b8c09dc8a7027719bc48340fd854603f614e80fd879203f61dd80fd878203f657080fd860e03f656980fd831a03f60b380fd883e03f624a80fd95c603f614f80fd854203f631880fd8f5603f62f380fd8c1a03f656c80fd920e03f635e80fd827603f645380fd915203f656880fd8a9e03f609f80fd8bda03f623280fd821a03f607e832795de0c9e30a83278b960c9e5be832795ae0c9e193863d85ba18f614a863d8cba2b52318c2a30c630a74318c3c90c630f04318cae10c632b4c318c6070c6318a4318c63d0c63155c318c2790c631874318c26f0c630374318cad10c631934318c74b0c631e644f0460d8546183614e860d95a618360b3860d95c618363d5860d95b218362f3860d920e1836453860d91521836568860d8a9e183609f860d821a15e22f3cad30bcf024c2f3c66f0bcf155c2f3c0dd15a1153e07384a686132b64184c8610c9d0c1e1518307853a0c1e1e4830787760c1e1e0830795c20c1e334830795a20c1e571830795da0c1e20f830780120c1e33283078c620c1e184830781260c1e33883078de20c1e33983078c0e0c1e3f483078c3a0c1e2a98307839e0c1e0da8307839a0c1e56a830785520c1e29b8307913a0c1e3068307903e0c1e198830795b20c1e3308307860e153e2df854f95de153e437854f95ae153e2c385b8861318c4184c2a306130a74184c66306131994184c3c906130eec184c3c106132b84184c6690613))) (q (q (ReplayFast.packedGroup 6 0x11dc0aa40718a7a01c204bc09702b51f5604b8c808fa7025c3ea43b187621f4a387c3b10e1d13862708c7c89cf139c63e40e981d231f23eac4e119051f4e2738c828e1f03a4641415981d20562314c6291ed51c1e3838f6a85973ccc16544c7898e3caa382c7051e55115622a870e8df71bec38747d188aa3bba3e4c6fb1ddd0ca673e83288def39f437b47c79cf61bda3e1ce511cc91ef67278e648f573944733400b801638e236ac00b1c6d1ab636a8e3687b31ab41ec46a98d520f6235fc6ad0d7d1c7e35486be8e3b360c6cd46659b063672173cd3905cd13ae69c8664805300a469043cb8052347a1d9c3b30795056e0ad84ea89c3138463140e981d2318a273c0e909cd1c6e7b78f7287372e741cd4709973e0e6a26dcb9f09b513162628f2887bb0f74384470f87ba3bc2385c3dd1dd50f6e1ed8ee88e130f6c77640e981d2312a04bc0e9012d138607484e08c533d7431447079eb618a2165cf3b05950b3679c82cc898f3bfc26347059dfa131a22aceab08a91bee754845486533a4419446f79d1e0ca21f1ce8d07c51bb674583e287c33a241f046eb9d0e0f821efce8507bd1b9e74183de8dcb1b94720415782ae38ba372c1571c55002e70b800a8dab385400542c79c260b1a365ce11058d0b1670682c48587382c16146c19c120b0a160c6c105810afe70282c082af055c15f46c182ae381a1eccddf07b11afe6ee83d887af376c1eb46bd9bb20f5a1eacdd707a91aee6ea83d4879b374c1e646b99ba20f32189c6b906250efe6e6831282af055c1df46b982ae373a356cdb70d951aa66da86ca8d4f36cc36a46a39b621b52350cdaf0dc91a7e6d686e48d3736ac38746959b521c3a349c6930e350ebe6d2871a82af055c1d746939b4e055e0ab8d888d1f36340abc1571aed1a360ab8d7a85cf353c17346659aa20b9a1d6cd4d0759198e6a583ac875735241d5465b9a8e0eaa1d4cd450751193e6a183a8874f193c1d343a59a7e0e9a0abc1570749193e6a0815782ae349a322cd2b02af055c68646439a22055e0ab8cf68c7f33ec0abc15719c918be0ab8ce887a7331c1e943d1998a0f421e7c62f079d0ba666083ce82af055c174462f82ae330a1e5cca1079513ae64f83ca878b32741e244e999360f121e1c4e907850b9664b83c282af0b940ab44e999320b961728c7a82b30b9463f409782b2025a1d8c3b1012d0b961728c6089cf3194172c2e5189113861728c4c859f0b3c31743e59eee0f921cdcb8b0735136e5c6839a85970b2c34642cd859a1912165c2cb0d1d0b361668642898f131c34d44c5898a18fa263c4c70d3d1316262864e898f131c27344c5898a136a263cf030d411316780865a88ab115435143dd87ba1a9a1edc3db0dd9115627084c487bb0f7426343db87b61152270c4e11d9d0f761ee8ecc87b70f6c76544e18cc613a21eec3dd09d50f6e1ed84e08cc73ac435443dd9d5e1ab21edcead0cc50afe70182be87b31af434943d78d7e1ae21eac6c10d750f3638386fa86271c2418943bf8dee0efe6e58704875f368c38542e785ce1a521d6c3dd0dcd0eae1ed86ea87530f6438e43a787ae1c7a1d2c665074b34f41ea42e9997e0f320abcc95077d03a60ab80e885cb0b941d7415782ae0ba2172c3a50759055e0ab82e4874b0eac1d2cc03074b0ea41d2cbc9074d0e6e1d2839b87362e823d4c6530f5319543d2c0e3024d11062208ad48b5f1c642d7448f891e2b92336c43b15c9153e329866c896712cc576440f881e153a341c73b0d051a2634e86888d03194c34045e38bc62bb22e0c5c115b514062808ad4813b0cc404e44f389e62b523cbc34515b51e562438ada87d70ae41f5443988722b523c5c48f15c91e2644e8ada89df13bc01f44d189a22b92029c2ad00a50c0e1818ad885af0b5c56b460f8c1e2bba3c3c85d15b11df644d8ada8e1b227c56d42b385661c323bdc85515b11dd642b8ad8870b0e14570476d95762bba381c70315a500ee01d8ad0806f00dc5684761907a2b5a3aec85b15b11d6e4218ad68eb3210456b4757903a2b523aac81b15a91bfe37f8ad28ea700144c5469180061a42171c0f905c51d464698ae082fb0acc0be43ff85760ffa308c61115dd0c061808ad88c2f185c577474b920e2b8a1cac00713650ac620b8394817b0ac405e434b86962b6a3a4c34515b50d261a48ada8933126457245eb8bd62bb2380c70115a51bf637e8ad28c5718ac568474190322b520b4c16915a50e761ce8ae28e7f123c572473d85720faa01ac03515a119f6158867c8e732344570473791aa2b8239ac8cf15c10a2e14f828a87ef088c1fb4733849a1cce124873384361cce109873382ca0aa2397c3bb0ab51cb64808ae28b33018409344038b32100e2018ad88cdb10cc336c64d0cdb1724568410781ee041e08382a4873f0ae44a5411182220e7a145c28b0cd91cae216879e8cef1bf433bc5b10cef08e433bc2670ced1ca656a87298d3a0da2132c2b504c91c9e57287258776123a391c7ab0e4728043e747218fd61612167c2cf179519963328d668e3f19946b4471d8cca35aa38dcdb91b791c3e6dc8dbe8e1736e46dd47099bc23792383cde11bcd1c166f08de286270c4c6fa46fb862637da37bc3131be5198e3318eb68ddb3b6c76f465b8cb63c22327c64f1e3118fe31f8f208c87190c7a446458c8a) (ReplayFast.packedGroup 6 0x233c2af491389ba24461e0855a921f157c487cb4f0ac51b7e63c86df8dbe31da0e1c1c3121f0724255490d951a24365c18a8a86370c7c18d490b8c9a1cd2212c42512171654485c12d1217046408349098fea1d52483c4ff05512346468879e920b05c4482c55f120b134c467490381c604aa480c2cb056f3cbc15bc2b71e5923fe07a82a491fb1cec46948fb9d4223ee20e8e9e856f0adc19948f98436190247bce3d11ef2d2c71d43639c4e0d8e1b18e2891eb0c641a448f1861a0d22477c7310cb1051663c8145828a31da36dcc790db71b6c63b48ed9afa363a475ccf511d722cc67948e79a4a239e1fb8d2291cb3114472c109188d238e6c7869491bb016c46ec1030251236e73588db96a239a2191c9d1064523663a1879c915b389c456c8ad1c51235e4e388d793a20aaa46accf511ab0cd467948d38e56234e21688d196de1e82358c6b90d633a94358c6c10d631bac358ce310d6339d4358ce431cb10b8e35882e2919f068c15448cd8aae2336599816a919714bc30b48c78e8a231e39882aa8d0b10cc342c0610d0b1a143cc48bb820e04b243bc877117729343ac48b1988a22c63588c468dbb363c45846d18dba1b42406cad7101b2b54406c42f101b21b440648b3866a22ce00485b291631a54458c6b90d811f4618987d19cbe1f4673c87d18dda1f461df87d19cb61f4673a87d0915f1d3456846d182921b4636888af85760a9a455ca5315190236034808d8812049a043c087011b0234578489f83262b92085c10b054922062128881883622063b78a868ee310b43b8ca530eb11dbe4f08ae086370c6c577453d8ee21dba158c881056314f4158489d94a20aaa44dcee511373b9c44dc45d11371194152476f8ede0aaa441cadb1107064c441439d83420e7244cc6a515a108fe577823f949608fe11f8a8a912f04b444bc87d112f160c570488b81ba222e342874091072b6c441c2730e9121f6096887d962204c243dc6dd10f71b44153487985961c1a1aace2706ab0d5471448759a4a21d610e8d2290e70d4c439c091006921c64f0881490db2b54436c7ed10db1cc43ab46378ebe18da2dbc3750b6f16dc56c413f95a604fe09f81688887110c436c69d15a51ee63dc886d8f660aaa3a3c273069919263a38ad4877319241dcc65307732b441dcc3b915c10e2e1c58ae087732b8c1dcc3b90ad921ae577886b863e183a04ec585013b0274434c31f15dd21762ed856286870d0c1f6485b95a6216e1d185b090b32b4c42cc3a30a8910a62718429878210a242bcd7310af19846ba48558a1e21561e0817090a73cbc429c3331e59214673588519cd2214641c885191be2bca1abccf506af077c67941138ae20d5a087c113021f043c15245b383ce16ca15bc2b70a65210e4f08843902a19d2420c11d05b915b6571856d812215b241fca3d107f2754542483d939620f6543883d851e1e7a0a0cc790283050463b48399cd620e64758e68833b0b740cec19d05c115b62b68ae2815f02bc2d945af8b5e2b52419c1d505b120b605b819a8ebb024c3ae464b95c2192e325882d914e1cd2411c9c9104520a64e588298f3e20a61478a889047274c155481f89260e0240eca3d103b274c40ec8a5072916be28785ae9033132440cc4d30551205e4fe82aa8e333b9438cc7fd1dcd189679786258a663cb204ac093012b0254312c08f0c4b189438cc8a715c516be38985af95a616be24e85af8b5e1c6638c881788861d0240ac3c115c11ff64ca87fc87eb2b941fac2a507eb0fd440ac4650b2916be38985af95a616be3a185af95a216be06e85ae86af0d5c39e481395ca204e2ca8813969a0bfa407c35b0969203652982aa814b0294406c09f05ad20264e4880194a62a223ffc5f90abd1cb656c872d88061cb6249872c8ffb264c153446f833e158a234c46908df11bc57847fb9cd61fee4728e688fbb39343eece490fbb1f1c3ee47f9938a1fe65248a8c8fe30f043f8c4e30ab51fa61fb872c8fbb39843eece5d0fbb39dc3eece730fbb1bb43e8c6eb0fa33a9c3e8cea50fa31f443eec70b0fbb3be4382449390c2124e43784928417082c15447d98b761f662e287cb95de1f2e4338ad88ebb1f2c124474b90e61d2e43184928e5b1fac3ae441995ca10661e0841884c31cb4130c74b04c308e4130c261054d1f5e2df87d795de1f5e29c862c8fab2b5c3eac75b0fab1d843eac7eb0fab293424947d39cae39c23dfce571cd90efe7168e3e862738b472242c3877e0b0a15fc313057d1a6e1df82be8c7f18fc34d46e59b161a6a1d7cd8b075d0e9e1d38d78874b0e946bc4441888234a2349cd0f1a511a3e2208d2e8d1b343c697464599ce33e2174cce719fd0b3e16782e885cb0b9417441578dca055e0ab82c185820c4e18986438d2618fe347863f8d1a0e9e1d3862f8c8a11061e18642879f110456943c38c7e0f0e31783c3879e0b3e0ac83c281d30b3c074470f859e1c3a04bc2cf012d1dde16787d48dcb0b3c3724157859e055a160c2cf05810c4e16783128d270b3c349468f859e1a3a346c2cf0d190e9e16783a68c8b0b3c3224643859e190a31fc2cf0c7d18be167862e879f0b3c1e743c3859e0f0a270c2cf09c1139e16784e682b30b3c0ac45d9859e1f4a1d8c2cf076114f64418a6488ef28ac3bb436f95361efa19ec33d0bb1056e23b836e82ab)) (q (ReplayFast.packedGroup 6 0x2686210843c92772b6c49dc7e712772b243c4475995b61d663f3875995961e22358c5e90d6317cc2ca43d18eee0f4627483d187a21ac649d86b195ae1ac66d086b191ca1ac634f86b181d21ac635d86b185ca1ac616286b185d21ac63ac86b19c661ac669686b19c8e1ac632786b19cba1ac66be86b19cf21ac66c786b18dda1ac634a86b18d62015a4cfc2551519267656d899d958e17024cbcad7132f21844cb42458e6e0916122873493372b444cdc6a51337193429149998c2226665a286168093012457849978fd6097a4c9c99315b5265672389959c86265672e89959cb2265673c897293271f9c1f649918d4a264633586fc931706ec568418d86aa06360c68ae293131c4c4c4c69d0df9261e1d1898790b2261e3808987931a12a24c2c87115c9260e043824e93032b6c4c0c8610ef925fe1ed8efa92fb2784542431f95de0c7e18f83f292f721bc3be49798122093a419c83315ad06ce12f81b383661d6a4bbc42112ef107c54248af95aa22be07188af81ba22be4578740813b02743aa45a5882e16962d28a8a92eb394c4bac8f7077d25ce73a897387c625ce4b488fa92df119c57847518ea225be5c0873891f7254447dc8fb12df3a9402b413d876a1cfa08dc13d023525b61f1896d80ae25b675289698dd625a61f0896991b639ba4b2c5810b71258659e87ce88cb11944b0c45d12c31ff44b0c0030549109e289842692bf027c152495d95ca25761e0895d88361cfa3accd130eb334543accd0b0eb30d5c322425f8eb2097e12f875a8813041c204c40902510f2657283c987921cfa3e3c433025111563e384559cee115637684559d4e115673984558dd61156752845588aa2576737895d8dce2576751895d82ae2576263895d9df2257677d895d9de6257623683da889f2bbc227cad1089f006c227c709089f136c227c5ed089f0074227414998f2052663b81498db605260a48ad8829b31e40a6c14d18ed256e77b84c5898a3cc200dcad100371c2400dc01b09b52556622895581f2311a000c00115e523161e8893a83c7078c15447ad9a4a1eb63d68d2280af3a9c02bc45500af1c2c4aa403b918a38f2007c057001f003c01d49578c12045a1b1c36312af255c57248c5918a38ea4acc19315c9255e22c82fe86c72b941b1c47f0e7d044608882fe86ab0d8c1aac35515a1255677c87048a7b33d429ec53d19e51d9656a87658eca0aaa42bcd7310af35d442bc85712ab1fdc56c47ed8fda1d5a3b2c40b0ebf1fcc3ab45cd8bfe11d2216c75f085b1d94216c5cd0859254e050837092a33cdc4a8c4c10595230671e88c1918238ea4a7c5b319e50256047809595a202563a18094929b157c4a5c5f90b9d25264308ad8928f27844a3c9711509251656c894390c2250e433894395ae250e2c08aee926724cc37e494181222b42499c9330b6115462a88941849a25060588904927f112c380419b816a066a286c50d0e5d24f620d893d80c204ba496c73f125b04bc496c41d125b10cc39c491789ca245e2d48a84915b01842ee47dd925a1cfa2f4c5e915d91f4657687d18b761f4628184ec8e1f2bb4387c49308e91956572865588b21652321c8ad0c87245c3e843dd915a0f7648b87dc82af245c1ee406d8caa01b6036815685831954160c06d058118be32a862f80da190a1e1c06d0787195431742e78caa0b9e03683c2805300a417344eb805213aa074c06d01d11a3e036870e89c301b427044e780da139a0acc06d02b10ec603683b087a701b41e9c6550d1d0ba632a82e8859f01b41674097812e0f4a3bbc06d0eed1bee48b86fa8c7f195431fc06d0c7d115648b8454898f22b426346458caa1912382c8ad0e09131645684c48f93245c3e4470b922e1c2a1edc91707b5110603684418caa110215fc06d057f195415f43a780da0e9e32a83a69277195467549398caa33b2021c0431a0d24de37783ce926b043449ac1190a9524ce0dc893384ce0a9a498cad512631fac2794905920a156a497c31f125f2bbc497c86f125f219c497cad7125f10ac56c43f195ae0fc652683f092172b84485c8a7121524ae124892b84a224ae020892b81822bc2494c4331253017c3cd49238d3a1d52490cad312430e8c381491f924a247e494855a83471f9c450419b8346066a48ec73b080d0e5650583949237024c48dc671049124662938919899a158a1aec35d123322a4570420b841e082a474ce6b11d323a473448a395da228e2d488a38992228e3df85ea901f2bbc407c60f101f1844407c1730f7f16ec15443cb806e0f2e1c683cb808e2bc20dec4d5101d06b60d681bd837a0aa21cfc8a3073d0ece37383b387be0c2e46d87be8053010c014c3cb0053342c014c029061733cc185cb3919e9025e0368097812e0c2e649830b99220c2e18583b291b739fc46dc8db1d01245e763891788423b22456cf27115b144479240438086195667086558c92338a036cbc700db01b432acae10cab19545e2406d978e01b60368bc48053341401443b38eee0eca1aac355115b22b4570491594960a9a392cae50e4b107c39248e790ea239e4738ad8821f3114087c10f188d22ce57688b3880617aa288c51115d920ee713883b86ba38a230dc83b0c3722cc1b8403d8aae00f601e81688b5716ac54245d98c362bba1d8c3b10bb300c42ec4335866a1e7a467c171119f) (q (ReplayFast.packedGroup 6 0x7540e2c953054906c60d881c5838a0aa2253c3e711d9104e20984a6828331e40a0c141143d0d6e2b4835b89b20d6e1ad84b58a2e12d60e684b4941b0f9c23a44a786b2129a40fc943103f0fec56c45898b120a92320ce4d0c831eac02b40b38ad217aa058c0b1016702cc32043dd903e2b6a02bca1700af393402bce4900af398c02bce7700af1bb402bc32900af015c1eec3dd141b3a94506c9b9141928e62c083708917122c576496d988a25b65968c46929f253c67a48579c861c5e72c8401942e1002275c44515a90ece3e983b2880339d44b6437b88c2100208ac11515ad00a6021802989d600a61bd802995b200a601487178f5a34ea1bdc04306f721d42754043812e010e021837b9a020dee1bd871795ae1c5e38b885786ae342a1bdc09706f7010c1bdc6391a010d5642b8ad4831b06341aacae106ab0d541bdc37b15c513ae69a84ea946f28f43a04a3589162bb2519c24914670934519c0b1119d28c60488406812f025c517ccbd145f062465d48ed95aa23b639d84389077285c41dcad51077215c41dcd85107734b441dc3ab107735fc41dcd9310771a7c41dc6bb10770b1441dce3310770f7441dce3110771b0441dc6b910771a4c41dc69510770ea4476437b86f620ee41d8ad0945b028c152487390e62b42146ca17051b3934146ce61051b1bdc146cad5051b215c146cd85051b0f74146ce77051b38c4146c6ed051b1b04146c057051b1ae4146cea5051b1a54146c6eb051b363c146ce73051b35f4146ce5d051b193c146ce47051b34b4146ce3d051b3494146cd23051b0a343dc489d8ff62276474889d913a0a9a11cc239054d28ae1e08ae48b5b2b4c2d6c0dd0b59204e21e881395de204e2ff881385fe204e4098a2b883a1cd24b9ce5d12e7390c4b9ce7912e739644b9c32912e528963f7875494470f9c2f54395914a0e52510c9510e0d18d647086348aa302442a8c5130aa30eec2a8499b95a2266e3a1899a91f72b6447dc7eb11f70e8c255401d8e12007600e84da91ef285c47bca1b11ef39dc47bc6ed11ef1bdc47bce4911ef130447bcf3711ef0b2c47bc8fb11ef0f7447bc6eb11ef394c47bce7311ef23dc510ce431cbd287e3708ad8943b21d46964a1b9c9a286e7308a1b9cc6286e7298a1b91ee391a50ccd930d3d256e385895b87b6256e77c895a84c3229c1304a179d42285e20e8e9e942b2b1c5774a138e92284e1a68a138fbe284e18d88a09297252c2b24a118fce22824f5cad313d71bf44f5c9eb0a89283e13a8a0f8fc61d22506ce43141b1bac506ce5f1ce523c64788ada8a131f8c450446f95da11be27d846f88de173a187c317061f0c3c28449b395ae26ce14289b29413100c504c5bf0955281600c82a89407140c501c5c50b9d27fe56d89ff84e61d224fdcad313f7265c4c349f988960e7a4fbcad713ef0b844fbcb4505b5272657289c9880a27224fac5bb13eb13ec2e749f395ca27ce21089f3830e050a4efcae513bf061c4efc9df0259027e04f830493e316f42e749ef86321c320a9caef02a7054c4f7c5bb0bb127b656c89ed90c227b63f589ed86120a86150878693d7263c1d149e9941620724f3cad713cf0dc44f3c1d513cf16cc3cf49e5807e2796582803693c706244f1c19307d91efe23387be93bf05a44efc95f0b2922ae4e588aa8c7709d431dc7df0c75275e57289d78782275e20d873e93ab276c54649d38a1e243a4afc11f12bf04344af49d1951a274641a879e868706241a1c2750685273e1db873e939b22844e6c77d139b09d41a649c995ca27262308594938f1cec3b7492f80be049a19fc33f125f09d4497c92f070121a619f886984ea21a61f688698e1a21a65bf8868938b1a944e2c05f15a1270e0c489c386821c320f4c18903d30d043be41e383d2078a005cda10017025c005cd010017010c005cd17001734dc005c66300173604005cd9700171a8c005c6bd001700a4005c71d00171c7c005c6cb0017002c4e1ce3513871ddc4e1c4e9138723144e1ccfd1387344c4e1cd331387196c4e1cd7f1387364c4e1c69f13871aec4e1c2c5138738cc4e1ce4d13871eac4e1c0e913870b944e1c64513871a344e1c64f138735f44e1cd8f13871a544e1c6b913871b044e1ce31138739244e1ce6313871bdc1e849c194aa2a1a3a8c75115c1259620f8964937f104439e49bd8fbe0e0229bc53715d926ee22586fc937339544dcc8f71ca526de57689b78a32125a45ac8b515a126d613a89b58fce1d224d9ca53085d26c615186348c47188c56b45c78806171e2e389b189561f2e2de87cb8b8e1f2a4d7c177135f02dc15449ad824e26b609889ad81ee11fa311c6b7060d01ae02f806b8c4601aa37cc6f90aad26ae1f389ab95da26ae28785e29347268c570476f80c21dbe3b7893980be24e621987988f7f183c3dfc6110f7f16443df49078962241e2ae8907921e241e26589068087010c68e47178086346a04bc097127106566228195988e0656472819585c62b5a0c4c189032b2b4c0cac717032b065456d461b882e186a33bc67715a526a61de8ad493232644569498993122b4a007c00f15a1248e4918ad48d0b01a4342487790ee2b5a48bc3e7122d1d76324875c934f198432049a58b9e269608c8594934713944d1c9db06a1205e501881692eb39644bace5b12eb25d472a49a1883e) (ReplayFast.packedGroup 6 0x204e69687ff94d2363a2e2c5c511f11bbe07186ef8c921bbe5b688728b1321f42c4c0f7011912560c28ada89132b6c244c86f0ef9110e16c844396860b6a1b8c33106e3219c1b8c2dd06e30a4c56c4261949a24320bbc05902ef0404098417595c605d634c826082a719843ab41358272054a052c139014b13ec052c51f014b054c052c8690ac5018e56d806380c602965778ac680c72b6c031cae500c72bb4031c18700c72724031c4af00c72b64031c50f00c71884031c4bb00c71274031c49700c7100c031c0a500c713ac03140a595b202960c380a581c6029632480a58e86029640280a58e8a029634380a58c2602961e780a58456029637780a582d602963bd80a587ee028e0b680a38ae21622031cad700c72b6c031cae500c72bb4031c4af00c72b64031c50f00c712ec031c49d00c7125c031cabd00c71884031c9f500c71fb4031cae100c72784031c18700c72724031c75700c71fdc031c0a300c7050c031c5f300c717e4031c5ff00c70294031c15f00c715c4031c56300c70a94031c10700c709d403140a595ae02963d480a586e202962d9879c8147038c051c35501472b6c051caed014712bc051cad901472b94051c50f01471274051c49701471d5c051c7f70147061c051c4bb01472b5c051cabf01472af4051c621014727d4051c7ed01472b84051c9e101471084051c411014711fc051ca890147041c051c4170147018c051c27501471f7c051c0a3014b2b8c052c3bb014b1ffc244406395ae018e0c3806395b6018e07180638f3e018e3cc80638c9a018e5688063811e018e2d6806382d6018e37a806380c6029638680a5839a029605780a586620b5a051c4030147143c051c0e3014712bc051cad901472b94051c7ed01472b84051c187014709d4051c88701470294051c6ef0147266c051c7750147023c051c443014717d4051c5e501470884051c16b01471254051c15f01470844051c4bd0147028c09ac13502eb22940bac2a902eb10740bac3c702eb0ed40bac17502ef05dc409c73510272bc4409c43300a5029654480a5882e029656b80a595c202962d680a582d2029656880a58c9a029645380a5921602963ce80a590260296052891e957f107c55fc43711752af61aa8abd830e2af60718abd84de2af63438abd89d62af63ab8abd95ae2af63fb8abd935a2af64e28abd840e2af60328abd83f22af601e8abd95422af62b18abd93ee2af62988326814b029455ec15f0b6526c64d887ce92eb25d434d4abb8c8a25d64ba83ae878b1f241e2c4e9078b0f1455dcc9315731b6c07446eb8dd6254a557c2e50c8910e651e843883331cec0cc49a7934e2b62556c5ed09312aae6928aab842e348a554c9d315c1275e34989d78d82275e1d289d794a2275e1d789d79c92275e34d89d6954f2944553ce4913ad2a9607680368c3305b401a447188e2186236ec6dd14a12a8e3608aa394a22a8e7248a9c922b295c48ac3a9122b21d4349476d8b961db63b68915952624524f4ca6112e515de047857693af398c54e47ed830e275a205c2ab0817102c3f6474f8e9e27a2550c52f15430ed42b24a9f95a22a7e26d8a9f8e122a7e0088a9f802e2bc254ec313153b397c54ec8c5153739e454d401d803a2b423dfc4b10f7d2a561968af092e72b844b9ca1b12e73cdc4b9c4c112e70b2c4b9ce4912e7015c4b9c97315292a6e194840095332dfc386414182820a9a54ac7fb054d299600382a88887023c221c44314c915de1378576951715a42dc4a7f956e0c7a53cc6e7149d288651086568e5f144c3974a738d7629be1628a40884f0eec2134a6d9a4a29b63dc8d2290af2b8442bce5310af04ec42b497395c225ce7298973918225ca42bce5d10ad25be235896e94d71ae4535c2c514d71b04535ca4114d7294432046438a8e184225ac3af096b1a6c25ac643096b0c4c25ac9b9096b397c25a4a698c9e295a52cc6b90fd30b143f4c6c10fd3290452c475f95b21d7e43087e88e631cc43af4a5d94ba1592532c5e509f9298e35c8a618d82294252ec4850c1d296e1fd8a5b849a296e0da861c849b0fec126c2a9049b13fc1264a5994a2015a517c14118ed285e3468a178c9e285e52b8a179b1e285e34a8a1787aa285e1628a179482285e02b8a1794a2285e36089e58d7227961e689e59b8e27961d789e590ea25d634983a4907727945684443839a09221aacae506ab061c221418d831a20ea146c18d0519002e50b800b86aa002e517800b831a002a462c18d12e91f2651788c487a30d541e8ca2f07a306341e8ca1707a1115650b84548c870634321ca170c8501b61aa806d945e01b60c6806c85830d54160ca2f058118be1aa862f945e18ba1e1ca2f07850b9e51782e687a728bc1e942cf945e0b3a172ca2f05c91b560c686d4877f06341df46fb942e1bea189c18d062518fe1aa863f945e18fa38eca170f9111065178440857f0d5415fca2f057d1ab60c686ac874f28bc1d3c355074d0e961aa83a4805300a438ec3550e3919961aa86658052199252bc3551af929460c68e30949f285c7514043808634d204bc0971a05291e0218d36948b0d546bf4a4386aa3602520c18d1c65287e0c68e3492a7285c75248c9942e3a9a419c0971a011c5e1f3875689b338f426cc8c91c7512d673c8716838b2b5c0e2c569038b15ac0e2c833038b))))) (q (q (q (ReplayFast.packedGroup 6 0x222e071888a82cf073452d409595aa0256047809582ce025205bc0b705b90fe64a183f894a322ec56b4a4f8b7e1cb24afc95f0259291e340879891df09743a843298d2a0ca637283299b420ca61d283298c720ca243fcad510ff05ac43fc16910ff023c4cd47638ec633ca29ec0430a7b365c29ec6a30a7b1af429ec8330a7b34c429ec65b0a7b364c29ec69f0a7b1aec29ec2c70a7b00a429ec71f0a7b1b5429eca6f0a7b393429ec7ab0a7b0b9429ecd130a7b34b429eca690a7b363c29ec6950a7b1ae429eca610a7b392429ec0570a7b398c29eca9d0a7b23a429ec69b0a7b14f443f487394c221ce67e88728fe71fcc4774a438fb6290a30ec0c710d507e63a181f983f218763d287408a170924285c50b0c3929160da8a45839a0aa2521c863070129062a588ba94432b54510c0e314430d54510cb6d144324bc5684a1f93a22b4250dcee5143711a47734a0f8b2a283e39f8a0f818e283e0568af08ba3174456b4a038e8614da4e8c74313a319344ee46618cc22b62266c9d10701030e13780c3818613362b184cd899a280e26b820a8bef2b542fbc7eb0bef26042fbc7550bef1bd41e743cb96da1d52125c7eb0ea908ae4f0822b95aa08ae13a822b84d208ae115824b87da092e2ab824b82d6092e280824b8dea092e054824b89ea092e1e5824a86d705b41b5c0ed06d508ae13a822b95aa08ae047822b845617de56885f78c2617da0bacad502eb024c0bac08f02eb02540bac17515a127e6430870c93bb277433d49f18e0e1c6a43cc8790e35277e57089df9436277e07089df9ca6277e72489df80ae277e72e89df9072277e73c885693af19241fe44ff828e13fa4e6cac704c1158656585608d671624359464b882e192e4a18a8687cb192c1f246578cae0f9238dc71b07c920ee41d89cd81761c12400c9cb100126ce0e7890c8abb15744d9c9b30ab513fe27f83fc937b15944decb410ab926ce28584b092171074485c3c1121721c4485c90b136725c4570497f94ca1ee24aac97d15c11f8e69883ac8fa733f404b47718b7a11d20abc7d302ad183e56b860f850a1dc224aca0f092b1f8c24a410b988a042e623810b92aa042a025c04b04f1164e15285938b26183a091c1230b9d23163ef83ec86270c4c46249538f92254e1fc8953815a2a5237dc7e707d9192e5108aee87c3342c1f0cd2d07c31a341f0c6f707c3253c55743df8c962b42185c1850699055e1f081578df6055e77c815782ae0c2e53c830b86160f7a38ec6b505991c16258870585521c16265855c8c3b0fec30e44c78e16131e53c84c792fe131e38e84c68df71bec38246638e3a1c121efc3df149d0eb652383ac8087010c33148c9948e198a04bc0971a3120ce04b8d1685d320cc68b42cf859e0ba2172c2e505d10b0e1618a5087c70f8c46443e187c2254a163c2c7143d0eb61d68a428cc7198c52143ab8756291232dc65b1489046e569811b823605a21a4c9cd069126664ef8ad29147134c451437186e22b5a4b4c22513f118360c4860c8e631cc456a437b86f62b924adc9f115d914de29b8ad491eb0a0c4d948db937a2b6a458ca0315d91ffe47a8ada89eb192427a444d87ce1132221c44315ad06f628581bc8fdb1fb457247c993322bba0f4c33103d10e3e1f3838e8def349437bc2231a451b066c786c19a261b020aacee502ab1194773414f82aa053a376ce610ddb286c72a43a98752295a36fc4d50ab51b2e34f86cb9b1e1b2e35d86cb8d2a2962274c62509d30aac274c4e90595191637688c88b131b2c50f45759cb22a6a273c2cd09cf39d41d9c96907670ecc2ba44e19a5a1386322864e881321bc450414198ee050636f814086532abc349403189c200c601884e681a72b54069c73b0e81023604680d380d2034e2c480d381a61022070c6f701c30ca4070c8db1ced023606b808d81b20236070808c8dcf22c4373c2a70dcf3114373c6b7188d1b066968a688d6b0c4c35ac8c50d6b397c35ace750d6b39bc35ac9690d6b1b9c2bac9530aeb293c4ad447988f22b6a14cce4d05331b0414cc7ab154d0a5e14b8299853215d20cac7fb03291ace3e18a168c9f2b64327cdc70c9f29b4327c6b913ad19163ff869489d323a402b42c580860b1633182c594860b166cb82c580520b1635182c587b20b1635682c590660b163bb82c589d20b163e482c599fa0b1668c82c59a620b1632d82c5948a0b166c982c58d3e0b1635d82c5858a191652086459c9a19163d586459a26191669686458c9e191652b86459b1e191634a86458d721916360864594a21916724864580ae19167318645953a191634d8645875e19161d286458d26191632286b385ca1ace07486b3988a1ace62386b38d661ad635a885090fb07fc12444158d0a105643e8415824e105620a8106837b07340de463f808618fe331863f948618fe419863f8eee18fe274863f8f9218fe67e863f9a3218fe698863f8cb618fe522863f9b3218fe62f863f89c218fe172863f8c8a18fe68a863f9a5a18fe327863f94ae18fe6ca863f8d4e18fe35e863f8d9618fe50f863f8d2618fe1d2863f9b2218fe350863f8d7618fe162863f948218fe02b863f94a218fe360863f8d7218fe34a863f8c7e2aee4728d9e91f310cc093487f85ca2aea158c2b110fd229627487c884d709ac13248738d7221ce68988738d2a) (ReplayFast.packedGroup 6 0x1c64458071830e01c60e280718e7e01c64388071883a01c62e7807195ae01c608d807195de01c603880ad8fda02b639380ad95c602b643f80ad85ee02b617a80ad8c2602b655380ad8eae02b60db80ad86aa02b609380ad886602b63cc80ad8f3a02b613a80ad8fb602b613c80ad8c7602b60f680ad8bea02b604980ad82de02b605780ad872602b656880ad900602b645380ad88ee02b631580ad8e6e02b60d480ad85221dca038c5c100e30bf4038c16900e305ac038c6f5012901be56a806f87ce01be445806f95da01be572806f8b9e01be201806f838a01be0c3806f934a01be39f806f8b2a01be56b806f823601be577806f95b201be433806f8b8201be1c0806f8b5e01be13a806f8fce01be093806f88de01be343806f922201be219806f80fe01be1c8806f954e01be3ab806f8baa01be19e806f8dea01be3fb806f80e201be19d806f8b5a01be03780ad80ea02b608080ad803e02b605682e0838b10840e2c41f038b106c4aa415b95da056e287849682372b9408dc1870237056c08dc11b038b245c0e2c421038b1cfc0e2c54d038b077c0e2cad5038b2bb40e2c11b038b0f9c0e2c1c50457173c115ca3504570f74115ca4f04572b64115c7c109d507e639d81f98fbe13320efcae503bf061c0efc15b03bf046c0efc91703bf10840efc73f03bf16540efc1c503bf0f9c0efc8af03bf057c0efc4e503bf2b5c0efc58b03bf077c0fcc54d03f310840fccaed03f32b540fcc5cf03f328d40fcc5bb03f317fc0fccad903f307540fcc22b03f30dd40fcc3551581077e57281df830e077e56a81df82b6077e08d81df922e077e21081df8caa077e0e281df87ce077e45781df89ca077e32581df918a077e3ef81df95c2077e36284148237071408dc15b02372b9408dc1870237125c08dc11b03bf153439f41c582b6071657281c5830e071652c81c5922e071621081c58e7e07162a681c594b207161f381c595aa071657681c595ca071651a81c595b207160e281df95ae077e0c381df82b6077e48b81df8842077e2ca81df8b9e077e2ff81df8b76077e4e481df8caa077e2a581df89ca077e2d481df951a077e20b81df8e7e077e0af81df83f2077e2a981df8cda077e34381df824e077e3ab81df8866077e3fb81df8f3a077e2d9837e82b72b940adcaed02b7061c0adc36b02b716540adc46b02b71cfc0adc0c702b72b540adc15b03bf077c1c7c3e7071f22bc1c7c8c5071f1cec1c7c7df071f236c1c7ca65071f21c41c7c757071f0cc41c7c355071f1bd41c7c557071f00f41c7c07d071f0e3c1e5c4930797091c2e7438f95ae0e3e2c5838f824e0e3e219838f82c60e3e0ec85b686d7077c1b5c3e706d72b941b5c42106d7107c1b5c41b06d725f457041df892e077e2878aec82372bb408dcae5023711d408dc5bf02372b6408dc1870237272408dc7710237152c08dcad50237108408dc4110237106c08dc47f0237046c0efcae103bf2b5c0efc10703bf1f7c0efc1df11b5056e576815b94b2056e1f3815b82b60dae0e2836b95b20dae2878a34838b2b940e2c1870bed056e576815b8a1e056e56b815b82b6071657681c594b207161f381c595ca07160c381c59392071636181c58caa071639f81c58b2a07162e781c5946a07162dd81c58bfe07162f981c595b207160e281f884570f9c115c92f04571094115cad1045715c4115c1d504570dd41e541f995ca07e60c381f990e207e654281f995aa07e62bb81f984de07e621d81f995a207e634381f983f208ae1ba875682b729640adc3e702b72b940adc18702b72bb40adc6c302b71cfc0adc65502b727240adc87102b7162c0adc50f02b7173c0adc15b045715ac115ca5704572b0c520415b95ca056e0c3815b8d86056e52c815b9392056e32a815b8a96056e2ca815b8b9e056e2fc815b95da056e572815b8b9e056e1f3815b830e056e39f815b8b2a056e063815b8fda056e393815b878e056e570815b8dd2056e42e815b8456056e1b5815b81da056e0b6815b82b60e3e2bd838e8dd31fb4374cae10dd32b94374c9930dd3156456646c395ca1b0e21086c3883e1b0e20d86c38d862b8208dcaed02372b9408dc1870237272408dcad50237100c08dc5bf02370c2408dcad90237046c374c6e913011b0e4be86c387ce2962325cad50c971cec325c7df0c972784523454f8866153e361812683bf2b5c0efc9e103bf1cec0efc54f03bf192c0efc7a303bf1e640efc1df0a392b763908754959f038c04a4a5787ce295e5768a5795aa295e3be8a5787da295e1988a578926295e13a8a5795ae295e0838a578d0e295a37cc0930df128861f38a2195aa288654a8a219442111209fc54b027d24d60948935926a049a566c187159b2b54566c9d1159b2b34567cad1159f1bd42d64acd95aa2b363438aa695872bb42d74ac187ce1d5255fc86114212af60d683fc95771fac410c9ab10412a9e1f3874095332a641f64a9b95aa2a6e1aa8a9b946a2a6e24b8a9b95b22a561f3824a84a7086412949ef95da27be2b484968edb0cc44f7433795de0cde3fe876c815b02b419b481f9a5a207e5578d148b0f161c40f4a6587ce0d9a52dc827151929665768a598a1e125a34cc0e30e8116663f785998d3219621e5c3cb0ead02f602e80bc843f087c2ccc2151031108e211859894af16143ab488b95aa)) (q (ReplayFast.packedGroup 6 0x80e375820387c6080e57282039cde080e44d84c684030644100c18115e107fe20f81ff88b207fe24288ba83fb257c2ca41ed86620fe20efc8a703bf22a41c641af95ca06be0bb81af95e206be1e381af92ae157a0d4c7e5035319440d4c9270353199c33e41a58b861d420ccc0430333365c0cccc9103332b4c0ccc6db03331ddc0ccc8a503331f4c0cccd310333196c0cccd9303331a9c0ccc6bd033316240ccc02903331afc0ccc6ad0333394c0ccc7c3033333f40cccd13033334b40ccca690333363c0ccc6a103331aec0ccca6f0333056c0ccc0e103332b840ccc6d303331b240ccc13b0333277c0ccc3d1033329840ccc2c503331ae40cccd9f03330ca40ccc96d01d1061e53481878dba277a0bbc3b502ef14bc2af417588d616520adce4d0dd9054e51c8ad68283019456d413795ca04de0c5813788a604de56b8137869a04de29f813795b204de09b8141883e050651081418b9a165209bc749026f296409bcad5026f1fac09bc3e7026f01bc09bca95026f0f3c09bc13702831084344406f95aa01be576806f87ce01be563806f8c4201be037814195ca0506032814195de05064028141830e05064468141926e282209bc3e7026d04fe35686b2826f1e4c542406f8c4201be2ed806e82371ff42ca40af935e0b72051c7f50d2102562d985b680cb2bb4032cad500cb019404acacb012b018c04ac50f00df2b1c037caef00df2b54037c49100df125c037caa700df01bc04ac2750d0d01c61da832680df2b54037caed00df2b94037c49700df2b64037ca9500df1274037c75500df173c037c40300df13d4037caa700df061c037c9c900df12e4037c54b00df1fb4037cae100df27d4037c74300df184c037c9e100df0254037c74500df2b44037c8cd00df05ac037c0a300df0fdc037c77500df0cc4037c06f00e300d4038c03f00e303b4516406f95ae01be56a806f8fee01be494806f8b6601be30d806f8b6e01be1bc806f951201be2f989f280cb2bb4032c50f00cb01bc032c7df00cb2b94032caed00cb2b54032c49d00cb02bc032c06f00cb22bc032c5cf00cb125c032c7ed00cb2b84032c11b00cb2bbc032c18700cb11ec032c4ad00cb0fb4032c38100cb2b5c032cad900cb16bc032c33100cb1f2c032c9ad00cb0194038c05f00e32b44038c74d00e32a9c038c15300e31bd4038c16900e300f4038c071026f04dc09fc73f027f266409fc3b5027f10dc09fc13f05bd02be3f680af95c202be56a80af80de02be57280af833202be39d80af8fbe02be4f080af8f3202be21980ae827f105c48640af830e02be45780af838a049a037c11b00df2bbc037c06f015f21bc057ca4d015f2b54057caed015f2b94057c187015f1fb4057c621015f143c057c49d015f2b84057c403015f0714057c261015f2784057c449015f050c046c437011b2a3c046c96b08c901c60c38071882201c6202813e80df2bb4037c50f00df01bc038c071011b0804046c205011b0924046c5cf011b081c046cad7011b1394046c11b011b2bbc046cad5011b2bb4046cae5011b061c046c08d015f10a4057c4df015f2b84057c49d015f251c057c9a1015f222c093408d8fce0236572808d830e0236576808d932602361c0808d8b5e02363e5808d811a02be4d680af959e2b82038caed00e3143c038c5cf00e32bb4038c40300e3342c038c06f00e31394038cad700e32394038cda100e334ec038c11b00e31c6c038caef00e32b54038cae500e3061c038cef500e337fc038cf6700e3125c038c49d00e3245c038c5a900e3057c038c9a100e3222c038ca8d00e33614038cf5500e31654038c73f00e30954038ca4900e300a4038c70700e31074038c0af00e33cdc038c7ed00e31c9c038c54100e3154c038c66d00e32b84038ce5300e32b8c038ce7f00e33cb4038c68700e3317c038c12700e301c40a0c96b028321fc0a0c2cb02831d040a0c1b702831a3c0a0c43302832b640a0cdc702831c640a0c63d02831ff40a0c79d0283219c0a0c5c10283290c0a0c731028305040adc3c502b71c7c0adc7fb02b71b840adc5cb02b71be40adc6f502b703a40adc83302b71ab40adc77502b70a7c0adcc9302b716b40adc55702b723240adc28b02b70b940adc17502b7365c0adc28702b7344c0adc6a302b71cdc0adc62b02b734cc0adc6bd02b707f40adc1af02b7196c0adc58902b7289c0adcd9302b71f0c0adca2902b71a7c0adca1702b70dbc0adcaaf02b71eec0adc1a5129d02be57280af830e02be27280af823602be57780af95aa02be24e80af934202be2aa873e80df2bb4037c50f00dd02b620b8a8c80df2b94037c15b00df0f9c037c06f015b0714056cad7015b0f9c056cad5015b2bb4056cae5015b061c056c88b015b173c056c595015b1cfc056c0c7015b02b4057c429015f109c057c26f015f15dc057c3c7015f2b84057cae3015f2b44057c90b015f21fc057c99b015f05dc057c935015f02a4057c03d015f07fc057caf1015f030c12840ad87ce02b644580ad95da02b608d80ad95de02b657280ad830e02b63f380ad932602b61c080ad8b5e02b643380ad925e02b649a80ad95b202b656880ad840602b60ff80ad8cf202b612880ad85ee05a2037cae500df061c037c15b00df01bc056c071015b2574570407195da01c65728071916201c656a807187ce) (q (ReplayFast.packedGroup 6 0x18e333806388ca018e6ff806380c6135e24084d78f92135e2de84d78b76135e22a84d79b42135a333cacb0ccf137c333c4e50ccf2bb4333c4af0ccf2b64333cae50ccf10a4333cae10ccf143c333cad50ccf2b5c333c36f0ccf2184333c7eb0ccf0e8c333ca090b9d195647a88c68c972bb4325c50f093918d631a864b87ce109231acac70c6b2b2c31ac3750c6b150431acaed0c6b12bc31acad90c6b2b9431ac3bb0c6b2b8c31acdc70c6b143c31ac26f0c6b246431ac4290c6b34ec31acad50c6b11b431ac24b0c6b1d0431acad70c6b368431ac4250c6b01bc31ac4650c6b37fc31ac4d70c6b16ec31ac64b0c6b1f2431ac4850c69192e570864b93362b5231ac4590c6b10542ef44d795ca135e57684d79596135e21484d79ca6135e6c284d78052135e38f84d78d5a135e1ab84d78db6135e3bb84d79922135e45284d78fa6135e46484d79b2e135e35184d78d7a135e2c484d78f86135e47284d79ece135e56384d789be135e7aa84d787ca135e26b863595c618d6287863584de18d656a86359dea18d61548635955618d620a86358a0218d662f8635803a18d21bacaed06eb2b2c1bac50f06eb09bc1bac37515c918f64d4863d8d4a2b5231ac0430c6b1a3c31ac8a50c6b1f4c31acd310c6b196c31acd990c6b33f431ac1590c6b2abc31acd150c6b34b431ac4410c6b0ea431acd950c6b1a9c31ac6bd0c6b162431ac3a50c6b364431ac6a10c6b1aec31aca6f0c6b056c31ac6950c6b1ae431aca610c6b392431aca9d0c6b1a6c31ac3af1b090c2e212830b95aa0c2e315830b81c60c2e3ef830b8e760c2e222830b95ae0c2e3b6830b861618d656986358d3a18d63448635938a18d6075863595ca18ce0988633820e18ce21086338c6618d620f863595c218d6563863585e618d620b863593c22a22315ca650849160e2c184828aeb23a42bac89d0aeb208c544430b8aea09ee13d830a88172b8c205c67108172b54205c69708172024205c36f0817102c315c4a90c57112c315ca010c6918862fc86128c372b4c30dc6fd0c37263c30dcad70c372b5430dc44b0c3724cc30dc7ef0c371d5430dca67060d1206240861b890a1a2215fc69b057f0afc30dc6db1b91184e1f384ec8bef394c2fbc0290bef1c7c2fbc6ad0bef20cc2fbc7e30bef365c2fbc6a30bef1af42fbc5890bef1f0c2fbcd310bef196c2fbcd930bef1a7c2fbc6bb0bef29bc2fbc15b0bef03842fbc2ab0bef23542fbc87306fd176e4b185db95aa176e21a85db895228922eacac7091117364b885cd902a2b92283cad30a0f19c44dd42ff95ca0bfe22c82fe81672bb4059c5070165171652585c592c62a1a145c28b18f116662cc8ad48b5f2b8c2d7ca01136116b620185ad8b7e16b618485ad95b216b63718aba8af70f9c2bdcad50af72b642bdca950af713ac2bbc6e30aef27b4463454b9b8e152e35c854b94c2152e724854b953a152e34d854b875e152e1d2854b8d26152e691854b81c2152e2ad854b919e152e003854b89aa152a2bac06515b5046608c859489c32b64270c8eb09c329b4270456d859215e22aacc5f0aab23941e144e1955e13822a6cc790a9b21ec63b454b86fe193a27dc35f09f7039c01a44cd8d1e133645284cd99fa133668984cd9a5a133634684cd90ea133655784cd95722b62263c6bb098f0f54263cdc7098f1a54263c875102512e672584b99c8612e6730857488ef0ba423bc68f08ef229423bccfd08ef344c23bcd3308ef0eb423bcd9708ef1a8c23bc3ab08ef364c23bc69f08ef0f5c23bc58908ef29a423bcd8f08ef1a5423bc3d508ef08ac3f44099813222ea23ac0e70e7911be72f846f9cba11be4dc8e4286e32b5c1b8c0f706e110060c4859482ab11b40aac15515dd07060ad81c19c92070672e81c19cf2070673f81c195c6070607081c195a6070620081c180ae070672c81c18ff6070672181c19182070625489ea81472b64051c1c301470704051c3a301450fe61fc891a88cb0c64232c1930e8d1156571845584de1156570845593361156084845595361052084c7eb02132184084c5df02132cbc084c38f02131e44084c78502131494084c445021304ac084ca6702130424422443b81c610ee34e89ac884f137c4b2442595da10962878496882b2b4c20ac69d082b210c1e5440995ca10262b284098bf20db21fcc66b13150f3e22586fe85e7116417943cb95a60f2e57083cb92e20f2e38983cb8ca60f2e2a283cb8ea20f2e36383cb8d9e0f2e12e839f95a60e7e42c839f88960e4e51f839e871f06241c7c1930e190dfe570837f9ca60dfe01d899486eb25341b6436f94aa0dbe4b18a8886db12641b6cb2f05fd0dae26a83fa86c711541f241879a4a061e69181878f5a061e3d881879a76061a19ecad9067b372419ec87512e90cee572833b87760d8a17bc69b05ef0f3455142b18a4e0ac626589bc85132b8c144c3b70ad907de0fb828985120ac217acac70811006628f801989f6158a009c50f00272bbc009c0130033006417ac00d05eb12c417ac4bd05eb26f417ac80f05eb09dc17ac26912dd0a461488ad285bf2a1416fc9850ce90a7e2e28ad885230e8c49f428b8da231da143c7e706d909e64ed867a84c30624130c1930ef9095608c84ec84571ae4115c9e504573724115cab9155d081e430870c840b064c1a642039ce6) (ReplayFast.packedGroup 6 0x6b66c781ad8c7206b640f8a6882eb37240bacad902eb21d40bac04302eb365c0bac77702eb22940bac83302eb34c40bac65b02eb364c0bac6a702eb1af40bac58902eb317c0bac66502eb1afc0bac6ad02eb2b5c0bacda102eb23940bac94f02eb1a7c0bac0e902eb1aec0bac15d02eb2abc0baca6f02eb1ae40bac33d053105b652689d482bb0b940aec6c1065104de04182528213371c084c6b902132984084ce49021311bc084ce7902130384084cad902132bbc084c46d0213195c084c3e502131c1c084ca9d02131a6c084c3af02130e94084c69302133494084cd2302131bdc084caab02131ec4084c7b70213215c084c3c102131c14084c55d021305742a540bb842e25fa050c2a10955027e572809f830205d2037c09300df0244037c29115c501ae576806b8a1e125a031cad500c713ac031c577049500e6050809e802b09bc00a4019880600662df80198926006618480198dc61c3200ac063002b006400ac7df002b2b9400acacb002b2b5400acaed002b01ac00acb2f002b0e3c00ac62b002b0cc400ac0e3002b1a7400ac9c5002b1a9400ac12b002b2b4400ac06f002b143c00ac919002b05dc00ac7f1002b2b8400ac137002b2b5c00ac425002b040400ac3e7002b1d5c00ac109002b16f400ac5bb002b16fc00ac107002b06c400acad9002b15c400ac0ed002b278400ac7f7002b0aa400ac1d5002b279c00ac039002b17c400ac0bb002b00540b6c26b04010426037810995ca0426565810995aa042609b8109884a04261f381098eae042656b810980c6042600c81098fbe042657681098a1e042603581098c560426352810995a204264e28109965e042634e810981c604260958109871e04261988109958e0426084816d89ee05b60b681ad890206b62a081ad863e06b6168820882db2b940b6c36d02db156c0b6c60302db07ec2db413795ca04de00c81378fbe04de576813780d604de1c7813790c204de2578ad88213127c084c4810c2101be56a806f8e760062035c01900d72b54035c73b00d701ac037c0e300df2a9c212406b80de01ae563806b80c601ae035810995ca042656a810995da04260848137892e04de1f38137954e04de0df81378d3a04de4e281378d1204de21d8137826204de07581378b7a04de17f813788b204de31981378f9204de16481378a820822084cad502132b5c084c49d09d501be576806f895e2b62035c50f15d9018e00c806395aa018e576806395a6018e0a08063830a018e13d8063912a018e18880638c56018e56c806381c6018e18580638aae018e123849c80332b5400ccaed003309bc00cc4af0033143c00ccad900330064031cad300c70504031c18500c71274031c45300c704dc031c4eb15ad00665728019959600661ba8019877600665718019878e006657680198852006657080198a1e0066137801982ee006648c801995aa00660318019803201ae2b1806b835a01ae298806b80d601be104806f933601be037810981c6042634e81098d4a0426084816d95ae05b6212816d83aa05b60ed816d82da097e01a825f8106097e100825f864e04c2084cad502131aac084c69d0213038c084cae502132bb4084cacb021310a4084cae102132784084c4af02132b64084c86102131fac084c7690213042412fc3e704bf13ac12fc79104bf0e3c12fc68904bf04c412fc41f04bf0b4c12fc36f04bf06cc12fc65504bf2a5c47d410995da0426257810995b2042656a81098fd60426430810995ca042629081098bd20426084825f8806097e12f88fa80df018c037cacb00df09bc037caed00df143c037c91900df0064037c1ad00df01ac037c20900df2b94037c37500df0eec037c4af00df2b64037c42900df2b54037c06f051b2a54146c24b051b1da4146c521051b299c146c4550ba101be56a806f95da01be257806f95b201be572806f959601be031806f84de01be287806f923201be00c806f835a01be035806f8fe601be214806f95c201be1ba806f877601be571806f933601be4f0806f841201be36d806f8eee01be73f806f9ca601be6e3806f9a7601be6c2806f88da01be7b3806f9dea01be563806f95ae01be6d0806f884a01be1ab806f91ca01be232806f83aa01be1f3806f954e01be037828d9bfe0a36003828d8ad20a363aa828d99220a3620a828d9eaa0a363fa828d914a0a3662f828d87ca0a363e9828d99fa0a36074828d91920a36557828d9b2e0a3668a828d8d460a36699828d8d7a0a3632d828d8b120a366c9828d8d3e0a3635d828d94de0a3614683cf88420f3e4b583cf92c60f3e21a83cf800a0f3e3068858851b3614146c029051b1c7c146c6ad051b1f0c146ca89051b25a4146c575051901ae565806b95da01ae572806b86ea01ae1dd806b95c601ae214806b95c201ae56a806b80be266a031cae500c72b2c031c37500c70eec031cae300c71074031caed00c710a4031cae100c712bc031cad900c72b54031c4e500c7018c035c43300d7017c035c9c500d701ac1e7c523079f2b441e7ca75079f25ac1e7c963079f19ac1e7c755079f0e8c1e7c425079f1fd41e7c06f079d018e1ba80639596018e2a0806395ca018e1dd806395da018e25780639b8e018e56c80638a1e018e13780639232018e21480639a76018e56a806388da018e56380638c6a018e35580638c96)))) (q (q (ReplayFast.packedGroup 6 0x28e4da80a3869a028e0b680a395b2028e56a80a3958a028e03280a38a1e028e24e80a38e7e028e2ca80a3818e028e31980a38b9e028e20180a3862a028e27b80a38636028e13580a3926a028e21980a38d0a028e03f80a395c2028e4b580a39116028e44b80a3864e028e04280a3807a028e0f980a3814609b63cc826d86420cda0b6c31b02db2b540b6c08f02db2b140b6c30d02db2b5c0b6c3f102db29340b6c16d04db0d1c136c575141909ae0c2866c82d3038c0b4c6a502d1023e287808f811e09ae139826a811f023c136c41f15c907ce136887c811f143c0474123824607ce24b81f387ce07ce2b581f38d3222ea047c5e3011f15ac047c185011f023c0f9c06503e72b540f9c9a503e7041c0f9caa701bb038c06ec1b10259023e04780dd883e2b92047c0dd011f097c047c1f3011f19dc047c4f7011f2bbc047c185011f023c175c4ad05d72b24175c26d05d70c34175cad705d70c6c175c56f05d72934175cad105d70bac177cae305df137c177c50f05df2bbc177c49705df22c4177c5cf05df0f9c177c56905df2af4177c40305df0544177c5730c590bae25282eb85d6179a0f9c18503e7097c0f9c9ff03e707cc177c7ed15c107ce34089dc81bb2b5406ec67701bb0c3406ec4f701bb2bbc06ec31b07e1023e0c2808f811e037650380dd8e4a2b8a047c185011f09cc047c749011f19dc047c31b011f13dc047caef011f2b24047cad5011f1424047c73b011f1c94047cae3011f0f24047c0dd011f2b94047c7ed011f107c047cae1011f023c0f9c2d103e727740f9ca5903e71a2429b40dd95c6037656480dd95aa037639d80dd892a037606e81f3915e07ce24181f395a207ce33781f38f9e07ce28781f383e60bbe2188a7a811f0614047c677011f1c94047cae3011f155c047c169011f143c047c08f05df173c177cad105df0bbc191cad906470614191c27306471d24191c49506472b54191c73b064719bc191c7cf06471e9c191c50f06471c8c191c3c9064719dc191c4f706472bbc191cac9064510c651d84318a7210c614e84308647235c191ca3b064714e4191c32305391b4e10d85f48da30fec0ee460d8c1a0fca144cae30513146414446c58c921b1639d86c58e861b164a084f08d8706c4361c7eb0ea91b0667a86c183de33ca359cae30d6739fc359c7fb0d67015c359ca610d671ae4359c6950d67363c359ca690d6721d4696469d943a0eaa24fc49f15b5188e56b862394aa188a348c65b0d230eac348cd3b0d231eb4696468784f61342341c0e3049519f6095867d965e04c233dc90915a919e668a86798c722aba0d3cad1034f02440d3ca45034f069c33cc03f0cf3058450243778e420dde3f583768cef06141a6467595aa19d60d8881a8ccf2bbc333c1510ccf0494333c3110ccf16fc2ec443988722b52330c1510cc3051c330c8190cc30494330c50f0cc309cc27e42f780860bde3bb82f7914a0bde07482f785ca0bde04b82f79a620bde32d82f79b320bde17382f79a2a0bde69682f794d20bde6ca82f78d4e0bde35e82f78b120bde33282f78d7e0bde35682f78d260bde1d282f79b220bde35082f78d760bde53782f79c9a0bde3d582f782b60bde0ae82f785ee18be173862f8d2618be1d2862f875e18be31786618c72368218ecac50ff10afe0ac82bf955e0afe34982bf874a0afe1d782be83070c740c1c183069918f6324863d837618f631e8ad085bb0b6416ec82d05b9192e272864b89ba2a121a6c273069918d6352863595a218d60d8863581c618d609386358fc2271a319c99f150918ae4218ae48c1f19dc307c29d0ea918360ee85ec8be30f9c3aa409d8362027608e809c8bab105c17945ab8ca6058a2d2c2730409164e1f384fa8aef1fdc330457588061f5a2aecaed0abb143c24b454f906a23422a5c97d0a9710843934095812a2b5a2a0cae50a83106c4e7453b95aa14ee0d887408a472bbc291c6110a4721ac291c5bf1289142e06a850b95de142e318850b81ce164a27fc9a5020d13ee21085aa89ef0c6427bc31100c90d1e51e834689d71c8c395448381c619621e4c92507930f24241c48315c90196576806580ca13ae1f384eb8a1e178a032cad900cb2b5c032c0650519135e01e8a0e80cb2bb4032c25f00c911be00a8aee83cf33cc0f3c1e719e90a0e141846f850a23520d5ce4908dd00060ac800181d2000626d8001953e000663c800183560002256c26d0f2d07e60fc8ada81471a5c051440d881a2b92125c24b15a9127e3ef84a2878b0f1456d43bd877a2b520eac22703a9121e56d848790c21e2223bc4cd08ed08a64a98aee80df023c03740a38452028a240c98715a507de55981f682cf059c285445592f62b6a229c5d515b5111620f888085e70bcc57741ed90ce07b221dc53b15d9105627d8ad0879f1fcc56a4139827213fa1e2c7df09590dd64fc8ada86db0a0c3074355845225a20d4c71503510c7e19889c286170db457242d3918a2b6a168c1890a9d0b2654c8ada85430f9c459429993ea2bb2146c44515a909ee21085a484d71a1c56a425f8d062b52032c06515b5094e34783c483ab08c40ea4247890e2b6a10bc6390fa502ee11180ba83f7016c0fdc1010251075e3a081d783ae1d520eaca2f03ab153456941bf87ae04fa0d8c69d03630d5456941ad8d3e06b635081ad9b42) (ReplayFast.packedGroup 6 0x2b9412fc50f04bf123412fc56304bf173c12fc5fb069908ee572823b884208ee0f9823b8a1e08ee24e823b84f608ee0628a84834722540d1cae5034707cc0d1c1a30477164c11dc50f0bf9068e0d1823b87ce08ee28784968347048c0d1c189034722540d1cae50347068c11dc23b04bf2b5412fc89104bf1c4c12fc27304bf140412fcad104bf08fc12fc25f04d7143c135c3c704d70ed4135c26b04ff2b5c13fc5e104ff0d3413fc76f04ff015413fc08d04ff0c5c13fc649125509ae526826b84d609fe5778a3484db10ec571426b824609ae56c826b94a6018a12fc1890e7d07ce4ed81f2847f243411fc9a3151908ee28789a483e721c428a4119823207ce28785ee83472b940d1c0c50347168c0d1c50f092d062e091818b95ae062e56a818b95b2062e2bd818b8ece1522062c123018b107c062c273018b16e4062c3e7018b15a4062cad5018b1404062cad1018b064c062c5a5018b0c6c062c0c50317038c0c5c69703171aac0c5c1b1031705fc0c5c1270317108c0c5c055031701740c5c08d03172b840c5c50f031727840c5c5f5031703040c5c18b0347067c0d1c185034714540d1c3b503472bc40d1c92b034708640d1c215034719240d1c65f03472b640d1c333034724e40d1c89303470cdc2ca419f9596068a0c5c123031716e40c5c3e7031714040c5cad103172b540c5c1b10317038c0c5c127031702340c5c2730317143c0c5c5f5031703040c5c05d031701540c5c89103171dbc0c5c4070317020c50740c58246031620f80c58b7203161f380c58b4a031618d80c58326031628080c595a2031656a80c58ad6031613980c586ce031655380c589ea03162f880c5809603160eb80c5869e031618780c595de031656380c5831603162bc80c5818a067e287819f934a067e083819f95ae067e125819f949a067e56c819f8aea173a062c5a5018b064c062c185018b1454062c50f018b13c4062c3c7018b03140cfc3b5033f020c0cfcaf1033f03d40cfc103033f2694152418b8246062e01e818b958e062e139818b8e26062e450818b8fce062e143818b8f1a062e3c7818b8a2a062e397818b95c2062e287818b8b9a062e571818b8eba062e547818b8d8e062e1aa818b949624ca0c2c50f0ac505d60918175831205d62c6868882df107c2c1416b82d62bb20b6cac702db1a2c577416b8b7e17aa0b4c60d15dd053e0c9814f88a2053e29f8a1482832a340a0c959028301940a0cad7028329340a0c53f15dd04fe01e8c90824700f4569411b9192046e332811b9b2e046e351811b8e3e046e35e811b8d5a046e2c4811b8cb6046e3e1811b9b26046e34f811b94e61aca058c83301632324058c6650163365c058c6bf01631ab4058c2e50163344c058cd3301631a44058cd9301631a9c058c6bd01631624058c7c301631a7c058c6bb016304fc058ca6f01632abc058c05701630a0c058ca61016329b4058c15d0d71028e56d80a38fbe0e02047c16f0c3102363ef89c6810b2b64042c151010b02c41fe40798aee0b6a025c745146d00f601e804b8a1e2bb201ec03d00972b64025c04b00f301e456b407f82ea240203ccae500f3050403cc18b00c9012e2e7804b95da012e01e804b95b2012e2df804b95de012e0258079958e01e6201807995aa01e624e8079892601e65268079889201e65728079828201e63f68079831601e60e2807984e601e65708079828601e64218079811a2732032c30d0699012e56d804b830a27fa01ecaed007b2b5401ec49d007b050401ec25f007b00f4025c28d15ad00f6032803d828200f6051803d95de00f656a803d95da00f624b803d84be00f6553803d836200f60c2803d893a00f6445803d8b9e00f61a6803d862a00f601e804b811e012e139804b958e012e03c804b8fbe012e487804b90ba012e2af804b82da012e570804b8b52012e096804b824e012e2a5804b8202012e03f804b941e012e571804b810a012e025887e811f0504047c18513fd00f60a0803d830a00f61a6803d862e00f618d803d814600f6577803d95aa00f6576803d892e00f612f803d954e00f60d8803d893a00f6445803d8e6200f60db803d829e00f613a803d84fe00f63a4803d958e00f60b6803d825a00f607b803d8c5600f601e808f8246023e0b5808f82d210fa01ec5cf007b067c01ecaef007b2bb401ec403007b2b5401ec23f007b2a1401ec23b007b046c01ec2a7007b172c01ec005007b14b401ec533007b001c01ec2a9007b179401ecad1007b140401ec169007b00f4047416d8c5613ea0a7c141029f06140a7c9ff00f31fb403ccae100f3278403cc14100f3061403cc34d00f30c5403cc31b00f3028c03ccaef00f32b5403ccaed00f3125c03cc25f00f32a9c03cc1b100f3127403cc88b00f32b1c03cc8a100f3164c03cc6f500f304b403cc12700f3155c03cc03d00f3040403cc079141d028e0c280a389ee0d32047c2fd011f0e44047c23f011f175c047c389029d0196032808f830a023e1f4808f95b6023e3f383ee80cb276c032cad500cb1274032c88b00cb2bb4032c49700cb173c032c14100cb023c032c34d00cb13dc032c2f100cb2bbc032c06501472b14051c43d01470c54051c5930147028c0b6c26b02db04b40b6c0d302db2b940b6c66902db04040b6c63502db0f1c26b40a38842028e04780a393b6)) (q (ReplayFast.packedGroup 6 0x169c062c0c5030708145724173824605ce1fd817395b205ce10581738a0205ce568817380ca05ce5778173808205ce4498173822a05ce01c817389ca05ce3a08173836e05ce29d8173851a05ce355817395ae05ce0b9817f824605fe56c817f8c6605fe546817f854e05fe1d1817f949205fe549817f81761dd20b9c03902e709cc0b9c5a702e7087c0b9c0c502e7081457240c584e6031607180c582fe03161a080c581ba031609380c58202031602e80c595e2031624780c5876a2b92032c12300cb0104032c7e700cb224c032c7e500cb1f6c032c89100cb1f7c032c11500cb143c032c03900cb1394032c27300cb07cc032c3e700cb057c032c50100cb2b44032c5f500cb0194062ca85018b192c062c56b018b167c062c661018b087c062c3fb018b2b64062c0c502e705cc0c1c71703070a340c1cad703070c640c1cad70307082c0c1c3490307063c0c1c5b7030716d40c1c5850307066c0c1c2a90307041c0c1c327030716ec2384173824605ce35581738d2e05ce56c817395c205ce2fa81738e8a05ce3c68173880e05ce3628173900a05ce1fb817380de05ce5718173834a1e1a062c3e7018b17c4062c34f018b16d4062c29905510196091806595ca01962878065808201963ef806584e601960f9806587ce0196280806595a201962fa8065807201960af8065912601964488065822a0196272806588ca019656b806580ca031654680c5949a0316062817395b205ce11d824a818b05cc1fd4065824601965728065808201963f3806588ca019656b80658326019621080658a1e01963ef806584e601960f9806587ce0196280806595a201962fa8065807201960af80658cc2019610f8065840a0196062806583060196105806581c601960d8806580ca06ba0f9c50f092d030601e80c18dfa03063ae874080830104060c50f092d010656a8041824601061f3804195ca010601c804189ca0106280804195a201060f98041831201063898041912a01060e280418082030639d823e80832b94020c14f0083048c020c50f00830f9c020c50100832b44020cae5008307cc020c89500830714020c71300830624020c57900830104060c0550183040c060c9a50b350106091804187ce0106280804195a2010613980418a1e010601c804189ca01060f9804183120106389804195ca010644a8041838a010611f8041923a010604480418bea010602080c18182283a11fcaa7047f24e43d241f395ca07ce08a81f3914207ce0f9823f95ae08fe563823f88ca2bba0f9c11503e722840f9c1f3047f2bbc56340c587ce031612580c482e705cc333423b824608ee355823b8d2e08ee280823b95a208ee56c823b851a08ee3f5823b923a08ee32a823b80de08ee4f6823b94aa08ee2678a8883e700e40f9cae503e7057c0f9c50f03e709cc0f9c20503e70c440f9c1f30477100c2e741f3824607ce56c81f38a1e07ce13981f387ce07ce25381f38a0207ce14681f395aa07ce1358ad083472b5c0d1c10705b902be3ec80af8f9602be24980af95ae02be08380af815e0b620a7c1930699045618d8115869a04560c98ae4807300e457240c595b203161f380c58ad2031629b80c586ce275a01cc039018b031408ac5a300d5019602a812680732b5401cc03900cb019408ac50f0939019601e80658246019656b806595aa019608a806583e6019611d8065834601961398065950a019628080658c6601965688065829e019628a806586a2019628680658a1e01962328065878e01961da80658b9a0196570806595c601960c9806580ca08fe13f823f95de08fe4b5823f8af208fe509823f95b208fe18d823f862a08fe193823f8bea08fe42c823f8746067e110819f8952067e5498774829f2b5c0a7c19f029f053c11fc867047f2b6411fc19300c9053e2328aee8073045401cc1a30073053c01ccae100730d4401cc7e70073284401ccabf00730bd401ccaef0073048c01cc49300730c6c01cc50f00730f0401cca23007308fc01cc5010073209c01cc1cf00732b4401cc1930073248c01cc631007324f401cc0390819053e56a814f8a1e053e24e814f939a053e577814f92b2053e287814f8476053e139814f829e0a1e08b82878ace0a1e304834c84bf258c4e0414f8246053e56a814f8776053e571814f9336053e08a814f83e6053e542814f86de053e4e6814f92d6053e4ac814f8bb6053e577814f829e097e18d834c829f048c0a7c03d029f0eec0a7cae3029f08d40a7c50f029f068c0a7c273029f28440a7c563029f197c0a7c91b029f0a440a7cad9146904560918115807a04560f98115834604561398115911a045656381159596045612f811595de04561a8811595c60456287811595c2045656a81158ac604564cd81158cbe045648d8115822a053e232814f853a053e56b814f86de186a08ac03d022b048c08acae3022b2b5408ac99b022b2b1c08acaef022b09cc08ac697022b1aac08ac465022b2b5c08ac115029f0dbc0a7c291029f053c56c411595ae04562878115958e04565778115911a0456139811587ce045653381158542045651e81159446045640581158d16045608a82878a360a1e3398a4e84ff064c1a6423b84762b52135c74504d71d7c2fa425f9596097e2868ae4847709cc11dc23b04bf2b1c12fcacb04bf2bbc12fc51504bf) (q (ReplayFast.packedGroup 6 0x2b6429bc5bf134d14ce0c485338b1a1c9a0ffc63103ff25940ffc56b03fd14b656c852d84e614b613a852d90c214b6295870c81332b9404cc41f013309cc04cc27501330fb404cc38101330d0c04cc2470133100404cc9430133134404cc73f01332b5c04cc0990a5b154c296c5ed0a5b15ac4b2409995ae026606c80988a572b54295cad90a570c24295c20b049514a632181168a372bbc28dc5d90a37167c27e451594c226521a7c8b9069f230c1a7446388c62bc2284c2750a1309cc1f6413b843e04ee09d85099306141e24a8ae28807100c57642bf95c20afe32382bf917e1d42131c1b104c72b64131cad704c71fac131cad904c72b5c131c30704c7187c131c6af04c7123c131c263086104fe56d813f8fbe0fb2058c13f016101fe09f807e824704fc091c2bf0245141631e81228a031404091449f893e048a17bc13f05ed13ee09f862e807b00f430744f7827e19e20aec13f02b9006600c812285170a2c09144f58b5a048a031c063024513ce2bd81228817102c09141ad827e06b2270c13f09c113c601e850689bf176c09144d7827e1552267c87b024506a60d48122852300f41484477824611de09f84768457048c115c13f0455133609184cd827e13321cfc03d073d0f2e01e83ca833300f40cc44ad8a9a048a0e0c03d03810ca609f8328895304fc29e43e1827e0f82253c13f155d0b9609f82e4894b04fc45244a3827e18fa162c13f058912564cd8122891f23ec0914483807a27ea240c9c5024511c601e89ea88df00f44c443d1827e0f42225c03d0901112601e8990829b053409141498292048a220c91b024510fe4988122886300f449043f98db6048a1fbc03d10b101b609f806c858304fc16043c3827e0f0a173c13f05cd0f4e09f83d287e304fc22043a7827e0e9a1f7c72902450fa634481228793180409143a38746048a1cec5c302450e462808122871313cc0914355807a15121a8c03d0a510d3e2958122869312a40914197832e048a1a3c98f02450d0601e8702866f112c0914323807a1bfa18dc98d02450c665b88122862f19c409143158cd6048a188c6ab02450c3e378812285fb1bcc09142f58e2a048a178c71102450bbe389812285d71a5c09142878d4a048a135c6cd024508ee364812284471b5c091420b8dc6048a102c6d9024507ce3678122835f00f42d841a5807a1c020cfc03d0df9063e571818f8a0a0e720c1c059030700ac094417380720d2a0b2c46d15c9050653481418752050669d81418f5a1a4a09dc0830277087c127400b8246002e09f800b9b42002e36d800b8eee002e452800b98be002e56b800b91ca002e074800b85ca002e04b800b9a26002e699800b8d22002e6c9800b8d3e002e35d800b94de002e729800b9a76002e464800b8cca002e38f800b8d5a002e6cb800b8d46002e35e800b8b12002e3e1800b95c2002e058800b91d2002e41c800b91aa002e09d800b899a002e0c3800a808f04ac023c03f008f011c19341258126049641d824e818b031456a41158a1e2bb2062caed018b048c062c0c5022b0454092c1b1024b1c4c092c039024b128c092c77d024b0cc4092c125028317c40a0caa702831e340a0c6c702832cac0a0c825028316142d141258a1e125a062c123018b0454062c50f018b0314092c713024b25c4092cae1024b2b94092c913024b00e44c941158246045601e81158a1e04560628115836204563898115822a04964b8812592ce04962e6812595c20496092814182820596049860e8283143c0a0c0390283264c0a0c55b0283135451941258246049608a812595ca049624f8125832619b208ac0c5022b143c08ac2df022b143c14e40c58246031613a80c584e6128a035c3f902450196563846e80732b5401cc03900cb143c14e4041807a010609180418e6601061fe804181260106585804191321bf201cc03d0073019401ccaef0073010401cc8930073224401cc7df0073045401cc50f007300e4035c4e500d709cc035c06b018b0494062c165018b134c062c4d5018b18ec062c249018b2a14062c633018b2b84062c093018b0504062c96b018b2b64062c17310b501ae091806b808201ae3ef806b8a1e01ae139806b80d603162fa80c595a21402035c0c500d505ce091817395b205ce352817395a205ce35581738d2e05ce2548173874605ce0378173952605ce12481738eea05ce1118a44818b00f4062c123018b0194062caef018b0104062c7e7018b224c062c891018b0454062c50f018b00e4062c4e5018b09cc062c501018b2b44062c0c502e713240b9c17102e7132c0b9ca8502e718cc0b9ca8d02e717340b9cae102e7164c0b9ca4d02e725ac0b9c95902e705040b9cad702e72b940b9c72702e70d340b9c57902e72b640b9c31502e70f1c0b9c3b502e72b8c0b9c85902e70e8c0b9c19f064d031601e80c58082031644980c59122031628780c58072031627280c584e603161fd80c595b203160b980c58eba031636280c595c60316062818393d6060e31985a8818b00f4062c123018b0104062c173018b1b14062cae3018b1404062cad1018b1f7c062c273018b143c062c407018b020c062c3fb018b2b64062c779018b1d74062c20b018b0194062caef018b224c062c891018b0454062c039018b1394062c1b1018b1a5c062c6ab018b05fc062c9fb018b) (ReplayFast.packedGroup 6 0x3d610c80f5841a03d624480f595ca03d60c280f595ae03d61da80f5878e03d60bc8099864e0b72034c64900d3143c034c7410539014e287805380d2014e5728053883e014e0c480538072014e56a80538802014e39f8053821a014e13a80538fbe014e3f380539226014e2998053878e014e570805395c6014e24a80538132014e56c8053946a014e21b8053934a014e4f780538b9e014e2fa805387f6014e20180538432014e10680538426014e2648053830a014e19980538336014e0bd80538c0a014e1fa805388d2014e07a805380aa014e006805281332b5404cc0c5013300e404cc0690133043404cc7e7013314cc04ccae3013309d404ccae50133244c04ccae10133125404cc7df013302640d9c41f036706240d9c7eb036709540d9c649036708740d9c1b304db0924136c9a50681087656a821d80720876034821d821a08763f3821d8fd6087612a821d8ef20876062821d8a660876571821d84ea0876572821d92260876570821d892a0876442821d8312087620f821d8e7e087620e821d8132087610e826d841609b61e4826d902209b6255826d80c609b613e826d869209b62bc826d94be09b635b8844843b2b5410ec039043b01a410ec10d043b1f9c10ec7eb043b095410ec78f043b1e3410ec533043b2b8c10ec275043b2b9410ec913043b2b8410ec7db043b062410ec41f043b1cfc10ec2f5043b17c410ec755043b17a410ec403043b1cb410ec309043b03f410ec8c7043b0d3c10ec75114f906ce3f381b3887e06ce56881b390c206ce56a81b38fd606ce2fa81b385f606ce10e81b3842606ce2f581b3920a06ce54a81b38e2e06ce20e81b3862206ce10581b3879206ce3bc81b390be06ce13e81b284371f7c10dc7e7043717d410dc2130437086c0bac81909f904361ee85ce80d3143c034c0c500d301a4086c10d02eb2b5c0bac18902e901a656b8069831201a6034817595ca05d620f8175886e13fa034c53300d32b8c034c0c500d32b94034c41f00d30624034c57900d32b54034c12900d301a40bac49515c10436572810d883e04360c4810d95aa04362bc810d8f8e0436568810d872204363a1810d94f6043613c810d8f32043613a810d8a660436489810d95c6043624a8ae08133031404ccae50133107c04cc18901332b5404cc511013310dc04cc9a501330264086cad7021b041c086c0dd021b15e4086cad1021b2b54086ca03092d026628880998072026604c810d84ea04361ee85ce8133144404cc49701330264086cad9021b14fc086c511021b00e4086c3e7021b15a4086c391021b21b4086cad1021b17d4086c3fb021b0af4086c10d02eb1f9c0bac81702eb0f74136410d95aa0436062810d8a7e043604c810d95b204362b4810d8a2204361f3810d87220436568810d8bea04361fd810d857a0436109810d807204366ff810d9a76043662f810d95ca043620f810d831204364d2810d886e0436085810d9ece043679b810d922604362a8810d89920436429810d9ca60436571810d9cfe04360c2810d89fa04360bd810d95de043638d810d83fe043671d810d88f204366cf810d8fb604360868175954e05d64638296821b3724086cd85021b2b64086c875021b010c086cd97021b1a3c086c4a5021b085c086cd31021b196c086cd93021b1a9c086c6bd021b1624086ce4b021b3984086c69f021b1aec086ca6f021b391c086ce5d021b39e4086c645021b18e4086cef5021b2b94086c2f5021b2b54086c311021b05d4086c28b021b0554086cd0b021b03a4086c2c5021b0574086c4a7021b0b2c086c22b021b0cf4086c629021b2984086c313021b0efc2734099831202665728099818a026620f80998802026601c80998132043656b810d95aa0436243810d8fd60436288810d887e0436568810d84aa04363bc810d821a15e212ac71709650436086825595ae0956430825595aa09563f58255932e09563ad825581f2095612a8419854a10662b584b284ab001412ac25508330d2454a40998a220266062809995ca026620f80998312026604c8419887e10665688419934a07fa04cc099083309d420cc0c50833062420cc7e7083314cc20ccae50833107c20ccad508332b8c20cc5110833244c20ccae10833125420cc9a503ff107c0ffc57903ff10dc0834099818a026629f80998a2202665728099883e02660c480998072026656a809987020266198809992860266433809995de02661798099883202663248099826a02663a1809995a202661a080998802026639f8099813207fe0ff8427849e109e05a881888332b9420cc03908330e0420cc94308330cc420cc86708330bcc20ccaef0833031420cc41f0833062420cc545083315ac20cc7d108332b9420cc41f083316e420cc4e508330cc420cc18908332b5420cc427083310642a4453f8a2214fe3e6853e8a93134c2a4c79f0a931e642a4cae10a9302542a4c7a91041151656a854591761516083854581c615161bb86588a7f1f7c29fc0c50a7f2b9429fc41f0a7f062429fc0390a7f125c29fc56b0a7f2a9c29fc5cf0a7f269429fc0e30a7f0f74528452b95b214ae2958980868315e41a0c5dd0683041c1a0c02d081d054e193812a827b04f419340b98efa02e64248340816b02d405cc0b902a514f63be8539909206ba29bc7cf0a6f258429bc8470a6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee01d821b86b2086e253821b9c96086e0a0821b9cc2086e6c7821b81c2086e350821b8d76086e537821b9c8e086e72e821b9cf2086e25c821b8c8a086e530821b8cc6086e35c821b9df2086e194821b8e16086e691821b8dd6086e3d8821b90a239ca089c767022724a4089c1270227107c10d40f595da03d601c80f595a203d656a80f5883603d614480f580c203d61e080f5870603d607a81138312044e206811381aa049a07acad501eb2bb407ac03901eb2b4407ac28901eb0e0c07acc5f01eb0fe407ac77701eb129407acacb01eb10a407acd0b01eb20cc07ac06101eb2b1c07acef501eb37fc07acf6701eb11b407acd8501eb00a407ac70d01eb0cc407ac86101eb213407ac84701eb213c07acad701eb368407ac35501eb371c07ac8e501eb038c07ac31101eb0bac07ac71f01eb03a407ac6ad01eb0b9407acd1301eb34cc07ac69101eb0eb407acd9901eb364c07ac6a301eb1a7c07ac6bd01eb1aec07ac58901eb29bc07ace4d01eb1eac07ac9ab01eb1d5c07ac73101eb1d1407ac6ef01eb0d0407ace7f01eb1ae407aca6101eb044c07ace5501eb278407ac0f507133d541c4c3e50713015c1c4c7fb071322741c4c435151103d620d80f58b0203d626e80f585e603d633e80f581ea16e21acc76b06b3191c3cd411398be044e568811380c2044e07181138cfa044e01c81139bfe044e6e381139b42044e1fc81138eee044e25281139596044e21481139a16044e419811395ae044e472811381d2044e17281139a26044e6998113875a044e34881139b32044e35181138d7a044e2c481139b0a044e6c981138d3e044e35d811394de044e0ad81138052044e38f81138d5a044e72681138f56044e070811395aa044e17581138622044e07181138782044e568811380c2044e20d8113958e044e77a811388da044e07b8113843a044e089835988260d661ac83899eaa0e261f2838993560e263ab83898c920e263a283898f8a0e263778389806a0e2647383899a760e2673f838980de0e261e8838989b213821c1c2ef070706c41c1c70d070721341aa434f8f120d3e01c8aec83eb11ec0fac86103eb1d641f241e19b8e078619e81e19dea078657081e19bfe07866c281e191a207862e981e193c207860f081f583ea0d3e62f834f8f320d3e328834f869e0e0e4d483838fd60e0e43083838e560e0e3868383841602821a7c3f9069f1ddc1a7c4a5069f20cc1a7ce53069f2b841a7c029069f2b5c1a7cda1069f23941a7c71f069f03a41a7c6ad069f0b941a7cd13069f34cc1a7c691069f0eb41a7cd99069f364c1a7c6a3069f1a7c1a7c6bd069f1aec1a7c589069f29bc1a7c7c3069f056c1a7c0e1069f0d041a7c6b9069f29841a7ce49069f06ac1a7ce79069f12e41a7c857069f00ec1a7c7b505550d061fc83418eee0d06252834185ca0d0668983418d2a0d066c7834182820d06253834185060d065368341888e0d0669d815c867b0bc419ec8650e190cce1f3833394b617c217dc50f092d0b16162811685bb23ac56b42c59e6e0b161f282c58c4a0b163058878853b1a2c56c429782721402145c39105170f9c212427d8c420c2a0a0c68d028109e6188839284db274c136c3c104db17e4185425794aa095e56a82578fd6095e5448257851a095e12b826d8ef2211202fc05f0bbd099601c82658fce09961ee82658a1e17aa12ac7e704ab00e412ac70f070109362df85e8843b2ab45724185830a2b5210dc4210437106c10dc80915c1078e032805283672bb40d9c5c709d9066e3e58612830b1d340c2c2870e8105ee2ef8ad682f3124c0bcc4f50e19055e56383c4828f3d5409cca7700a503ee57080fb86a603ee03080fb876e03ee20d838281eb15ac08340b595c602d63a7840a813325bc1f9407195ca01c6094807180e21e2a042cad9010b0e8c042c189010b0374191406d81d201b6253806d8d2601b61d2806d875e01b6070806d8d3601b6189806d953a01b673a806d82ae01b644d806d803601b203ec8490e1901a61438ad080a7014c034c5690965014e042805395ae014e03480538072014e029807d95aa01f64c9807d8a1e01f63be807d866201f609f807d8a1201f604c807d95b201f62e0807d928601f6577807d826a01f60ba807d816a01f6127807d812601f605b807d827201f607d807d81ea01f62ad807d80fa051e19381478106051e5688147850e051e29e838881f714c408640f589ba03d657080f581f603d608080f581ea051e04381478112141a09ccaef027314bc09cc61d0abd02de05b851c821b078c13240f581f603d608080f589ba03d657080f582760c9a04ccad701330cc404cc2490133094404cc1390133086404cc20d0133084c04cc9050133161c04cc819013301f404cc1850133032404c40858072021602980859326021628780858efa02161988085827e021628480859302021624480858926021656c808595de0216345808581660216042851a80d300e4034c05300d32b54034c99300d3143c034c77d00d30cc4034c50900d301a407ac28701eb2b4407ac1cd01eb2c2c07ac1b501eb03d4086cad9021b1704086c943021b2bbc086c13502e903d601c80f580a603d64c980f58a1e03d63be80f5866203d61f680f5827e03d628480f5843603d612680f58bea03d651980f595de03d60a380f58992) (ReplayFast.packedGroup 6 0xa2c06cc70d01b32b4406cc3c101b1072e62f81cb832a072e02681cb80e6072e03a81cb80ee072e17b81cb953e0a2a0cacc45032b0414623412b98be04ae73f812b95c604ae251812b832a0bda06ccac701b32bbc06ccae501b312bc06cc49901b32b6406cc63101b3218406cc0d9025506f657281bd959606f61e081bd8a1e06f656381bd95de06f601981bd831206f626e81bd86b606f648981bd8aca06f613a81bd90d206f628f81bd8e1a06f60ce81bd8b7206f617981bd8ad606f625781bd9292068a0cec5a3033b250c14e403380722bb2000c0010067014c57640018312000600080338066067601c8aec80672604019cad90067114c019caef00672bb4019c50f091500067aa800195aa00060f480018312000662f800180b6000600780019cfe00065718001855a000603b8001809e0006026800180ea000656b80019b4200064728001864e0006095800181c600061aa80019b0a00060258001851200066858001865200061f680018092000616980018efa00063ed80018fca000669d800183960006428800195da000619d800187ce0006000803385aa00ce2bb8033909200ce0ce803385c200ce14f8033806606f60f281bd855206f60de820389aa080e24a820394560e12000cf67000337fc000c68f00031294000c83300032324000cd97000300a4000c6a300030f64000c6ad00033cdc000c04f00030134000c073000301d4000c37300030ab4000c07700031de4000c743000333d4000cad100032a7c000c001040733f4101c4cd0407129c101c0d50407039c101c1bd0407344c101c8e7040734cc101c12304070574101c3ab04072794101cd9304072984101c69f04070c4c101c3d70407131c101c589040729bc101ce4b0407056c101c1ab04071eac101c0e1040739dc101c34104072674101c2b70407080c1a9cad906a70b2c1a9c68b13e10d061b18aee86771d0419dc75506771e3c19dc0ad0b090ca601c8aec85132b5c144c077051301cc144c04f05130134144c1d905130b84144c57705131964144c79105132bb4144c03907d9003e0078ae48083010456a4285831215020d0c05b034323740d0c8ff0251003e2a0800e81b3040456b400f8312003e289800f8782003e06c800f95a2003e1a9800f8122003e1d0800f850a003e1a1800f8326003e4c9800f82e2003e487800f9222003e0d0800f89aa003e00782a8850b2b1c142c01115dd06661648aee81b30e4406cc3e701b3144c24b400f948a003a024cacb0df500de319803790862b92008cacb00230664008c277002309a4008caed00230eec008c30b002311ac008c46700230194008c50f00232b1c008c28b00232b44008c091002318c4008c011006f0d7c01bc0d9006f004c01bc23d1a7500461dd80118616004622c801188c2004600882a480270e84009c03700270e34024401195da004601c80119bfe004656580118a1e004624580119b8e00461dd801180ca0046685801195b200461fc80118eee004625280119066004614580118022004e018801385ca004e68980139a66004e1d680138d22004e6cc80139b0a004e6c980138d4e004e35e80138b12004e01480138d7e004e35680138616004e56880138c62004e56a80138332004e77a80139ece004e563801388da004e21d8013936e004e24e80138532004e4a580138806004e2ff80138b52004e296801382be004e7aa801395ae004e6d0801380260a164a7828587ca0a1634f8285894e0a1635d828582820a1653782859b1e0a160ad82859c9a0a1634a82858f560a1635c828594c20a167248285953a0a1634d8285875e0a1610d8285874a0a1669d8285811a0a1611e84ee843700c410dc4a704372b5410dc4d704371a4c10dc1b10437012c47340d995da036601c80d99bfe036628780d9891603666e380d99a16036656c80d987f203663bb80d9894a036641980d9919203666c280d99b2e036600880d98062036617280d99a26036669980d98d2203666c980d98d4e036635e80d98b12036633280d98d7e036635680d98776036618580d995a2036631880d995aa036613a80d99dea03667b380d988da036606c821b86be086e19d821b881e086e4df821b871e086e7aa821b87ce086e2b8821b90c2086e1f2821b95ae086e6d0821b87c2086e34f821b94d2086e35d821b9b1e086e537821b8d2a086e0ad821b9c9a086e35c821b8f56086e530821b9c92086e54e821b8d36086e1d7821b874a086e21d821b8532086e2f9821b929e086e04e84d683332bb40cccacb03330eec0ccc30b0333143c4a6401195a200461dd801186160046318801188ce004622c801188c2004600e80118036004626d80118e12004619d8011854a00460088199802e06661af8199840206664df819984d212f201dcd0b007711b401dcaed007700e401dcef500772b6401dcae300770e0c01dcc5f00770cf401dcdc7007737fc01dce7f00771d1401dc7c500771d0c01dcd3b007703d401dcae10077394c01dc9e1007706a401dc03b03330a140ccc7af033329b40ccc00b033318e40ccc19913d900ee1fc803b8eee00ee252803b85ca00ee04b803b9a1600ee689803b9a6600ee1d6803b8d2200ee6cc803b9b2600ee353803b8d7a00ee2c4803b805200ee35f803b8d5a00ee3e1803b8e8a00ee73f803b95c600ee463803b91aa)) (q (ReplayFast.packedGroup 6 0x4740b2c56113550476239811d93c62b9202cc059023b000408ecae1023b015408ecad1023b274456a40d9959603663f380d981b204761f6811d80722bb206cc00101b303bc06ccae101b3276406cc0d9023b2b2c08ec7e7023b0d3c08ecaed023b0ccc13240d995ae036657280d98312036602c80d98002036657080d995aa03664e880d995a2036656580d98fce03661a780d9818a036606c811d8bbe04760b7811d95da0476287811d8f96184a02cc16500b3047402cc18900b301640c1c00103072b840c1cacb030727640c1caed030703140c1c1290307164c12a4165823a05960c4816581de05965658165818a059602c816580020596570816593b2059656b816583b605960948165884205965438165882e059616c8165866205963f3834e823b2bb408ec039009101e620b807881df03bc565411995da046656c811995de0932077c05315d9036600080d995c2036609480d98af2036602c8a1e816f143c05bcad9016f16fc2e7405b8fbe23f2017c10311fd003e287800f90aa003e1b5891080032b54000c02f00030004007c05b001f1354007c00f016f031405bcaed016f143c05bcae5016f0f0405bcacb016f2b1c05bcaef016f0ac405bc1b1016f12bc05bc95d016f126405bcad9016f047405bc0b701b3157c06cc4c301b309f456e40b7807202de57780b785de02de13a80b790d202de38680b786ea02de09a80b7816e0aa2007c00f01b32b8c06ccad501b300bc06cc00101b3031406ccaed01b3143c06cc03901b32b1c06ccaef01b32b2c06ccae501b30f0406cc2ef01b306c406cc35501b312bc06cc49901b32b6406cc60301b317cc06cc90f01b313b406cc27501b301f42f8405b801e016e571805b95aa016e017805b8002016e177805b8362016e1aa805b818a016e576805b8072016e177805b95ca016e565805b8a1e016e488805b84ea016e386805b958e016e577805b8782016e4de805b80b6036633a827c80b72bb402dc50f00b72bbc02dc84900b72b64245402f88362b92013c3e70d15000606c8001805e000668580019b0a000602d80019bfe000601380019b8e000607780018002046657684ae80b700e4576402f80b600be56a802f80ca00be000802f83f600be094802f91ba00be1f4802f830600be56b802f820a00be017811995de0466271811984de046610481198a0a0466226829c81b321d406ccad901b3016c06ccaed01b300e406cc0d90233062408cc0010233012408cc28b0233143c08cc0f50233267457740f595ca03d61e080f590ea03d656c80f5955603d669180f59a4a03d607a811984ea046636f88ce81b3348c06ccd2501b321d406ccad901b31ecc06cc60701b32b5406cc12701b307ec06cc0e301b32b5c06cc04b01b3218406cc7eb01b323d415540279dea009a017cad7005f21bc017c127005f038c017cac7005f2934017c761005f2bb4017c039005f11e4017c28b005f1de4017cad1005f2a9c017c1190b35009e0178027804e036606c80ee829b1f9c0a6c9db029b2bb40a6c039029b014c0a6c265029b0ccc3c440ef95ca03be1e0878a81b3000406ccacb01b32b1c06cc28b01b32bb406ccf6701b30f9406ccad101b306f47aa402f95aa00be06c802f805e03be00080ef958e03be57280ef88da2bba06ccee701b33b9406cc45d15c900be0fd802f95ae00be46e802f80b600be0d0802f8b3600be15c802f95a200be3a1802f8b3200ae0b2802b8e322bba013cc5f004f0654013c68f004f1294013c05b004f2b54013c00f004f39fc013cae3004f072c013c14d004f00ac013cd3b004f00bc013c001004f07ec013c129004f2374013cad7004f367c013c02701b3166c06ccad101b30e6c06cc39101b3056406cca3d095100be0e5802f87f200be56c802f95da12ba015c1cb00570fe4015cad9005731e4015cc770057088c015c26b00570534015c0290057317c015c19500571a3c015c4a5005720cc015c7e30057365c015c6bf00571ab4015cd3100572b54015c00f005739fc015cae30057013c015c04d005701cc015c07500570dcc015c7df00571cec015c0d900570404015c02b005f040c017cad7005f367c017ccf3005f0524017c6a3005f1334017c6bd005f0eac017c589005f364c017ce4b005f1a7c017c7ab005f1aec017ca6f005f00bc077c0ef03cb05640f2c4a703cb24540f2cd8f03cb1a540f2c6b903cb29840f2c05703cb06ac0f2ce6b03cb39a40f2c4b903cb237c0f2ce5503cb06a40f2c63703cb019446840ef80ee03be03980ef809a03be03a80ef953e0a2a017c0d9005f040c017c02f01df016c077cad501df003c077cae301df0004077c12701df166c077c0ef03cb12541c341cb8052072e62f81cb832a072e34781cb894a072e41981cb8fc6072e6cb81cb8d7e072e35681cb9a62072e02781cb809a072e03981cb80ea072e1b981cb80ee072e07481cb85ca072e68981cb9a5a072e1d581cb9b26072e35381cb8d7a072e2c481cb9c96072e3d581cb8396079669d81e581b2079608081e5805607966cf81e599e6079634f81e5894e079635d81e58d26079653781e5875207960ad81e59c8e07966c781e58d2a079635c81e594c2079654e81e58d3607961d781e5874e079654f828a81b31f7c06cc05b01b304a406cc18901b3000406cc03301b32bb406ccae501b3) (q (ReplayFast.packedGroup 6 0x40e0f48103869e040e3be81038252040e2e4810395ca040e77a81038f22040e17881038b26040e23f8103838a040e685810381b6040e0d98103947e040e2e283a281df0004077c05301df2b84077c11501df105c077c90d01df0f9c24b40ad8aee02b640380ad815a0b6a03cc00100f32b8403cc01f00f3013c03cc07500f3013403cc07700f3003403ccad700f30c9c03cc07901df0154077cad1051501e64f0807995da01e60628079807201e6029807980f203be3be80ef866203be16c80ef85c203be20b80ef8aee03be54380ef85aa03be210890280f3031403cc18900f304a403cc13100f32b9403cc44500f301e429240df85ea037e3f280df87da037e01c8aec803f003400fcad7003f013c00fc075003f013400fc077003f0c9c00fc001003f2b8400fc073003f007c06fc1d901bf07bc06fc9e101bf037c077cad101df2b84077c11501df2b94077cad701df2784077c0ef02070314081c67d0207040c084c261021304a4084c5930965040e0718103820604261f3849682070cc4081c33b0207014c57640ef818a03be4f180ef825203be2ef80ef838a03be57680ef869e03be287819a81bf193446c40db95b2036e0a080db91c60422068caef09150036062800d80020036570800d801a034606d80d181be034608180d18342034606880ef90de03be52680ef95aa03be57680ef807203be07781bf8efa06fe57181bf831206fe27c81658af21252068cad501a32bbc068c1a101a30034068c0df01a303440b2c00102cb2b840b2caed02cb00e40b2c50f02cb05940dfc421037f2b940dfc5ed037f27240dfc401037f07a40dfc77d037f124c0dfc613136505960d0816580020596570816592fa05960068165857605920dec68f037b12940deccfd037b344c0decd33037b0eb40dec4cd037b0eac0decd99037b364c0dec6a7037b29a40decd8f037b1a840dec3d7037b16240dece4b037b39840dec0e1037b06dc0dec695037b29bc0dec22b0a2906de34781b7894a06de67e81b7899a06de68981b79a6606de26381b7875628620d0c05315d9060e71e818386fa38ea006c00d0307014c576410182b6040673b81018982040679b8101874e04061d78101858604060d581019c920406739810187c6040647b81018c520406160871c801b2b54006c00d0203060c080ca5302032934080ca55020304040d0caef034306840dbc861036f092c0dbc9a9036f2a540dbc7eb036f28fc0dbca3d036f1a2c0dbc3a3036f1e1c0dbc9ed036f074c15541a1949a068657781a195da068628781a195b2122a0c1c00103072b840c1c90d03070f9c25941019b0a0406062810198be04060ca81018d1e04062528101842e040603b810180e6040603a8101809a040656a8101850e040654f810182b20406172810189ee04066998101875a04066cb810195a2040602a81018622040617581018056040607181019cfe0406571810195da040601c81019bfe04067b381019eaa040602c810180020406729810195c204060278101949a040652a810187ca04062568101869204061738101800a04063fd810195ca040677a81018202060e68581838306068669d81a1823a06866cf81a1864e19f20c1c7df0307236c0c1c73b0a9d040677a810195ca0406062810198be04067b381019eaa040632b81018e0e040657781019b0a04063478101894a040610b810182b20406172810189ee04066998101875a04066cb810195da040601c81019bfe040601481018202060e1a781838146060e3be81839a76060e0c4818380be060e6cf81838cb6060e35181839b26060e1ec81838c72060e3c881838d3e060e356818387a6060e1eb8183898e060e53481838b12060e53781839b1e060e3e1818391ee060e34a818394c2060e35c81839b92060e6e38183851a060e1f3868a823b00a408ec68d023b0eac08ecd93023b1a9c08ec3d9023b29a408ecd8f023b1a840df410195da040657781018a1e0406430810195b2122a077c03901df1154077c18901df1c9c077c42101df2784543400d8202003656a800d80020036570800d93c20036145800d84be0036568800d80aa003600680ef823a03be077890c823b2bb408ecad5023b03bc08ec755023b20ac08ec831023b209c08ec82f023b1f5421d400d81c60036143800d86920036277800d95a20036002800d801a0476048811d882a0a92080c05902033d54080cf6702030474080caef02030f94080caed020300e4080cdff02030004080cae1020304040c1cae3030719240c1cd8503072b540c1c0c5030706540c1cc5f030701dc0c1c073030701340c1c075030727840c1c28b030712540c1c25f03072a7c0c1c1bb0307342c0c1c165030725f40c1c4df03070a340c1c1b7030707e40c1cef5030725ac0c1c1d503072b640c1cdc9030700ac0c1cd3b030721d417b416595da0596287816587ce059651f81659446059615081658d160596249848e823b2bb408ec001023b2b8408ec9cd023b0f9c17d41018c9204065768101807204060778101921a04062a581018eae0406413810183121df2077c51301df0f9c24b405980b203be08080ef95ae036656580d98fce03661a780d990c2036656c80d990de036657780d995da03662878a3480b303bc02ccacb00b3000402ccae100b31f9c02cc05901b3036408ec0e3023b) (ReplayFast.packedGroup 6 0x3be3c680ee81cf2bb4073c50f01cf039c084cad90915039e56a80e78362039e01780e78776039e57180e78002039e57080e793c20f2a06acaed01ab3d9c06ac05901ab0f9406ac07901ab2b5c06ac6c101ab013c06ac07501ab013406ac07701ab0c9c06acda101ab2b5406ac00101ab2b8406ac02f01ab0eec06acae301ab125406ac05501ab06a406ace7f01ab11b406ac19501ab00e406acdff01ab3bd406acd8501ab00a406ace5301ab01cc06acc5f01ab19f406ac68f01ab038c06ac63101ab039c06ac0d502131294084c35502131f4c084ccfd0213040c084cad90213371c084c3f9021308ec084c71f021303a4084c6ad0213129c084cd15021334cc084c69102130eb4084cd990213364c084c6a302131a7c084c6bd02131aec084c589021329bc084c7c30213056c084ce4d02130424090c2a502431484090c5bd024317c4090ca6502431f24090c577024334ec090c547024327dc090c0db02430764685410980020426729810995da042601c81099bfe04266d081099b0a042601481098e3e0426356810995ae04263608109832a04263478109894a04263e9810999fa04261fc810981d2042625381099a2a04266998109875a042634881099b32042635181098d7a04262c481098f8604266c981098d3e042635d810994de04260ad810981c204261aa8109847604260f9810995c204260d481099dea042603b810980e60426026810980ea042615d810983060426278810988e2042669d8109862a04261e88109953e04261e981868207143c2454079801a01e656a8079800201e6570807980b201e60178079877601e65718079892a01e602a80799cfe01e620e80798cae01e62368079832a01e657680799ece01e601c80799bfe01e628780799dea01e66c28079805201e6729807980ee01e60398079809e01e6026807980ea01e631c8079891601e656c80799b8e01e61fc807990c201e621f80798eee01e63868079953e01e625280798fbe01e60188079842e01e667e80799a7601e627b8079919201e669980798d2201e66cb80799b2601e635f80798d4e01e635680798d7a01e62c480798f8601e6081807981c601e60d88079862201e6175807998be01e61e9807994d201e66c780798d4201e635d807994de01e603c81098e0e04264b9810994c2042635c81098d2a04266cf8109864e19f203cc00d00f32bb403cc03900f3218403cc70d00f32b5403cc00100f32b8403cc3bb00f32b8c03cc49500f3015403cc41d00f301dc03cc04f00f3013403cc07500f33d5403cc14700f3107c03cc15300f32a0c03cc0790519040e28781038916040e56c81038072040e43081038e1a040e3ed810395c2040e0d4810395aa040e1aa81039352040e125810383e6040e3c781038f1a040e53a8103873e03be1ce8738813b18c404ec121022d00be04e802f883e00ba04ec0ef013b016404ecaed013b143c04ec00d013b122c04ecad9013b0c2c04ec657013b3d9c04ec039013b3d5404ec065013b0f9404ec707013b342c04ec09d02072184081c70d020709d44a6409d80020276729809d95da027601c809d9bfe02766e3809d9b0a0276014809d95b202761fc809d8eee0276252809d9066027603b809d80e6027603a809d809a0276145809d953e0276018809d85ca0276689809d9a6602761d6809d8d2202766cc809d8d7e0276356809d9b260276353809d8d7a02762c4809d8f86027673f809d95c60276236809d9dea027656a809d80b20276570809d95ae02766d0809d8d82027634f809d894e027635d809d82820276537809d9b1e02760ad809d9c9a027634a809d81c2027635c809d94c202760e0809d80ae02761bf809d862e0276735809d91d2027669d809d91e60276463809d903a193a017c73f005f0034017c30b005f1184017c459005f2b54017c001005f2b84017c0ef005f2b8c017c495005f1674017c055005f2bb4017c50f005f122c017cad9005f00e4017c077005f013c017c04d005f01d4017c02f013b09d404ec70d013b067404ec861013b29dc04ecad7013b02740a9402f80b200be576802f8a1e00be245802f95b200be185802f88b200be56a802f8ab600be2af802f898600be269802f8a3e00be301802f8bf200be276802f87ce00be2b5802f805e040e33e81038d86068a077c00d0021037e28780df95b2122a056cae3015b23f4056c73b015b0c5c2d7405b9a16016e419805b9a66016e6c2805b95aa016e254805b831a016e69d805b91d2016a03ccad500f3000403cc77900f301e4056c093090501e657080798c9201e63c780798f1a01e60ef8734803f2914127400d95aa0036576800d801a007e027801f80ea007e026801f80ee007e062801f95ae007e193801f803e01e6000807995c201e64f0807980f202b602980ad815a037e01c80df9bfe037e6d080df98be037e0ca80df8d1e037e25280df8d82037e3e980df8e76037e69d80df9192037e67e80df80e6037e3a180df953e037e0ac80df894e037e68a80df9a66037e32d80df9b32037e35180df9b0a037e6c980df8d3e037e1eb80df8b12037e26380df94de037e72680df82b6037e72980df8cca037e1ec80df8d5a037e3e180df9eaa037e56880df80aa037e02c80df81be03be08a80ef9ece03be07781038886040e16c810395b2040e1988103867e)))) (q (q (ReplayFast.packedGroup 6 0x2060408ae4815f06243584081810202be20f80af8aa61cfa040c081015f09d4057cadb015f0624057c2c9015f0c7c057caed015f02bc05fcad9017f093405fc5bf017f086405fc56b017f167c0b440af8a8602be56d80af84ea02be0c480af8e1a02be4a180af863e02be57680af83da02be05f80af8ad602be2b480ae817f0bec57640a580222b8a040c27501032b6c040c18901030b24040c70d01030c7c040c081014b2bb4052c001014b09a4052c543014b25bc291408b98f2022e63b808b87f2022e0a58ad880f32b5403cc9a70ead01de576807784ea01de56d807780ea01de572807780ee01e61648079831201e603c808b8702022e433808b8116029620080a5838a02961f385e881172b64045cad501170cfc045cae501170014045c0010117047c045c4570117116c045c30501170c0c045c577011702fc045c22d01170864045c61301172bc4045c7550117022c052c349014b1cfc052ca4b088901e656d8079958e01de572807784ea01de56d807780ea01de072807781ae01de57780778bda01de03b807990d201e6308807995ca01e6072807981ae01e62f680798a8e0c2a03bcae500ef039403bc0d700ef2bbc03bc5ed00ef09d403bcadb00ef01d403bc18900ef0bfc03bc07700f312bc03cc5e900f3151c03cc61100f31f2403cc61700f3105c0c5407795b601de19f80778a8e184203acadb00eb16f403ac7cb00eb2bbc03ac789158d01ce16480738312108a038c20b0e1901661f383ee80ab18e416e404f93b6013e4f0804f95c2013e3c1804f89ca013e572804f8782013e576804f8a1e013e421804f84e6013e4ae804f8b9e013e0c4804f88120662026c159009b03a4026c145153d00060008ae4805f0294577400d90c600363ed870c80030034000c001005f2bbc563400195da0006000802f95b200be287848a80030154000cad70003013c000c07500030134000c07700030c9c000c02f00030bbc000c18900032b54000c00100b32b8402cc05900e31c9c038c16515c5016602a805995ae016636080599b420166017805985de016662f805985ea01661788059832a0166006805995da01667b38059807201666ff80599dea01666c2805980b201c6000807180ee01c60398071809a01c603a8071883e01c67aa8071958e01c6145807187ca01c65778071953e01c62368071802201c600a807195c601c673f80719a1601c602d80719b8e12ba02dce5300b71a3c02dc4a500b71f4c02dccfd00b70fe402dc0e900b7129c02dcd1500b734cc02dc3ad00b71a4402dcd9900b700a402dc6a300b70f6402dc6ad00b7364c02dc69f00b70f5c02dc58900b71f0c02dc14100b7363c02dc69500b70f5402dca6f00b7056c02dc0e100b70f4c02dc6b900b7061c02dca6100b70e9c02dce49096901560ca8055805e0156177805598be01563478055894a015600680559112015657680559ece015601c80559bfe015677a80559b0a0156014805595aa015602c805580020156729805595c2015631c8055842e015667e805580f201561fc80558fd60156074805589ee015625380559a6601563488055875a01566cc80559b260156353805587b20156356805581aa01566e380558d7a01562c480558f860156073805588da015656380558022015657180559cfe01560388055883e01567aa805587ca015602a805b9b3e016e1b6805b80c6016e533805b947a016e2e8805b885e016e536805b93da016e02d80ef841603be3bf89a880ab2b5402ac07900ab10fc02acad100ab039c02ac07100ab101402ac0ef00ab00bc02ac07700ab01d402ac04d00ab0154081c2ef02070624081c04f02070c9c09840ef81c603be2ce80ef952a1482038c02f00e301e4038c07500e30134038c43f00e32b44038c05500e30bbc038c18900e3013c038c07101df0004077cae101df0164077c00d01df2bb4077c02f01df01e4077c0d501df039c077cac701df3d9c077c0ef02073d54081c3e502070654081c639020710fc081cdc702070044081ce7f02072b8c081c46d0207394c081c039020737fc081c2ef0207317c081c68f02071294081c217020733f4081c3f9020703a4081c4f7020734cc081c3ad02071a44081cd9902073614081c0290207364c081c6a702070f64081c6ad02071af4081c58902071f0c081cad102070154081c4a702072b54081c7eb02072224081cef50207367c081c36d0207018c081ca67020728f4081c5d102070c1c081ca6d02070414081c05b0207065c081c77f0a4903be00680ef805e03be03c80ef80ee03be03a80ef809a03be21f80ef81aa03be56880ef80aa03be56a80ef8fd603be44480ef85de03be02780ef94ee03be34180ef80c603be0a988f481cf0034073caef158d035600680d581aa039e5778ac681ab2bb406ac50f091501e6006807995da01e656c84ae805f0034017c02f00f32bbc563402f801a00be563802f801a00be576802f95aa00be000802f95c200be03b802f809e00be026802f80ea00be0178079883a01e61dd807995c601e624a8079835201e602a807980f2035656b80d5864e035607380d58cfa035608180d581aa03be07180ef95b203be7aa80ef828e03be1aa80ef83e603be10280ef883e03be54080ef8b0203be21a80ef8eaa03be3a080ef8af203be39080ef873e03be18f80ef8fb6) (ReplayFast.packedGroup 6 0x11623080458c6201160ee80458606011603c8045854a0116022810f8c922a92081cadb020709d4081c50902071c34081c86102072bb4081cad9095d03ee56d80fb84d203ee13b80fb84ea03ee57280fb88f603ee57780fb81aa03ee00080fb92de03ee30880fb8a5203ee297820081d70f9c075c01101d7245c075c97d01f5035625980d587ce035603980d580ee035656d80d584ea035621080d581aa03ae57680eb8a1e03ae13780eb9a1603ae14580eb81d6040e40081038922040e56d810395b2040e279820681d72b6c075cad501d72b94075cef501d73614075c0eb020737fc001cad70007043c001cda100073d54001cf6700072b1c001c65700071c1c001caef000711b4001cacb000700a4001c42100070044001c41b00071014001c47f00072b8c001ce7f00072b84001ce5300070524001c0030207006c081c9e102071ddc081c03102071294081c2e5020720cc081cd13020734cc081c3ad0207365c081c6a302070f64081c6ad020703bc081c10502072b64081cdc702071a44081c6bd0207364c081c58902071a7c081c7c302071aec081ca6f020725cc081ca610207040c08ccc5f021306c41e5410595da0416287849082070b9c081c77702071294081c03102070b94081cd1302070504081cd8f02071a54081c9e502070f34081cd3b02070ebc081c7ad02071cec081c74f02070c5c081c723020723541d340f98d7603e61ea80f99b9203e634a80f98282363a077c34704f1039e68580e79bfe039e3cc80e78f36039e0b180e7851e039e69d80e7918e039e474811c81ab071457240cb8ede049a05fc061017f167409340af95ca02be1da80af88be045a056cac7015b219c1a740ab9b8e02ae56c80ab87f202ae3bb80ab894a02ae41980ab821e02ae07480ab85ca02ae68980ab9a6602ae1d680ab8d2202ae6cc80ab8d4602ae35e80ab8b1202ae01480ab8e3e02ae35680ab9b2602ae34f80ab8d7602ae53780ab9c9a02ae3d580ab95a202ae08380ab95ca02ae23680ab9dea02ae0ae80ab85ee02ae35c80ab8e1202ae26d80ab803602ae53080ab802e02ae15280ab88fe02ae02b80ab894202ae73480ab91d202ae06580ab8bee02ae10080ab8782103204dc2470539020656d808195aa02060b580818bd602060bc80818f8a1cb2039c02f00e7090c039c49700e700bc039c22f00e72bb4039c07700e709d4039c3e700e715ac039c18500e72b44039c07301032b5c040c09b01032bbc040c58101030204055cad9015716fc055c325015705a4572409b95b6026e164809b8312026e177809b95ca026e083809b883e15e2040c07301032b5c040c02f01032bb4040c077010309d402ccadb00b32b5402cc3e700b3061402ccad100b315ac02cc73b00b30164040c7170103041c040c37701030c7c2c7407387ce01ce576807395b601ce039808195de0206040809b8806026e2df852c81032b6c040c02f010309bc040cad501030f9c040c18501032b44040c22f010309d4040c73b01030164040ca65010323b4040c7170103038c040c9a701030c7c040c86901032b94040c41f010308fc040c2d10103013c3d0407395b601ce017807395aa01ce1f38073830a01ce568807384ea01ce164807385de01ce13780738a6601ce57180738e7601ce532807381c601ce17e807380e60206570808191a202060568081809e0e52017cadb005f00bc040caef01032bb4040c053158d00be69d802f95b600be576802f80a600be56a802f80ee00be040802f805e026e20b809b8afe026e2be809b8b02026e56b809b8156026e2b5809b8ad2026e2d0809b854a026e04d80af95b602be13a80af90d202be38680af928602be24980af8da22b6204dc18901370bbc04dc889013702fc04dcad9013716fc04dc3fb013702bc04dc57701370c0404dc09b03f902be05785f0817f2b5c05fca95017f1fac057c0dd015f03e418340ab815602be57280af883e02ba031c76700c502ae56d80ab84ea02ae16480ab8e1a02ae4a18118805f2b6c017caed005f014c017cd85005f00a4017cad5005f3d9c017c077005f37fc017c275005f00bc055c18901570bc4055c2f501570bbc055c88901572b94055cef50157317c055c41f015711b4055c5b9015715ac055c56901572b2c055c1e301572a04055ca7101572b1c055c2970157042c055cf370157342c055c65701572b44055c68f0157143c055c277015709a4055c4c1015714cc055c579015708fc055c4a501572a84055cae3015739fc055c10701571d14055c8330157367c055c0550157239c055c8c9015706dc055c4cd015734c4055cd97015729bc055ca690157196c055c6a30157363c055cd9301570f64055c6a101571a54055c6ad01570f5c055c22b01571624055ca610157056c055ce4d015706ac055ce4901571eac055ce7901571914055c0bf015711dc055c951015718a4055c2cd01571ad4055c12301572a7c055c0ab089d02fe56b80bf9cd602fe3fd80bf885a02fe1718760805f2b6c017caed005f014c017cae5005f2b2c017cadb005f09d4017c70d005f0b24017c869005f2bb4017c053005f01dc017c02f017f143c05fc41f017f16e405fc56b017f15a405fca81017f0a2c05fcad1017f02dc05fc861017f2b5c05fc1a3017f041c05fc50b017f297405fc133017f12fc05fc5b31251)) (q (ReplayFast.packedGroup 6 0xfe472803f876a00fe1e0803f953e00fe02d803f8ada33ca01acae5006b035401ac035007f014401fc8710e7d00d656d803584ea00d6039803595ca00d60268035958e00d65778035896600d6022803595ae00d60c480358e1a00d60338035802200d673f803595c600d60c0803598be00d67aa80359ece00d632b80358e0e00d6565803584d200d613b803587ca00d6145803595a200d656a80359b0a00d668580359b4200d61f3803580ee00d600080359bfe00d6257803595b200d6398803580fe00d60718035862200d605280358eae00d63b78035908e00d66928035806a00fe045803f9a7600fe120803f847a00fe18b803f8f9e00fe14c803f811e00fe01f80a9889602a639180a9941602a615d80a9855602a615280a9857a2812045cad901170fe4045cdc701172394045cae501172bbc045c46d01173bd4045c0ab01170bdc045c007011500d656c803595b600d613a8035831200d63868035896600d61f380359bfe00d603b803580e600d6022803595ae00d66d08035851600d602680359eaa00d67b38035959600d6563803587ca00d613b803584d200d632b80358e0e00d6572803580ce00d662f8035830200d605280358eae00d642380359a4a00d656880358ede00d65778035802200d6571803580fe00d6071803587f200d66e3803591ca00d623680359b0a00d677a80359a1600d607680358ae200d601a80a99a7602a604582f6806b090401ac23d0069029647280a595b202961fc80a581d202961f380a58e6202966e380a595ca029656380a595de029600880a59cfe029657180a588da029656580a595aa02966c280a59dea029668580a58002029639d80a58e8a029601d80a59a76029669280a58156029617b80a58ae2022e00e808b8f7e2a7a03fc5f100ff21241aa40678312019e563806795de019e56a806787ce019e0d880678cea019e257806795b2019e424806786aa0292028cadb00a30134028cb4100a32b1c028caef00a32b54028c27500a30354028c4b300a30f9c028c72700a32b8c028c05100cf0bbc033c1b100cf19d4033c70d00cf0d54033c84900cf2b6451a405195b6014613a805180e6014602680519596014606a80518e4e014673f805195c601467aa80519ece0146563805195ca0146577805188da0146134805184ee01461f2805185160146568805195aa01466c280519dea01466858051808a01466d0805195ae014603b80519bfe014662f805191ca014639f8051876a01461e080518a8e014657080518a1601460d48051824e01463b78051811a014649480518e8a01462578051813e014656c80519b8e014654f8051867a014602d80518ec6002a026c269009b09dc026cadb009b12cc026c3e7009b01cc026c077009b0354026c045009b2b5c026c275009b0a2c026cad1009b0314026c343009b01e4026ca8d009b342c026c8e5009b317c026c68f009b1294026c833009b0fb4026c2f5009b0bc4026c33f009b0d3c026cd85009b00a4026cad5009b3bd4026cae5009b3684026cf55009b37fc026c04d00a30144033c06700ff022c03fca9f00ff0b3c03fc2e700ff344c03fc68d00ff34cc03fc3ab00ff0eb403fcd9900ff364c03fc6a300ff1a7c03fc3d900ff0f5c03fc0f900ff1ab403fc58900ff29bc03fce4d00ff1eac03fc0a900ff1d2c03fcf6700ff1cfc03fc72700ff257403fc54700ff156403fcae300ff39fc03fce5300ff3cb403fcf3700ff01fc063c0ad018f2adc063cab5018f2b64063cdc9018f1c6c063cee7018f2454063c707018f363c063c2cb018f1a54063ca6313bd01fe685807f91ca01fe62f807f8d1e01fe252807f906601fe699807f875a01fe346807f875601fe6cc807f95de01fe285807f87ca01fe236807f80fe049a054c50f0b9d01fe21980e6809b2b6c026c0d5009b09d4026c3ed009b2b94026c001009b013403fc0ad00ff2bbc03fc96f0801013656d804d84ea0136039804d95ca0136000804d94360136259804d87ce013603b804d81aa0136022804d95ae0136145804d95a20136062804d8686013603c804d8c660136546804d9a160136472804d98be0136347804d894a0136419804d87da0136178804d867e01361a7804d95aa01366c2804d9dea01366d0804d9eaa01366ff804d95b2013643a804d8fc60136698804d9b2e01360fb804d9e5e0136079804d8fb201362df804d9ece0136200804d8e7e0136577804d8e360136063804d87760136383804d95e20136026807f864e01fe571807f9cfe01fe4ae807f815e01fe2ac807f815201fe172807f9ca601fe2ce807f9e6e01fe63b807f9a2601fe097807f819601fe165807f886601fe046807f8e8a01fe073807f9a7601fe173807f80fe03ee00d80fb8ae20a92079c50f0b9d02be57280af815e118a03ccae500f3139403cc87100f3278403cc11700f30e2c03ccae100f303cc05f404585160116576804595a2011656d80458206011617780458312011613a804595ca0116259804587ce0116022807995b201e627980798d0601e64e58112808b2b6c022c275008b011403cc789095d011613a804588f6011657780458b7e011656d804590c20116198804595a2011608180458312011613a804595ca011623d804595de011606a8045896601161f3804580ee011607d80458a52011604180458432) (q (ReplayFast.packedGroup 6 0x2c668980b180e602c669980b18d2202c61f080b19b2602c653480b18d3e02c66c780b18d7602c634a80b194de02c635c89e881432b84050cef501433d54050c3e501430524050c77701431294050ce5301430bac050c311014300ac050c1b10143317c050c28701432274050c0a101630014058c34901630144058c36f016303a4058cda1016102860a480a1854a028608580a1803601f204dcaed0137143c04dc3e7092d01f632b807d8e0e01f63bb807d894a01f6419807d859e01f6689807d9a6601f6348807d9b2601f6173807d828201f66c7807d8d4201f635d807d94de01f6464807d9b2e01f6014807d8d4e01f61ec807d8d5a01f61eb807d8b1201f6039807d805601f61f2807d92e601f617b807d94c201f6536807d8d7201f6141807d8dca01f61e183a480e3107c038c0ab00e32bbc038c42100e32bb4038c43d00e30f9c038c50f092d000e01d80038362000e20d800395c2000e59780038822000e2028003850e000e568800395b6000e0558003883e000e21080038e76000e3ef8003800601c6577807188f601c61648071887a01c60568071958e01c656b8071861e01c6105807185fa01c651e807195b201c65438071869e01c62e28071885601c620b8071956a01c65588071869201c600280718ea601c61528071820e01c602f8071852601c616b8071866a01c6151807185361f3a001c41f00072b6c001c7df00073bd4001c0ab00071084001caed000700ec001c41b00072b84001c50f00071044001c28700073614001cdff000701c4001cad9000716fc001c16b0007256c001ca23000710ec001c593000702d4001c0650007342c0014071815601c656d807195da01c6287807180e201f624b807d802a164a038cadb00e31f7c038c73b00e300ec038c41b00e32b84038c28700e32b44038c41f00e31084038c07100fb0f9c03ec0eb00fb20a403ecae300fb1d3c03ec31700fb1c8c3b2407195b601c63ef80718e7601c601d8071883601c6570807180fa01c604d8071887201c6469807190c201c60b6807180e227b203ecadb00fb1f7c03ec41f00fb02ac03ec42100fb2bb403ec73b00fb00ec03ec50f00fb01f4050c13f01432a14050c83f014320f4050c20b0143202c050c4470143184c050c403014316fc3bd407d9bfe01f656d807d883e01f6576807d9b0a01f601d807d882201f6685807d8a1e01f625b807d850e01f63ef807d9dea000a01dc03b00fb34ec03eca65084900ee56d803b814200ee563803b95de00ee00a803b95b600ee055803b883e00ee210803b818e00ee20d803b95c200ee065803b81aa00ee3ac803b814200ee076803b95b200ee1e7803b9b8e00ee563803b95de00ee008803b9cfe00ee7aa803b9ece00ee1f2803b882200ee077803b82aa00ee77a803b880a00ee0a4803b8eee00ee252803b9ca600ee62f803b809600ee6c2803b9bfe00ee685803b807601f6002807d8a4201f6028807d87ce01f654a807d81d201f6544807d8cf601f66d0807d913a02c201dcd0b00772b6c01dc41f0077108401dc0c70077106c01dcae1007701f401dc28b0077032c01dc0d500771d6401dc0a1007703b401dcdc700772b6401dcac700772bbc01dc01100773d5401dcf6700770f9401dc88f0077104401dc0ef0077055401dcef50077101401dc1490077317c01dc04b0077361401dcdff007713e401dc10b0077006c01dc0e900770bdc01dcd25007700ec0f040ed95da12ba050c0ab0143164c259401f95b2007e1e7801f8746007e155801f8142007e004801f9522007e3fa801f8eea007e19b801f8f72007e07e801f8646007e0b8801f8126007a06ac0ab01ab01f406acadb01ab222406ac59301ab2bb406ac50f0bf9032e20f80cb95b6032e57680cb8516032e20280cb8822032e28780cb965e032e01a80cb8196035656580d5893a160a065cad101972b8c065c09101971434065c3bb0197157c065c17101970444065c18f01970a94065c59d01972914065c1a701970234124407d95da01f6287807d80fa032e1f38496801b003456d407d815601f620f807d884201f656d807d95da01f601a807d883601f6287807d950a01f621e807d951201f63a0807d8eaa01f6577807d802201f6571807d86aa01f60e3807d819601f612d807d8ea201f6082807d8f1a01f603e8ad881970cdc06040c795b6031e05580c78842031e57680c7818a031e17780c7958e031e01a80c795de031e28780c78836031e57080c78ca6031e36380c78022031e57180c78ea2031e1e580c786aa031e12e80c795b2031e0dc80c7866e031e01380c081572784055c41b15c102a657680a984e602a601c8344811f038c047c1b1024d022e13a808b8fbe0d1203bc69f00ef1a8403bcd9f00ef363c03bc8e500ef133453440738f5601ce3e180739372392a02dc273007d0146373805191ca2b5a026c317052101161ae88b4806b09bc01a403f84de00d6576803595b600d613a803580e600d677a803595ca00d66858035808a00d66d0803595ae00d606a80359eaa00d66ff80359b0a00d6145803595a200d60268035959600d656380359ece00d6577803587ca00d613b803584d200d62368035806a00fe18f803f90d200fe192803f865e00fe393803f85e200fe17a803f85de00fe56c803f9b8e00fe571803f9cfe00fe62f803f8e7e) (ReplayFast.packedGroup 6 0x2bb4011c04d00470624011c9ff004700e4011cdff00472b54011cd85004701d4011c1d500471ddc011c4a500470bbc011cc5f00472394011c0e900470b94011c09700472324011cd97004700a4011c065004734cc011c65b0047364c011c6a700470f64011c6ad00473bd4011c0350047143c011ce7f00471fec011c231004708d4011c3370047089c011c02b00470014011cd2d004729a4011cd8f00471a84011c3d700471624011c07300470364011c3d5004729bc011c05700472984011c6b900470f34011cdc900470814011c06b0047342c011c4fb004703ac011cad100471c24011c5df0047008c076c021049103ae18a80ea80d7017c035c06b01db2b44075c287064503660ea80d98eee036625280d998be036647280d981d2036600280d98156036621480d980be036624a8ae080770bbc01d40b595aa02d623780b58eba14ea026c04d016b02d406ccadb01b3020456a40b5809a02d610280b595b202d618680b584fe2b92026c04d15c902ae685815c80cb344c032cd1500cb342c032c357094d013656a804d862e0136118804d846a013619b804d800a01360d2804d864601360c4804d81c601360d8804d850e0136568804d80be0136003804d824e0136219804d809e0136032804d809a2b62027c73b009f1f7c0274075846201d611a8075866e01d600280759a7601d618b807595aa01d603a80ab8fbe02ae23780ab810202ae0d280ab864602ae0c480ab81c602ae14380ab95ca02ae56880ab80be02ae39d80ab800e02ae09380ab886602ae055893881030814040c227010308c4040c4cf01032bb4040c03901032b64040c0b501031f7c040c0d9010311f4040caef01030b24040c20b0101036618280d9860603662bb80d9846e036651180d98e761d5a05ac7df016b0c9405ac42b016b2bbc563408186d226aa03acd3b00eb013403acad900cb2b6c032c8f100cb064c572404d8462013611a804d844e01360268065831227fa02ccaed00b3020402cc34b00b31f7c02cc17300b30fb402cc2c900b32bbc02cc55d00b30164032c31700cb2b8c032c01115c9016606c8059869601663ef805982e60166040805995aa0166386805990c2016656b805987da01667b38059859201665778059867a01666c280599bfe01661f380598eae016642580598a6e01666e380598a2201662e7805980ea0166565805980ca016657280599dea016613680599086016657080598022016602c80b595c602d67aa80b5941602d605a83e481b31cec56a408d8a721962040c34b01031f7c040c18901030d34040c081011b121c046c0d915ad02061a5808195da02060c48081869a02060c4808195aa0206572808185de02063ef8081958e020625d808195de020628780818e7602061458081800e0206421808195a2020611f8081811a0206040817a81b30d2c06cc18901b30d3406ccaed01b30bbc06cc3c501b326ac06acaef01ab2b5406acae501ab061406acad101ab023406ac5df01ab1a1c17940cb844e032e11280cb95aa032e1a48754818f03841e840b587f202d63bb80b5894a02d63d680b5958e02d657780b588da02d63ef80b5805202d668580b58b5602d60b180b58e7602d641980b598be02d632880b58c8e02d646880b58fc602d669880b5802202d66cb80b595c602d673f80b58d7e02d618b80b589d602d639180b58d5a02d656b80b59b4202d646a80b5867202d647280b58d4602d626680b599fa02d642880b581d202d635e80b5875602d668980b5894e02d62c480b59b2602d60a080b580e61b2a058c05f15a1013e3d0804f809e058a055c04f0f4102866898d328137099c0d74071887a01c62ea8a88800f000c003c273000f000c003c00700e3064c3a4403b83620d52003c03915d9000e57680038a1e000e03880038006001e56c8a34800701c4001c003000f34ec003c03b000f06c4003c405000f1044003c149000f1ddc003c4a5000f2b6c003c41f000f02ac003caed000f143c003cb2f000f0bac003c311000f00ac003c287000f2b44003cc5f000f3614003c029000f3d9c003cdff000f3d54003c0070137026c050c3e7014328f4050c80b014312dc050c16b01430a94050c10b0143017c050cdc70143006c050c0e901432b5c050cd9f01431c7c050c2cf014318e4050c21701432184050c0d901431ab4050c4f701432324050c8f5014334cc050c69101430f4c050cd9701433bd4050ca6d0143364c050ca6901431a8c050c3f101431a7c050cd8f01431af4050c3a501431aec050c69501431624050c3af014329bc050c6b9014301cc050c69b0143056c050ca6101433924050ca9d014307d4050c3e501431e1443b409b95b6026e210809b80ca2a12003c0ab000f107c003c421000f2b6c003caed000f01c4003c003000f34ec003c03b000f106c003cae1000f143c003c411000f1014003cf67000f37fc003c09b000f2a14003c561000f10f4003ca89000f0044003cae3000f39fc003c0070143371c51a40079eaa001e32b80078e0e001e77a80078e62001e6c280078292001e3bb8007894a001e68580079066001e46480079b2e001e17580078622001e01580078362001e62f80078052001e35f80078d5a001e0508007800e02c63a280b1851a02c656b80b19b4202c647280b18d4602c607480b18d7a02c617280b18b12))))) (q (q (q (ReplayFast.packedGroup 6 0x2d673f80b58ff602d611880b5846a02d619b80b583aa02d63bb80b5894a02d611380b5805602d600280b595b202d66e480b590ea02d601380b5808602d605a80fb8a0203ee6cb80fb98be03ee56880fb8d7e03ee47280fb81b203ee02f80fb8d5a03ee07480fb8d7203ee68580fb85ca03ee03280fb94c203ee41980fb9a6603ee34e80fb9b2603ee35380fb835a03ee35e80fb8d7603ee2c480fb94de1902073c03901cf37fc073cdc701cf00a4073c1d501cf1ddc073c4a501cf0014073cad101cf017c073cd0b01cf20cc073c8c901cf365c073c6bf01cf1ab4073cad901cf317c073c8e501cf03a4073c2e501cf0194073cd3301cf1a44073cd9301cf1a9c073c6bd01cf1624073c07301cf0814073c00701cf00d4073c50f01cf08d4073c22701cf00ac073c09901cf3684073c63901cf1fac073c86101cf01dc073c78701cf1aec073ca6f01cf015c073ca6101cf1ae4073c0ab01cf348c073c21101cf088407640b187e602c62ec80b18bda02c61b280b18ae211d204cc0290133075404cc7770133129404ccd0b013320cc04cc8c90133365c04cc6bf01331ab404cc0e901330b9404cc065013334cc04cc6910133364c04cc6a701331af404cc589013301cc04cc2350133089c04cc02b01331a7c04cc4c7013329bc04cc4770133015c04cccf5013333cc04cc2830133298404cc1f101331ae404cc0ab0133349404cc0bb1a4500861188021846a008619b802195aa008607c802195da008601c802195960086062802195ca008605880218516008656880219a16008677a8021804600865778021806a00866ff80219b0a008603a802183aa00863bb8021894a008662f802191ca0086074802185ca008604b8021919200866cb80218052008603280219a66008632d80219b260086353802187b2008635680219cfe00863fd8021844e00860158021804202660a680998096026604c80e79b42039e2df80e78a1e039e34f80e7898e039e56c80e787ae039e16380e7840a039e03980e78646039e23b80e78882039e0e68054804308d4010cad5004303e4010caed004300e4010cacb00430314010cae5004302c4010c28b00432b44010c00700431d64010c7e70043276c010cef5004300d4010c04d00433614010c07500430754010c77700431294010cc5f00432394010c0e900430b94010c09700432324010cd9700430194010cd330043014c010ce7f0043089c010c02b0043038c010c12700430184010c43300431dbc010c92900432b84010ce5300431924010c811004320dc010c50f00432434010c24900433684010c0e70043008407dc70905cd0266568809995aa02665768099807202663ac809986620266011809995de02665658099806a02666ff8099809a02666c2809980ea02660ea80998eee02662528099818a026662f809991ca0266074809985ca026604b8099919202666cb80998052026603280999a66026632d80999b260266353809987b20266356809980a6026600080999cfe02663fd8099846a02661138099805602660a68099809602666d080998d3e0266263809987ae0266163809980e6026623b8099942e026667a809999e6026602a809985ce02660f580998a2e02660e6809989b602663848099944602661248099802e02662cb809981120262058c0f901630014058caed01632b2c058c0c5016103e601180f98ffe2bba079c22701e708c42184023804603ce4418ae480d708c4035c23500d70cdc035c20501d5008e011806b95da01ae6c2806b80ea01ae73f806b8ff601ae0ea806b8eee01ae252806b800a01ae01c806b959201ae062806b98be01ae472806b81d201ae172806b80ca01ae03580b1807202c602480b1831202c614580b181622b92035cdff00d70754035c77700d71294035c2e500d7025c035c8c900d7365c035c02900d734cc035c65b00d7364c035c6a700d70f64035c6ad00d708d4035c22700d700ac035c93b00d7219c035c86f00d73bd4035cad900d73724035cda100d721d4035c6bd00d71a7c035c4c700d702ac035c58914d5008e026802395da008e56a802380ea008e1188023846a008e19b802395ca008e011806b889201ae568806b80d603ce56c80f39b9203ce28780f39b0a03ce0ea80f38eee03ce25280f3800a03ce00380f380b603ce2fa80f3841a03ce10c80f381e603e607d80f998be03e607c80fd91ca03f607480fd85ca025a07dc05b01f706c407dc0c1093903e643a80f99a6203e602d80f9801e03e672980f983aa03e63bb80f9894a03e611a80f9844e03e601580f998be03e647280f9910603e60c980f981d203e66ff80f985ca03e603280f9958e03e624480f99b4203e677a811a81e7016c079c50f01e727fc079cac701e70314076c5df01db15e4076c05d01db0c9c076c3b501db157c076c0cf0935037622480dd95a2037628780dd86aa03760d280dd8126037644180dd8002037601c80dd800e037601a80dd8bea03760b380dd841a037610c80dd82e203761e380dd876a037610080dd864e0372035c88300d700e44ce402395da008e56a80238462008e11a8023866e008e00280238312008e4ff80238072008e1778023804601ae692806b9a4601ae43a806b844201ae108806b95b201ae102806b81d601ae568806b800601ae2ef806b8af201ae02e813c8047) (ReplayFast.packedGroup 6 0x15e2016cadb005b1df4016c213005b0834016c219005b016c016c50f005b0004016cb2f005b0804016c177005b0ed4016caef005b156c016c171005b157c016c8cf005b1224016c733005b14d4016c0cd005b033c016c15f005b0584016c093005b1854016c19f005b105c016c0e3005b0dc4016c3ff005b0fac1524027818a009e02d80278a1e009e000802781ee009e27c802781da009e1008027876a009e2af8027819e0c2a009c04d00272b6c009c0490027143c009c04d00272b6c009c00500272b2c009c0530027004c013caef004f009c016c28b15a1009e56d80279596009e17780278312009e56a802780be009e2ef8027804e00b6219802d93b600b6570802d8fce00b633f802d83a200b6492802d864200b651d802d893a00b618e881680270134009cadb00272b2c009c0530027143c009c03500270bbc009c18900272b54009c0010027004c016c005005b0a2c016cad1005b017c016c5df005b17d4016c027005b10cc016c05d005b2c0c016c9db005b2b84016c7e7005b000c016c759005b19fc016c12d005b24a4016c1d1005b2494016c331005b1d14016c407005b041c016c837005b020c016c02d00af165402bc49d00af1cf402bc96f00af165c02bca8d00af15c402bc20f00af0a3c02bc09500af0aac02bc81700af1d5402bc8e1079101360158aec8087140c369402b807200ae0c9802b84e61d22009c01315d9008e2378ad48027008c009cadb0027004c015c3310057011c015c0430ef9004e011801395aa004e015801380d6004e0098ad08057008c015cad500571464015c035005708c4015c23500570cdc015c22700572b64015c01300572b44015c49d00570a1c015c0eb00571124015c74100571d54015c4cf00570624015c28500571924015c29500570c14015cae100570924015c5bf00570e5c015caef00571cfc015c9e11341008e56a8023800e008e0c9872680432b94010c02100470eec011c02300572b54015cae50057001c334402395ca008e56d8023804600ae01080468047008c015c021005700ac026cadb009b0cc4026c77d009b010c572402b913e00ae576802b807227fa011caed00472b94011c02300570084015c01300572b44145401395b6004e023801395aa004e28c8013806a004e009802b95b200ae24e802b805601363f3804d93c60136421804d92ee1c9a015c09100571464015c03500571434015c3bb0057010c015c171005704fc399401395b6004e023801395aa004e28c8013844e004e118801380d6004e01580138086004e1fb801381c6004a023cac7008f00445774013806a004e1dd80138abe004e56d80138002004e09f80138b82004e577801382ee004e29880138cbe004e4bc80138026011e001873e80270eec009c09100270604009c19100270804009c013008f0854023c361119d010e56a80438312010e001872680572b54015c02b00870624021c0070e4d00ae56d802b9596264a011c14f15c9008656a80218462008611a8021866e008601080238312008e011802b88922b42011c04d00470084011c18900472b94011caed0047008c015caef0057064c015cadb005700d4015c00100570124015c50f005705dc015c02b008717d401dc20d00770864100402b804200ae0c4802b95aa00ae118802b846a00ae19b802b809a00ae572802b832600ae56d802b809200ae011802b95de00ae01a802b95da00ae287802b82ee00ae6ff802b832200ae0c0802b965e00ae01d802b98be00ae472802b9b0a00ae03a802b9cfe00ae3fd802b844e00ae56c802b9b8e00ae035802b80de00ae079802b8056010e4c080439b42010e02180479dea0262021c0e3008706ec021c4810087093c021c0c3008d00ae0ea802b8eee00ae252802b91ca00ae62f802b81d200ae172802b812e00ae464802b9b2e00ae014802b80ca00ae699802b8cb600ae6c9802b8d4e00ae1ec802b9b8e00ae35e802b8daa00ae2c4802b80e600ae56c802b840a00ae11a802b844e00ae0158043802a010e77a80439a16010e04c80439b42010e31c80438fd6010e4308043899a010e03b80438f0e010e53480438d76010e6c7804394de010e02b804394c2010e35c80438dca010e0558043874a010e691804389ae010e1088a9e807708c401dc23500770cdc01dc1b1007700ec021c0f315b100ee0d8803b8b7e00ee01d80438a1e010e51180c0807709cc01a402180422b92013c061004f22b4013c5c909f10086576802181f2008601c80218046008657780218042009e01a8027809a009e28780279bfe009e56a80279b0a009e014802780ea009e73f80278ff6009e0ea80278eee009e2528027846a009e11380278056009e00280279086009e00380279dea009e05a8027840a009e03580278076009e568802798be009e073802780be009e2fa802791ca009e43a8027864a009e2df8027804e010e68580438426010e0748043808602c606c80b1906602c617280b180ca02c66cb80b19a6202c634e80b19b2602c635380b1835a02c61ec80b187ae02c61ea80b18d5a02c62c480b194de02c603980b180ae02c653080b1879a02c627d80b1803602c605880fb8b161242058c0b115dd02d657680b595aa02d601180b581f202d601080b59dea02d601c80b595de02d601a80b58a1e02d66ff80b59b0a02d601480b580ea)) (q (ReplayFast.packedGroup 6 0x16600680598352016673f80598982016623680598cae016677a80599e6e016614b80599ece016625780599b8e016635d805994de016672380599cba016673c80598c8a016602c805d851a01766d0805d8d2a017635c805d94c20176721805d932a017672c805d8c52017673a805d859a0176375805d87660176385805d877e017677c805d8d360176262805d875e017677b805d874a01761ed805d94f20176737805d90a2017619e805d8f02017667a805d894e017610d805d8d26017600e805d8dee05d202cc18900b32bbc02cc19300b32b6c02cc0b700b30fe402cc0e900b3003402cc25300b3143c02cc91300b32b8402cc1a900b311b402cc65700b3342c02ccf6700b31d1402cc78d00b3015402cc8e700b30e3c02cc31f00b30cf402cc0ab00b3218402cc13500b3214402cc6b900b3368402cc17500b30074080405795b6015e006805795c2015e0d480578eaa015e3a0805786aa015e1fb80579092015e1ce80578e1a015e3c68750809f064c027cadb009f014c027cac7009f2bbc027cad5009f06c4027c139009f037c027c24b009f2b5c027c581009f19d4027c577009f2104027c193009f2b6c027c053009f2b1c027caef009f2b54027c1b1009f04e4027cacb009f037c027c24b009f2b5c027c581009f0104027c50f009f016c027c177009f244c027c53b009f1924027ca83009f2a04027c001009f029c027c32d009f013c02bc24f00af080402bc50f00af085402bc21f00af241402bc4fd00af1234545404f95c2013e03d804f810e013e578804f95c6013e09d804f8106013e48f83de8083010456a404d800a2b5a020caed00830104026c139009b2b6c026c19301510106020804d8e7601360c9804d883e01360c2804d8e820136568804d811e0136045876e80832bb4020cadb0083014c020c00300832b64257402b88ce232a013cdff004f00e4700402184e600d2001c04100072bbc001c02b00072b6c001c02700070054001c02b00072b6c001caed00072b54001c73b00070084001c50f00072b94001c84300071f7c001c1630007000c026c2ef009b06c4026c3b9009b1c34026c3170119000e015800395b6000e57680038516000e568800395aa000e01080038a1e000e57280039086000e3ef800382c6000e21980038e76000e001804d80820136577804d809a013e1c7804f89a2013e02780578a4a049a027cad5009f1fac027c7f5009f2b5c027c005009f049c027c0e3009f1674027c0d3009f0aec027ca3f054d0136015804d95b60136010804d86620162013c02b004f2b6c013c041004f1f7c013c49f004f1e54013c381004f2b5c013c331004d0106015804182ae2b6a015cae500570084015caed005700e4228402795ca009e3ef802793c6009e576802781aa26aa010c2730069001656a8005800a0086571802195ca008601080278312009e003872680432bb4010c00500432b8c010c02700430104010cadb004300ac010cad500430084026c3ed009b1f9c026c035009b2b8c026cae5009b1464026c50d009b0eec026c399009b0584519404195ca01065768041807201060c989fe8043024c010c091004301a4010402b80562b92016caab005b007417b402b805600b6563802d95b600b6139802d83261d22015caef005700ac016c46515b500ae002802b808e2b8a013c027005700ac016c02d00832b6c020c03500831f7c020c31f00b100b6015802d83262b92015cae500572b54015c00700570014015c72715c5009e013802b95b600ae3ef802b95ca00ae002802b95c600ae015802d831200b602383ec8057009c015cad500572b94015c00500572b8c015c0030e4d009e56c8027861a009e0a78ae48043026c0cf4005800a2b92009c4cb002713540204005800a004e576801380562b6a002caed000b08c4002c235000b0cdc002c013000b0c5c002c023000b0014010c03900432b54010c081004303ac010c1a500430c8c010cad100430624010c0e30043017c010c003004323e4027401395da004e0098021809a008656d802180b6008628780218042009e1188027846a009e19b8027800a009e11380278516009e5688027804e00b6563802d9ece00b6577802d87ca00b67aa802d805a015e04980578046015e0ff80578312015e03780b68093134c024c56912c900b6124802d839a00b60da802d914613f2013c04d004f2b54013c003004f004c013c50f004f0134013cadb004f2b54013c05b004f17d4013c027005b2b64016c205005b014c016c021005b08c4016c235005b0cdc016c227005b00b4024c2bd009305c4024c3c700930ed4024c04900af170402bc86700af2a4c02bc77500af084402bc7b900af088402bc32700af012c02bc30f010901267aa80499ece0f92016c013005b143c016c04d005b2b6c016c05b005b210c016c5f5005b009c016c053005b3d54016c021005b00b4024cf6707c900b656c802d80a600b656a802d844e00b611a802d90ce00b60bf849c804f0134013cadb004f0314013c013004f2b54013c05b004f143c013c005004f17d4013c219004f0834013c027005b0624016c00301d9009e0098027809a009e56d802795aa009e02d80278a1e009e2fa8027841a009e10c8027818a009e1188027846a009e19b8027800a009e06e80278502009e1388027804e00b601680498006) (q (ReplayFast.packedGroup 6 0x136027804d95c20136030804c809f2bb4027cad5009f2b94027c007009f014c027c90d009f143c027c4170085013656a804d95ca0136003804d80560136047875480572b64015c01f00570cc4015caed00572b54015c5bf0057269c015c21900570834015cae500572bb4015c50100572b44015c039005700d4015c01f0057014c015c00100570454015c02f0057210c015c96f00572a34015c41714fd007e576801f95aa007e029801f8072007e062801f8002007e1c0801f8146007e3be801f84ea007e572801f8312007e027801f822a007e003801f8a02007e16f801f95a2007e017801f803e00ae268802b82ee00ae015804d80b2013656c804d8bea0136106804d84320136578809e80572bb4015c05300572b54015c03900570e04015c27500572b94015c1150057210c015c63300571d54015c75700570d24015c02b0099016657280598fd601663fa805995ae01660028059886a01665708059878201661bd80be803f2bb400fcad5003f00e400fc77d003f062400fc04f003f031400fc053003f0e0400fc275003f2b9400fc501003f2b4400fc02f003f001c00fc727003f39fc00fcae3003f045400fc843003f18cc00fca8d003f028c00fcd3b003f3bd400fcd85003f00a400fcf55003f009c00fcc5f003f2bbc00fc71b003f293400fca49003f2b5c00fcda1003f001400fc8e5003f0d2400fc68f003f012c00fc1d7003f1d0400fc4a5003f0aac00fc779003f1e4400fc8e9003f33d400fcd0b003f0ba400fccfd003f133400fc1b7003f010400fcd13003f29a400fca6f003f1aa400fcd33003f363c00fc6ad003f196c00fc695003f364c00fc22b003f1a8400fca61003f0f5c00fce49003f06ac00fc589003f01cc00fc15b003f39dc00fc645003f016400fcad9003f371c00fc01f00b70fe402dca6d00b70ae402dc04900b72b8402dce5500b73d9c02dc9d300b70f0402dc06d0589016632480599e6e016613a80598002016609b80598c76016610680599436016627480599ece1c1a027caed009f00e4027c7e70701010e572804395de010e0008043826e010e124804384a2010e0448043841a010e4b7804387e6010e08b80438c2e010e1958043819224aa015c04f00572bb4015c05300572b54015c03900572b94015c77d0057082c015c1890057028c015c38100571924015c0350057010c015c28700572b44015c001005700bc015c8ab00571e3c015c8c700572a34015c9ed00572934015c02b00b30cac02cc46b039d013e576804f95aa013e143804f95a2013e071804f80a6013e01c804f818a013e577804f8cba013e229804f939a013e210804f8312013e570804f80c2049a024c96b01dd010e01c80438806010e2df852a8057143c015c13700570944015c20d00572bc4015c96f00570ed4015c02b008709ec08b40419066010646480419b2e010635180418d4e01066d080419b26010631c80418cb6010667e80a0805f0f1c017c08901790026572800995da002602d800988a2002602080098a1e002656a800980b600264218009883e0026004802f80a600be09c802f807200be14b802f94e200be565802f958e00be568802f922600be393802f95de00be571802f89a200be021802f95b200be01780498212012628781fe805f2b64017cad5005f2b5c017c02f0093018c2e840438a1e010e2df8043808601262fa804981660126109817480130624004c19300132b6c004c053001304e4004ca7100132b1c004caef00130024024c0b7005f2b5c017cad5005f2b6c017c5d1005f0a34017c861005f1de43864009809e00260c9800995b600260f18009808200262878009805e0026029800995960026489800995c20026563800995de0026008800995c600260d480099506002656a800981de002673f800982ee002623680098cae002677a80099a1600265408009852e00267b38009827200260c880098302002662f8009831200266c280098052002601380099a760026002800991ca00260248009816e0026129800987f20026006800990660026074800991920026172800980ca00261f080099b2e002669980098d22002653480099b2600266c780098d4e0026350800987b200261eb80098d5a00262c4800980e6002602b80098692002615f800980b200263a88009917a002645b800984b200261ce800984ba002602e80098c9200263a28009918e002602a800991ce0026004806991d201a6055806982ea01a61ea806982a201a600e806994de01a61fe806989f601a66e3806993da01a61e680699b42040202ecad500bb000402ec75700bb1e6402ec79d00bb221c02ec2b300bb2bcc02ec2af00bb2bc402ec1eb00bb0cb41bc4059804e01666c280598082016669d8059809e01660c9805995b601660f180599a16016662f8059831201660298059958e0166577805995960166008805995c601662c08059816e0166472805984a601664198059919201666cb8059805201661fc805981d20166172805980ca016669980598d2201666c980598d4e01661ec80598d5a0166024805987c2016653480599b1e0166350805987ae01662c4805980e601662878059805e016648980599ca60166570805995aa0166002805982720166540805995060166077805980ae01661a480599182016672580599cc201660708059857e) (ReplayFast.packedGroup 6 0x394c023cdc7008f3d54023cf67008f2b1c023c657008f1c1c023c3e5008f3bd4023c887008f224c023c3e7008f15c4023c257008f015c023c10d008f06c4023cc5f007500f614c803d801e00f6004803d958e00f65bc803d95da00f6287803d804200f60bb803d851600f626d803d95a200f6384803d802e00f600e803d803600f6000803d807a011e023804b8bda012e2f4804b8ae2012e25e804b8962012e154804b878e012e2c88228808f0024023c03d008f003c023cac7008f1f24023c531007f003c01fcb79007f2bb401fc50f007f008401fc177007f0a2c01fc4db007f2b4401fc709007f005c01fcad5007f001c01fc001007f08040a1403d95b200f6007803d95da00f6287803d804200f6421803d801600f6443803d911e00f656a803d95ae00f63f5803d807a00fe12b803f851a00fe065803f86a200fe247803f952e195201ecaed007b143c309400b801600f6007803d808e2b92005c28b00172b44005c7df00170084005caed0017143c005c5f50017003c005c88f00172b54005cae300170c64005c34700172bb4005c009001712bc005cad90017112c005cf5500173d9c005cac70017195c005c70700172b94005caef001711b4005cdc700172de4005c3e50017143c005c0210017210c005c31b00170144005cef5001739fc005c887001700f4005cae10017394c005c8c10017002c01fc1b1007f317c01fc03b007f125c01fc3e704ad00ee007803b912600ee6ff803b9b0a00ee014803b8fbe00ee69d803b87f200ee3bb803b894a00ee074803b85ca00ee04b803b919200ee6cb803b8d7e00ee356803b8f7a00ee5bc803b958e00ee577803b95ae00ee6d0803b802a00ee032803b8d4600ee685803b9a6600ee348803b8d7a00ee0de803b9b2600ee2c4803b99ea00ee679803b850600ee725803b83e200ee05d803b9cc200ee69280c680172b94005c00f00172b1c005caef001711b4005c4af0017371c005cad90017143c005c0210017210c005cef5001700ec005403d801e00f65bc803d8a1e00f6010803d95ca00f60bb803d95aa00f6003803d800200f61e0803d921e00f6488803d806e00f639f803d8a6200f610a82008017003c005c88f00170d54005c23b00172b54005c04b00172b1c005caef00171f6c005c7e50017224c005cdff00171f7c005cd8500170f2c005c00b007b0054685403b801e00ee257803b95b200ee563803b95de00ee5bc803b8a1e00ee010803b95ca00ee421803b910e00ee56a803b8fd600ee52a803b849600ee1de803b94ea00ee309803b8ef200ee3c6803b84da00ee4778844806f1354483403587ca00d669d803598be00d656b803591ca00d63478035894a00d602080359b8e00d635e80358b1200d66d08035906600d656c803587f200d6074803585ca00d603280359a6600d634880359b2600d634f80358d7600d6537803582b600d67268035805200d635480358d5a00d6039803581b600d60058035894e00d6488803589aa253a015ca6113bd003e00789aa803f03fc0be400f95da003e01c800f807e003e576800f95aa003e01a800f95ca003e062800f801e007e0b7801f80a6007e015801f95de007e18e801f803e00de4428037831200de433803795b200de437803795ae00de0028037800200de280803793b600de5688037951a00de3198037956600de1a480378a1e00de1b380378e8200de2fa8037946200de2038037918e00de1068037843200de5718037811200de4fe8037947600de4d28037883a00de3ee8037822e00de5708037815e02fa007c035001f3bd4007cae5001f007c007c189001f2bb4007c02b001f2bbc007c867001f2b64007c875001f0314007c86f001f2b5c007c8e5001f0014007cdc9001f1c6c007cad5001f014c007cf55001f3614007c027001f317c007cf37001f0454007c501001f001c007c021001f0b7c007c843001f2b44007ca8d001f18cc007cab3001f2ad4007c349001f3cbc007cee7001f0d9c007c755001f3d9c007c9a5001f34ec007c5f5001f1c1c007c05f001f003c01bc2cb006f342c01bcae1006f25ac01bc435006f12b401bc1c9006f136c17b403595da00d600f8035805600d6577803590de00d656b8035800a00d656a803580a600d601c8035806a00de01d8037869200de287803680772bb401dc741007700e401dc05300770fb401dc0350077045401dc78f00771d7401dc2df007718cc01e402b803e00ae01d802b831200ae015804d90c2013656b804d800a0136576804d95ca013656a804d80a60136062804d800e0136280804d89a20136568804d80f20136542804d8c6601361a4804d80b21d5201dc02b00772bb401dcae5007700e401dc0350077007c01dc86100772b5c01dc00500772bb401dcad50077014c01dc0390077045401dc84300770b7c01dc63300770d2401dc755007719ec01dc239017100ae572802b95b200ae015803b95da00ee01c803b831200ee09f803b806a00ee000803b8a0200ee4c9803b95a200ee08a803b8bea00ee0bb803a80572bb4015cae50057007c015cad50057014c015c0c5005700ac026c755009b0a1c026cad1009b001c026c4d1009b0134027cab7009f01e4546404d95b20136576804d95aa0136015804d8eae0136324804d8eaa0136143804d95a2013601c804d806a013639d804d8b7e)))) (q (q (ReplayFast.packedGroup 6 0x1ae4018c3c113d1003600e800d80160036007800d871e0036430800d95ae0036002800d95aa00360c4800d87ce003600b800d80460036004800d95da0036008800d95c6003603f800d869200367aa800d9ece00361f2800d8cae0036383800d80420036287800d9086003618f800d80ce003662f800d802a00366d0800d806600366ff800d832200360c0800d8a0200360068031882e00c65448031895e00c64b1803180620292006c00f001b2b54006c023001b1d14006c189001b005c006c01d001b002c006c38f001b2184006cad7001b0024006cf55001b3d9c006c3e5001b195c006c707001b0054006cd0b001b0c7c006c3e7001b2bb4006c067001b317c006c011001b39fc006cae3001b143c006c003001b3684006c033001b003401ac33d006b37fc01ac191006b060401ac501006b3bd401ac013006b361401ac021006b04d401ac0d1006b00d401bc0a5006f06a4018c5311551008e0078aca803b003c00ec01d00472bbc563401d95b20076576801d8a1e122a00dc0210c4d005e00580178592005e01c8aec8027003c009cae5002711b4009caef158d002e572800b8012002e576800b8a1e002e00d800b95de002e005801395b2122a005c00f00173bd4005cb790017006c005cf6700173d54005c3e500172bbc005c46d0017005c005c3b100171294005cad50017001c005caed0017143c005c00b00270a2c009cad10027224c009cdff00271f7c009cd3b0027223c009cd85002700a4009c02100270fe4009c03100270b94009c09700272324009cd9700270074009c0f500270f04009c90f00272444009c429002734c4009c0370027147c009c65f00271354009c0130047342c011c0ab0047196c011c1e70047371c011c04100471ae4011cd930047129c011c6bf00471af4011ca61004706b4011c69300471ab4011c58900471aec011c3a5004701cc011ca6f0047056c011ce4900472a74011c69b00470ebc011cda10047367c011c96d004713ec011cc5f0047008c01dc09d02490076576801d8a1e0076010801d85160076568801d8fbe00762fa801d801e007656a801d80360076577801d96f20076008801d95c60076570801d80920076729801d9b0a00763ef801d9a76007600b801d87620076252801d87f20076018801d85ca007604b801d919200766cb801d9cfe007677a801d9ece00767aa801d87ca0076236801d95da0076287801d85160076568801d912600766ff801d911e0076010801d803a00ee11a803b846200ee002803b8ff600ee037803b95ae00ee6cf803b8c7200ee27b803b894e00ee699803b823a00ee685803b8376092200ec00f003b2b5400ec01b003b2bbc00ec011003b2b8c00ecae1003b012400ece7f003b2bb400ec50f003b008400ec843003b11b400ec017003b002c00ec88f003b0d4400ec051003b007401dcd0b007700ec01ecdc7091500ee570803b918200ee119803b801e00ee5bc803b804a00ee62f803b95aa00ee024803b9ca600ee1fc803b9dea00ee32b803b9ece00ee7aa803b8e0e00ee1f2803b95de00ee449803b9bfe00ee3ef803b9a7600ee443803b9b0a00ee01d803d80fa00f651e8256804b042456a401d802a003a00dc00f158d005e0078017802e006e5778ac6802f2bb400bc50f002f122c00bc299002f003c00bcb79002f2bb400bc50f002f008400bc009002f210c00bcac7002f05dc00bc46d002f0a2c00bc4db002f2b4400bc709002f005c00dc01d0037006c012cad5004b001c012c00b004b221c012c88f004b0004012cad9004b00f4012c403004b16f4012c1c3004b009401fc045007f001401fc03f008f274c023c563008f157c023cae1008f0eec023c435008f2b8c023ce7f008f03bc023c351008f0aec023c2a5008f050c023c59d008f0804023c32d008f011c025c80f0097058439e403f804a00fe298803e808b0a2c022c4db008b003c022c887008b00f4022c403008b070c022cad9008b2b54022caed008b143c022cad1008b1f7c022c021008b2b5c022c7eb008b293c022c8f5008b0114025c527009702ec2fa404595b20116007804595aa011656b804586120116102804596f2011657680458a1e01160108045908601163ed80458fca0116443804593a601162af804595c201161dd8045886a01165718045809201162478045932e01161ce80458f021d42012c28b004b136c012c00f004b221c012c03d004b100c012c1c3004b2bb4012c5bd004b2b64012c299004b2de4012c50f004b0084012c009004b210c012c177004b11b4012c709004b006c012cad5004b001c012cad1004b1f6c012c7e5004b223c012c46b004b17e4012c461004b17b4012c5ff004b274c012c55f004b0ae4012cae1004b0eec012c3c7004b1214012cae3004b39fc012ca9f004b1674012c025008b2b5c022c7eb008b0c24022c48f008b2954022c623008b0e74022c963008b098c4964025801e0096010802596f2009657680258a1e00962af8025883a00964e9802595c2009615c802595b200960058025851600965688025911e009656a8025800a00961a88025886a009602380258e7a00960228025804a012e122804b8ca6049a023caed008f003c023c021008f2de4023c9d3008f2b84023c2b9008f223c023c00b008f2b64023cad5008f0014023c351008f2304023c8e5008f) (ReplayFast.packedGroup 4 0x460d4801198be004609380118b12004607480118ede0046039801185ca004603280118e8a004669980118d22004602a801191ce00466c980118256004603b80118156004654f80118d76004635c8011856a0046537802a801b0074006c005001b2b54006c007001b2bb4006c4d1001b143c006c021001b210c006c107001b2574006c727001b2b8c006c3e7001b1404006cad1001b00942bc40058312001600b80058cae00160058005801e001618f800587ce001656a8005804600160038005803a00160108005806600161c780059bfe0016430800595ae0016002800d80120036472800d9eaa0036576800d80220036001800d80ce003600a800d8a1e00367b3800d95c6003673f800d9a76003662f800d90860036383800d87ca003603f800d86220036175800d86920036016800d8eae0036006803181ae00c6072803180e200c610e803192c62052016c01d005b2184016cda1005b3614016c029005b0fe4016c777005b1294016c023005b342c016c041005b1aa4016c6ad005b20cc016c0e9005b0b94016cad7005b0194016cd33005b1a44016cd93005b1a7c016c3d7005b1624016c073005b131c016ca6f005b0f9c016c501005b3bd4016c013005b0084016c84b005b211c016cdc7005b3494016c02d006302ac018c4bd0063)) (q (ReplayFast.packedGroup 3 0x6c004c41700130834004c2f900130bb4004c307001325bc004c01f15e1000e0118003800a000e00780038042000e1f380038a02000e5688003803a000e017800395aa000e003800387f2000e3bb8003894a000e77a80038026000e00580039b0a000e014800391ca000e5768003804e000e01c80038e4e000e287800389a2000e19e80039ece000e57180039cfe000e0bb80038012000e7aa8003815a000e001800d802a0036421800d87ca003669d800d9a160036419800d80820036464800d9b2e00361ec800d8d5a003600680118ae200460788011895e00464ae8011813e00466e3801195c2004601280118d7a) (q (ReplayFast.packedGroup 2 0xf9c000c01d0003000c000cad70003092c000c8610003002c000c03900031c34000c20b0003008c000c0210003143c000c17700032b54000c01900030a34000c74500031924000c8ed00031fac000c00500031404000cad1000300bc000c00700030004004c0ad00132034004c9ed001304dc004c0430013) (ReplayFast.packedGroup 1 0x2b94000c00300030004228400384e6000e56d800195ca000600780018002000e5778ac6800312cc000caed0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1200000100000000110002000000000100020000100000001110200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1200000100000000110002000000000100020000100000001110200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1200000100000000110002000000000100020000100000001110200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 52, 56, 60, 92, 113, 128, 169, 184, 188, 224, 249, 252] 0x1200000100000000110002000000000100020000100000001110200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
