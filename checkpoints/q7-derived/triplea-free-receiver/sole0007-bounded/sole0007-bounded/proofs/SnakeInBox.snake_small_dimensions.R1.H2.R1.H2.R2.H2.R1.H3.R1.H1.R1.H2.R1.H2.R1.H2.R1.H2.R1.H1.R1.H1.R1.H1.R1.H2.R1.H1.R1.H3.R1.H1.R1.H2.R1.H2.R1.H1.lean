import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x60040)) (.fork (leaf 0x1161a7) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11d633270))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc3d802fe)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3c841) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1e23b4588ad)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f19b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xdc5b1360)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1c237c6785f)) (.fork (leaf 0x1021f43a85d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762ac5188b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2644b887) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd1d9c336)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b4758e3)) (.fork (leaf 0x19222443885) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb8d6a2d2)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a29451885) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xe75c7250)) (leaf 0x1e2384688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 31 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 2 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ba3546689d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1a22c44888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23c4748e5)) (.fork (leaf 0x18a29444885) (leaf 0x1338b6))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11a804)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10ea1b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xe0dba372)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1b634c2d853)) (.fork (leaf 0x1622b45282d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x124818)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x113189) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11d80a)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15229c51887) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0xeddd4254)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7c078)) (.fork (leaf 0x1d22a452829) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1e23bc768e9)) (.fork (leaf 0x11218d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc7d8830e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x12621441803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212423809) (leaf 0x119882)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xdedb636a)) (leaf 0x19e32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1181df)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x18220420831) (leaf 0xa213424845)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x114197) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd45a1246)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15226448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbb56f2dc)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xeadce252)) (leaf 0x1e238468891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 13 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1fa2043e87b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x6a0940a805)) (.fork (leaf 0x15a2ac5188b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xced96242)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23a4648a9)) (.fork (leaf 0x12e23c44887) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb65652c8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1c629c51883) (leaf 0x142854))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xe45c124e)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x104e02262))) (.fork (.fork (leaf 0xca13422805) (leaf 0x19231444885)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1161f7)) (.fork (leaf 0x1b62744d81b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12581a)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15626c4788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc157b2f4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x15229c43827) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xf0dda256)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 1 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x6604c)) (.fork (leaf 0x15229c44829) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1e23bc5786f)) (.fork (leaf 0x15a2344280d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc5d84306)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x10e21441803) (leaf 0x108609264))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1e23a4688c9)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1ba2744681d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12681c)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x15229c14827)) (.fork (leaf 0x1121ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x16e2644b817) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xd2d9e33a)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19224444885) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11c808)) (leaf 0x1111b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x15a2a452885) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xe8dca252)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 6 2 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 3 0 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 2 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3744e85d)) (.fork (leaf 0x10817b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x9211404805)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a62cc4b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xccd92242)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d2394648a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb45612c0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf21d434865)) (.fork (leaf 0x15a2944682d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a26c4981b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd85a9248)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15623c4688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbf57723a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15e2a453827) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x12b8a6)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 1 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23bc688b1)) (.fork (leaf 0x12223c46889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc958b240)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14a22442883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd216428849) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e27c4d88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb836e)) (leaf 0x3a06c0d019231044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1fe2043f87b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd55a3344)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19226444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbc5712e0)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x15a29442825) (leaf 0x1468dc))) (.fork (.fork (leaf 0x105177) (leaf 0xec5d1254)) (leaf 0x1131d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 10 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 17 2 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1ec3685d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13225c49817) (leaf 0x127e48276))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xd0599244)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x14e23c43883) (leaf 0x134838))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xb7567236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xe5dc4250)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1da394718a5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xdb5af35c)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15a2744688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc257d23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc53827) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xf1ddc256)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 2 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 12 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 18 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f636c6989b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf35df258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc3)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3c47786f)) (.fork (leaf 0x15a27446885) (leaf 0x11de34466))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0xc4581300)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12621c42883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdcdb2362)) (leaf 0x3883906a0cc19031461044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1fa2043e86d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225c43817) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd259d338)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19226444887) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb9d6c2d6)) (leaf 0x3643c85d0b416628849032))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16a29451885) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x129822)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 12 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 2 6 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fa3746689d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10a20c02803)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1a626c4b893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x121812)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18a23442805) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xb3d60234)) (leaf 0x1e22c454891))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x110a1f)) (.fork (leaf 0x1c629c528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12789e)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d639471863)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2c45682d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xd7da8248)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x11e23445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xbe57523a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0xeedd63aa)) (leaf 0x1b634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 66 [70, 98, 2] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 1 1 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 4 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7f07e)) (.fork (leaf 0x1d22c454829) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x11718d) (leaf 0x139842))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x120810)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd214424845) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c)) (leaf 0x1d2324638c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x19231c24847)) (.fork (leaf 0x15a2ac5288d) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd4da2246)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1922a44c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbbd702de)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x12a824)) (leaf 0x3a03c0688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1c237c6d85f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd212414809)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13225c49887) (leaf 0x13b846))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x122814)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a454869)) (.fork (leaf 0x18e23c44887) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11b806)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1288a0)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x105603404))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x19a31446885)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x17626c4988b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd219424829) (leaf 0xdadae24a)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1e23bc758af)) (.fork (leaf 0x1962ac4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x42004)) (.fork (leaf 0x15e29c51827) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0xf15db256)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 12 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [81, 87, 19] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x73)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x114a27)) (.fork (leaf 0x15a2744680d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xc6d8630a)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de39c718c7)) (.fork (leaf 0x11621441803) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xb212423845) (leaf 0x1e23b4688cd)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xde5b524c)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1141df)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b4558a5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1141f5)) (.fork (leaf 0x16e25c49887) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xd219431825) (leaf 0x123896)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19226444885) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbad6e238)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x15a2a452825) (leaf 0x14585a))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0xe9dcc252)) (leaf 0x1e234464891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 6 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 13 2 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 3 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1151dd)) (.fork (leaf 0x1021f43d86d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3a05406805)) (.fork (leaf 0x15e2b45582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1a62cc4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xcdd94242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23c4748a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb55632c4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xe35bf24e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d638c51863)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x131832))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1da2b44682d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x10d1f7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd95ab248)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13623c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc057923a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf21dc34859) (leaf 0xf05d9256)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 1 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 4 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3846e85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1a22444788d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xca58d240)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18a23444885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19216424809) (leaf 0xb2d5e2ba)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1fe2043f83f) (leaf 0x130830))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd65a5246)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10e189) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbd5732e4)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x10c177) (leaf 0xecdd23a2)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(bitC h 58 0 5 (by decide)),(prev h 17 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a2ac4582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128649490))) (.fork (.fork (leaf 0x10115f) (leaf 0xd159b244)) (leaf 0x1fe3045f89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1161e9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb8569236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xe65c5250)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1ea394718a5)) (.fork (leaf 0x1021fc3e879) (leaf 0x106605408))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1622b4548a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x105169) (leaf 0xdbdb035e)) (leaf 0x1ca35462885)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a24446885) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1f22043c869) (leaf 0xf25dd256)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 18 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1be36c6989b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x43)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3c4778af)) (.fork (leaf 0x19a2b44888d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc458123c)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1021f43c841) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xdcdb224a)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1fa2043e875) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1a624c29813)) (.fork (leaf 0x1762ac5182b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2644b887) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xd259d244)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15226444887) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb956b2d4)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a29451825) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xe7dc8250)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 12 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 9 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 2 5 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2a04c02803)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x340580a012223044010) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xcbd90240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18a22442805) (leaf 0x10be10266))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11a884)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10f1fb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x12781e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3783f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1ca38c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e2744d893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xd75a7248)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x117189) (leaf 0x11662526c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x15229c51827) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0xee5d5254)) (leaf 0x1ae34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 66 [68, 98, 2] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 11 2 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 3 1 5 (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e07c)) (.fork (leaf 0x1622a444829) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e23bc768d1)) (.fork (leaf 0x11518d) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc8589310)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14621441803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb214424845) (leaf 0xb0559232)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdf5b724c)) (leaf 0x19231c43847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18220420821) (leaf 0xda19426845)) (.fork (leaf 0x1622b45582d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x115197) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd45a1340)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19226448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213424811) (leaf 0xbbd70238)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x16a2b452885) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xeb5cf252)) (leaf 0x1e238468851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(inc h 0 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 10 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11e21c07807)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x13e2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xcf597242)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23a464869)) (.fork (leaf 0x14e23c44887) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb6d662ca)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x128820)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d2394718c5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x15a29446885)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1181f7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12589a)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19626c4788b) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2a453827) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xf0dda3b2)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 1 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 18 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c23746d89d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x78070)) (.fork (leaf 0x1622a452829) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xc6585308)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14622c42883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1c2374688cd)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12689c)) (leaf 0x1131c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1101df)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1161ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1ae2644b817) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x123816)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15226444885) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11c888)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xe95cb252)) (leaf 0x1e2384688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 6 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11221404805)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1a626c49883) (leaf 0x124e42482))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xcd593242)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3105209411021441004) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb4d622c2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c629451883) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1021f43c875)) (.fork (leaf 0x1da2b45282d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1762744d88b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd8daa248)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b45686d)) (.fork (leaf 0x19623c4688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xbfd7823a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2a453887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0xefdd8256)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 1 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 4 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 18 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1622444788d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc9d8c240)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18a23442883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb255d2b8)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231844048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fe2043f85f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1da2b45588d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd5da4346)) (leaf 0x1171bf)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3103205409011221842008) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xbcd722e2)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1ca2d452885) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x106a0b) (leaf 0xecdd2254)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x12223c0880f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xd0d9a244)) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1131e9)) (.fork (leaf 0x14e25c47887) (leaf 0x10f617268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xb7d68236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x143856))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0xe5dc4386)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea394718c5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23d474879)) (.fork (leaf 0x17626c4581b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xdbdb024a)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x54028)) (.fork (leaf 0x16e29c43827) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0xf1ddc3b6)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 15 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 18 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x64048)) (.fork (leaf 0x1d22a453889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1e23bc6786f)) (.fork (leaf 0x19a2b446885) (leaf 0x11e635270))) (.fork (.fork (leaf 0x105159) (leaf 0xc4d82302)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d239c718c7)) (.fork (leaf 0x14621c42883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fe3ec5f8bb)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ba2744d81d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xdd5b3364)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c628c31823)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xd2d9e244)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13224444885) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba56d2d8)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1298a2)) (leaf 0x1e2384688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 9 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 2 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x102a03) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5209404805)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1a625c49883) (leaf 0x124641274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121892)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3105209411822042804) (leaf 0x10c611420))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xb4561234)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe1dbc24e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ca38c51863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2b45288d) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1762744d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xd7da834e)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13623c4688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xbed7623a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x12b826)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 14 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 4 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d22a444829) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23bc748b1)) (.fork (leaf 0x13e23c4580f) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x120890)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23c4748e7)) (.fork (leaf 0x11a22442883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf21a42c849)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd4da2342)) (leaf 0x37c3f8600bf1742b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbc571238)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1ca2b452885) (leaf 0x14685c))) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12a8a4)) (leaf 0x1121d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 10 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1fa1f43d875) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3e47a875)) (.fork (leaf 0x16e2644b893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x122894)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23a4648a9)) (.fork (leaf 0x12e23c43883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11b886)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xe55c3250)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x107145) (leaf 0x1d232454889)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23dc7a879)) (.fork (leaf 0x17626c4981b) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xdb5af24a)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15a23445885) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc1d7c23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4c018)) (.fork (leaf 0x16e29c51827) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0xf15db3b4)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 2 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(prev h 18 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf3)) (.fork (leaf 0x15229444829) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1161ef)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc758730c)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1de39c718a7)) (.fork (leaf 0x14624c42883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb214424847) (leaf 0x119802)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xdedb624c)) (leaf 0x1181c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x116a2b)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1021fc2083f)) (.fork (leaf 0x1622b45588d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1161f5)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xd3da0246)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13222442809) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xbb56f238)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x16a2a452885) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xea5cd252)) (leaf 0x1e234464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 3 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021f43d85d) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x9a11406805)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a62cc49883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xce595242)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23c474869)) (.fork (leaf 0x11e22443883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xb5d642c6)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xe3dc024e)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1318b2))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x15229444885)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x112a23)) (.fork (leaf 0x1762744d81b) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc0d7a2f2)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2a453827) (leaf 0x148860))) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0xf05d93b0)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 1 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(prev h 18 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1a224447889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d239c648a9)) (.fork (leaf 0x11a22442805) (leaf 0x133836))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xb355f2bc)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b45288d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xd65a5348)) (leaf 0x1822fc58841)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x110189) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xbdd742e6)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xed5d3254)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 66 [68, 70, 2] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1021f43a86d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d62b45582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1f23d45a875)) (.fork (leaf 0x13e2644b817) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xd1d9c244)) (leaf 0x1fe3045f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13222443885) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb85692d0)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xe6dc6250)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021fc3e841) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1de2c45788f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xdc5b124a)) (leaf 0x1aa31442845)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15a24446885) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc3d8023c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x5d03a)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14a864))) (.fork (.fork (leaf 0x1f22043c859) (leaf 0xf25dd3b8)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 2 3 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(prev h 18 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e2c1a9cb3706a72cfc1a9cb5b06a70d3c1a9cb8306a32dc41a8ca4516e50d3e5b08b6c80470d34011c02316890d361a6834f86962cba1a6c34d069f0d1c58f434d86920d361a68b0e802b0d1400a4349868a0d261a48afc868b0d141a7c2ff15d10d161a2834f86860d3e1a0834f95aa0d3e55d834f954e2a8a00ac015069f0d241a7c34d069f008c1a7c34b069f0d1c1a7cb87069f2d841a7cb6d069f2bf41a7cb0f069f2c7c1a7cb2f069f2d141a7cb5b069f2cdc59f402380460d3e1a58b308047008c1a7c3471641008e1a6802380462c421a6c349069b0d34580434986920d3e17f8aea86930d141a4c34915b10d161a18345868a2af21a1cab506870bf455b4015802a0d0e5b08b6e802b00541a1c34d0687008c1a1c34b06870d1c1a1c2ff06872d741a1cb5f06872d341a1c343069f2bac1a7cb01069f2c441a7cb21069f2cc41a7cb3716850d0e1a48343868a0d0e56b834395b20d0e5658343957a0d0e0a38ab6802b0d0c00ac34b002b0d1c00ac023002b0d3400ac2ff002b0d2400ac345002b0d0400acb47002b2d2400acb35002b2cc400acb21002b2c4400acaff002b2c0400acaf3002b2bac00acad7002b2b6400acac9002b2afc00ac015069f2a84553434d85fe0d361a68aec85ff2b8417fc2ff15c50d0e1a5834386862cca1a5cb250697000c5934343868e0d0e1a18b22868f2c541a3c309162d0d0e011834386862c4a011c35100470d34011cb0300472c14011caf300472bb4011cae10047008c571434386860d1e1a88b0686870d1c1a1c34315e10d1e1a58347868e2b7a1a5c34f06970d2c563434f86a60d3e1a78ab286a73a0c1a9ce81153d0d461a18351869a2bba1a1c34706870d0c56e434786960d1e1a38ac486970d3c1a5c34b15610d3e740834f9cfe2a721a6c343069b0d2456d4343868e0d0e1a18ac2868f0d2c1a3c347155d0d2e73f834b9cfa2a6a1a4c34306930d145604343868e0d0e1a18aac868f39f41a3ce7b15310d161a1834586822aaa1a1ce7b068739e454b43419cf20d0673b8a94867f38ec19fca0d1c6d002e0058d20865b002c68f431b8016347218cc00b1a350c5e68c800b94063452004c0090017299c005431580120c56532800a800f0024003ca6300150016002800794c2001a189c0050627297c0034311800a0c4652e8006861f0024187ca470015000e00280039486001a000c00100072904001430d80020c3651f800286170004185ca3d00050c2600083099476000a17fc00105ff28dc00142fd80020bf6519800285f7283c17dca0514410be650682f99406287a17bca0505ef283c50e42f594060bd65068a1a85e7233400542f19196002a177c8c900150bae462800a85d3230c00542e79126002a172c88f00150b8e445800a85c3222400542df910a002a16ec88300150b6e43f800a85b321f400542d790ee002a169c87500150b3e439800a859b21c400542bf80160afe4368008857b002c15ec86b00110aee00582bb90d20022158c00b0563219c00442ad80160ab64328008853b002c14ec86300110a6e40280068533200c00342979002001a149c7fd000d0a463fc8006851f1fdc003428d8fe6001a140c7f1000d09fe3f7800684f31fa40034277800e09de3f2800484eb001c13ac7e30009099e00382678fc20012125c00704971f7c002423f800e08fe3ee80048463001c118c7db000908be3dc800284531edc00142278f66000a110c7b1000508763d7800284231eb4001420d8d16000a104c6890005081e343800284031a1400141fb8d06000a0f9c681000507be33e800283db16d400541e98b66002a0f3c5af001507862d6800a83b716ac00541cd8b52002a0dec5a7001506de2d2800a836b168400141b38b3e000a0d8c59d000506ae2cd80028353166400141998b2e000a0cbc52f000d06562968006831314ac00341878a52001a0c2c525000d060e29080028303147c001417f8a3a000a0bec519000505ee278800282d713ac001416989d2000a0b3c4e70005052e25d8002829312cc00141478962000a0a1c391001105061c78008827f0e34004413b8716002209bc387001104d61c2800882670e0c004412b86ce0022094c365001104861b1800882370d84004411786be0022087c35d001104161ad800881e30d6400440ef86ae0022076c353001103ae1a8800881d30d3400440e78012039e1a4800a81cb0024072c3470015038e00480e38686002a070c00901c30d0400540df8012037e19f800a81bb0c6c00240cf862e0012066c3150009032e188800481930c2c00240c786120012060c2fd000902de17d8004816b0be400240b385ee0012056c2f5000902ae179800481530bc4002409585de0012049c2e90009022e173800481130014044c2e1000d0216002808585ba001a040c00501030b6c003407f800a01fe16c800680df0b3c000406d830a0002035c183000101a60be800080cf05ec000406581da0022031c0eb00110186074800880bf039c004405d81c6002202dc0e10011016606f8008809b03740044049819a0002023c0cb0001011606480008087031c000404180da001201fc06b000900ee03480048067018c002403180c20012015c05f000900a602d8000804f0164000402580860002011c0410001004e0158000802300a4000400f804e0002006c0250001) (ReplayFast.packedGroup 6 0x175e2018a108ba7171c33745cf8d52173e35785c9842e27fa2e2c0530b8b01442e2c53314110cc619885c58656171642a85c18f8e28222dbc10b13e916d634d87688b67098c16045b1942a16c611585b1878212222d7ca110b5f22ac4be45ad817627e2178ca0905e3235c178c2f10f5516ae4fe85ab8d5216ae3a386fa8b5308ac2d4c21f0b5308b42d4ca150b5327fc2d4c98f13dd169e50588e685ab0b54492429f853e281a2d2c9f90b4b16442d2ca790b25168624182548b3f23e42cfc8f105f5167642a859d90ae167640a859d90720bda2cdc5650b3715ac50c44b58bbe12d22ccc4f90b33140450c45978a16165e477866e8b2b28042cac69b0ec1161e34c8a0a8af711fc2bac22304ad154e47f855391ee0bea2a2c9fd0a8b27fc2a2c6a90a8b12dc2a1c6370e4514f635489fe829f053c4fd453391d214ce34d866e896f27f425bc4b70df514be508852f926a25f20f8c1f113f9140e45685038a0627ea1bdc37b142114b64fd852d8bca14b634786208a5727d4295ca2f0a57006c4fa45218a4236fa28fc51f1c1514a62908dc08a4f14846e145258a3e3832290cdbb0a430c4c6de451f9c0e147e18a8e08898f18dc263451d845614764fe851d84561476111851d846614764ff851d8d521be227ac4f51ba1146e27a8dd28a3313d46ea45179422145e4be8517926a145e49b81ca8a2311fc288c37d14290d5600383548a1b1c844ff41f983f227f2284c3110a130eac17642e98cde0ba633c82e985d2131a283c3ad03950a9e1538a0682a305444fd409f8ade027e04f89fe8a0b1d8450042a5854a281a151c2a3140d140e4568503915e054227fc46909ff25f427fc2df09ff228417d4475942a11d604a8475815611d2097c5ef025f04bc4fe44fd800e13f61ce835489f7202427dc81305ed13de0cd81d489eb373427ac0051b9d13ce0ad89fe89e30dc41aa44ef8456097209bc471026f04dc23a437986f213be45a89fa89db260c50844eb902e13ae47789b889d320f417b44e793f6139e07a84e7823205520c7c18f09cf1a8c4fd44e5942a13964f784e593da139610084e5845e2862267c28f099f151c267c28d099f27f4267c22b099b27b450a44c78c5e0bea25ec223097b087c25ec4c70979132e08d82f88993228450544c7942a131e49a84c793fa131e4aa84c79416131e4508988897b089425ec21f097b088c25e44c1924a282a25ec9fd097b285425ec4bd09831304263c2fb098f24d4263c955098f2624263c8971415130650a84c1926a13064fe84c192aa130635584c18df613060db86d2897f23e450544bd942a12f64fe84bd92aa12f64c584bd93de12f64788a0a89770a3417b44b990620bda25bc487096b17b417d44b3931a27b2258c21f13f912be10f84af846e0e2a256c631095b18ec17d44ab906212ae405885a87a7257c1e9c95707a727f41e9c3d3142912a650584a9916612a63e58922894f135430c44a58a162822251c5d5094716fc17d44a1926a26fa24fc3ad093f0ecc4df449d8b9612762dd82fa8827104c24ec99d1429126e0ac849b82b60be224cc9f90933207424cc817093302fc24cc0571411125e4fb84978a6e156a23bc4771429124e18a82f88923282c248c8f9091f225c495448d8c6612362df8676807b27dc01ec03d0aa9122e4fb848b92ae122e4aa848b93fa122e0fa848b810e156a244c4751429121e4fe84878bbe121e35586fa890b1f2c242c365090b0c04503446f93fa11be09281f688db1d84500446b8ec22802234c98314210aa61548a0688cf39d474240018002366a232c0011b31118e0008d9688bb00046ca434f869e316a22dc34f18b111661a78c5688af0d3c62a4453869e314a228c34f18a1005600a8be486af0d5c5e8444f86ae2f3a226c3571799112e1ab8bca88930d5c5e4435386a62eba21cc353175910be1a98baa885b0d4c5d4442986a62e9a011c023173910960118b9a869b0d345c0441f869a2dfa1a4c34916ad106e1a48b5487f72cdc59d43ed966e2ce21a5c34b16550fa61a58b28868f0d1c58d43e3868e2c621a2c34516150d661ac8af887bb0d6457b42ff85fe2b9a1ebc2ff15c90d0e1a18aba87ab0d0c55c434186822a9a1e6ce7715250f16507899e876b283c4b543a7941e252a1d0ca050f050e465028780871f283c361438d941a0f5a1c5c7671401008601089f487130f044fe43878d520e1e35a838583ee27f21c1c21f03ed05560aa89fa870301dc4fa437f94220dfe49a897c86fb28441bdc95512fd0da612b8a0086cf178c1b3c5f305f50d9650383658f8e0d963e9836594120d96131829e86c7206c4dc436194160d863e3836191d2248a1afc00706bf0e641afc3b706a90d7649a835d926e07421adc98f137500066c880018002364a1a7cc4d069f0c346274023869a008e5c2802380460d3a1a6c349069b0d341ad4023869a008e0118b5a86932cdc1a4c34916790d361a4834d869a2d021adcb5906b72d845b5434986920d6e1a58b2c86930d241adc34716390d261a2834986922c321a2c359068b0d1457d435995e60d6657a805380a60d6628689f880a7014c4fa401586ae005600a8bd286af2f141abc30f178d005600a8357976a2f0a00ac353002b00545d8435397460d4e1858ba4802b00541a9c34d06a7008c1a9cb9f06a72e841a9cb8906a7)) (q (ReplayFast.packedGroup 6 0x1e7e3cf8db4865f0cbc6ed47998f32380a3cac7951c251e4e3c98e1a90ef1d3463348758e9a31a2439ccb9198121c665c8cc290df32e4662486d99c233a2435cce119d521a66708cec90cf089467c4865844a33ea431c79f1b6d21763cf8db890a30cbc6ee4841865e377a41ec7991c0920ee3ca8e14906f1e4c70e48338e9a31aa417c22519f91e363c68e5c8047008c5f147858f0a390a3b3c7671c95005600a8bfe894f129c4fd482d8c7e20b631982fa824b0db4092c12502a50f4e07983d382060be21e1c3c307a70f4c508482b930628421d2c3a3074b0e9417c42178d0a085a413c3bb104f0eb44be481f8396207e283881f877625f2407ca0b101f239c407c69b124520364018a0a900b01ec0e84407880e28421acc3591415200e47388038d3e248a0c7ca0b031f063c401c18d10070de4491480193f6200645687ff8d4218623fec92314151afe4fc86bf80a61afa3fdc10113e91fe62cf873e8fef203c36d47f589a21fd62618a188fe7255450a47f180a61fc602b858a8fdf1a6449147eb85ca0bea3f4c0530fd31f744fa4383870627f23f3c21f04b11f960f082fa8fc70bbc17d47e1914a167a230ca1508c310444ff43cb8796118623089f08fbf06143efc1870a191be64fe86f98d761be629b86f8852b0a54504405b8a0e016e02d81d085871f1c161ca09058701443ee407380e60bd214ac2c5052b0a5416147dd8f8e1f7631587db84c628223e7c5670f9f15b417b47c58ba21f162de859e8f73068c3dc47c3821627d23dcc0f703a51ede11687b78ea627f23daca110f6b0ddc200469f8d3e282a3d9c5cd0f67171c0e542b3902e26ea155c2ab05670acc50b47b193ea1ec600b87b1944600723d7ca570f5b12a450345598ab227da3d5c62f0ced1ea64fa87a98216075a3d3c55513ed1e963e38a0a8f4315544fb4425915a10961ac842593f610960c6814c86af026c17a4353896a1bea1a1cb6116d1005600a802386ae008e0118343976a2f021a0c34306830d04551402386a6008e0118425883e10965b9842596e2109621287a197121e865228b8a8e9b282c3a6cc5f0e9b1a7c62e42258e9a08964ff82258f4a0896500822599e208961128cee8e9b1e843a6ca150e9b33c43a6c74d19dd1e9667887a58ca633ba3d0ccf10f4308cc677479f9b621e7e1888db2865f0cbc3cfca090f3f205c6ec432f8f3e0cbe4fc832f9bb20cbe1978dd68f3f37643cfc8291bad1e666ff8799800e38023cace110f2b282c3cac3591c1d1e4e70b8793801238623c6ce570f1b39643c6c78d0f23265c4ff478d9cb21e362108e568f0b38f43c2c7850f1b28443c6c3b31c7d1e1671e87859c7e24da3b3ce450ecf391c3b3c7670ee70f2c50a47678ece1dce3b98a108f07066c0e8478194161e06455892c8037007400dca2d003517ee2fd8a188eff0f4c3bfc95509111db6691876d8eda34923bec5c70c311dee33e814e8ef31be44fe477793fe1dde2bb87778d6614323bac00505ed1abe20486af87821c520d7c6af035f06bc4fe47739c8a1dce1e18e468ee339ac736476b878210223b3ce450ecf0f4c7234219843227fa142c55913ed04b61428a16823b0474096c12d05f11d6e362875794fe24b23a5c39b05f11d1e17e8a188e7f282c39fc8ad0dd115265a585498a922d3239cc07d05d91cc65f387318bde2fa2390c5eb14311c6e505871b86b21ba238bca190e2f17ac38bc4c30c451c5650a871587960a221bcc8ad13f50aa615082a994520aa21acc8af06b30de450842ff85fe0d62374c92b14151b5e4fc86d7809e1b5a144c9ef142909f669a827d9a6e09f613e82898512285a312c62514151b860cd81d48dbf02b40fa46db8a6e1b6e2a382f68db3014436bc0770b5906464f88a14831f06440c7c18f14011b2650a86c993d61b2654289f08d8b249c50546c393d6285235fc5ad0cc301dc4fa45578aae27da329c6610ca51a9e3e5885485972824165c2c5059728bc16546a38e5e1a8e39b86a393fe1a8e0cd89fc8d1f1a7c347c69b04b11a2e37d89fc8d1320fc42c468793f61a1e26a8687916e1862342c08d0d0b025c17a468394221a0e1e989828d0323a4340c7c7124d19fe4ff867f842a19fe01f82188cfb049433ec11905f119d633986758cde19d617784a28ccb066c0e94661846e198639889fe8473155411cc03d047313645034233846608e611c86619402194e39c89fc8177015c05d4651942219464a98986813f239c4dc409d813a027e04f82f4823f047c328c123142d1926397876487970f2c324c96713f91916496864595022492321c9f90c87014405e41f793fa07de0d781f68c83282c320c59f0c832494320c9270c83225c31dc8d505f518ae3e3862b8fa60b061608a08825727d4095c01d02570a94095c05f025704ac17c46259256189654489268933206c24c461f82620be22c9c59313f118164fb860589aa15522fac3a90beb09ac27845f391d617ce1cf85f38b82248a29ec53d13f910864c88421884228522f8ca110be322b42f8c3d3130917a61618a0887970f4c1e5c3cb1421030e06189f88abf157c4fb45e78db2179e4fe85e78106178a015c02b05e9178e4fe85e383ea178e35a85e3835e27fa2f0c97d142117761808a108bb7167c2edc55308ed07d60fa89fc8807101c201ca690805176645a85d9915a) (ReplayFast.packedGroup 6 0xf7628c83dc8a4f146429345258a321492290c5190a41147e28c851e88971464225441b8a32106a1a4c51906911d763ae878e8a27213c28947d9921a22ea3c5c90d0fb11e26486878a89c32434270478792de1e22363c9a5134516064d28786884f269436343db934a16021ecc3db07b10c1e1ed8306869b26844b6433d884e0cf21a1c3430699221e1a18b7a868f0d1c4434345868a2dda443c34516f90d261a283488f1b1e34732433f9c5e0cfa22dce2d067d115e22d8e2488a7115c229488588ae37aa000cd7b000121c66bd8870910735e4438487f9a9a358a43ecd4b1ac521ae6a68d648017002c699484190d634ca228c84108a121964208864907b20f4432487b990a326a43ccc8319351e166418c9c869f30cc1a7451b98661e1200ac015183110e600a8c16883f107c21c434d869a146a43bc41f0a350d161a28b6490eb39a473643cd95460f3222cc4591c45114e2298dec90e7114c6f3432f865e37921a2c34516a10d0e1a283428f1b394c3c6433f9c6a0cfa22dcdf708b5115e6d484568003363c00048719b1a0002232cd8b08c921be6c4846488c7361c231486d9b0a118a22ecd8108b9002e689800a90d73444005432d9a1e0cb2434cd0d06590c6e685831a90cf342418d43199a0e0c6218bcd03062d114666f845090cb3374228444999b61122431ccd9089110a666b842890bb335421443fb99a60fea428ccd107f508966668224908332dc437483d996a21ba41dccb310e120de6588870906732bc439482f995a21ca3cfccab10fd1e66654887e8f2b32944414341991a0d061a08c708f270d0463a434f98920d3a3c2cc4b069d0fb662383ec8ecf31141f643e998860fa23a6cc4107d10f8e61f83e28a5330f41f143dd8a520f721ebcc3907b90d061a083d68a5330ec1a0c341183d149e611834186823012292cc0906830d045f5452197de0d061a08bd88a3f0d045ee444f977e113a226cbbd0899112e28f844a87ab2ee4225434186820f5228fc341177510e65cc84388a372e5c21c442f972a10ba216cb93085d106e20d842c86972e3c216434186820d2a20dcb9106830d045ba434986822de21a1c34906850d1e20d834286832d8c1a0c347169d0bfe1a082fe8a33222417f44679ce2119a27ace7308cd0f3654883cc867f1d9c19fc33f0f09116e22d883688b311643c9445b88b620ea22cc4590f29116e22d852488b3116428f445b9bfa20f222ccdfb0f31115e22c884088a7115c428432f88a60cba22cc4590a31115e22b851a88a7114c27a445988b2372a22bc4571b91114e2298dc688b31164293445788ae14a2229c4530a4111666d7885c88af36b443144539b561e7a228c869105d11264358864885321b443343fb90f621e2112c87d04490d3e1a7883287db116c43a43e988b221da1f1c45711090f76229888687af1d341ebcc3708a10f565db844886972e342144345868a0fea1a3c34707d90d161a2834a868f0f541f44345868a0d1a1eac3e307ab2c241eac3dd07ab2b341eb43cd87aa0f361e68aa48f2310843c848f78ed20962357c6af1421200e4018a0a847308e44fb459d8956167227fc4ff1421049609289fa8e730c4439c46bf8a161afa2fac0070be9171602785c48c93192450046818d02282a2d0c5a1140113c600384f091731d845004511890614421b2c7cb06c91d961ac88b88a1f014c287401b803627d21e5c991079519163228a0a8807100c508457b8af62802295c52b004104de09b8a14863b001418e421b843627fa10ac21513fd11c62388a148e4b1c944ff468d8eca2802186c30d0d191d8e4968a0a8b471d8c500430b8616168a38ec71d13fd1c7e38f89fe858f0b1c50442a18542281a200c4011421237e4f48a1491bb279c50a48db8b2227e200ec01d13e9006600c89f482a7054c4fd414d829a27ea37ac6f513f9234e4bf8a10919f261c50847238e4627fa379c6f313f91bf637e89fc8df71bec4fe46f78dee27f22c6c58d13f10e361e1838c919b002446745b9861e16e2298c0030a61225618a889481a30c2c068447388e62852109c21313fd11e623c8a148f3b1e745034881800e22021dac3c30769096e12d8a0084b3096450046218c4227ea202c405142110262048a10919725f450848c99302284212ac2551401095e12b8a008c37186c4fd46238c4627ea30cc61913f5187630e89fa8b1f163c4fc48c78b1627e205fc0bf13f115562aa89f68abb15744fb42c5858a2822176c31105d90b261648a08817b02f44fc455b8ab627da00fc01f13e9005e00b89f48a4724a450543098612148a3cdc79b140d222e177888a918b27e4462c81b0b211af60d086bd8d7a27f2461c9ff11870784461c1e70e45230610088c191f6286245fc47f117f120c45fca15117f284445fc95112fd104e2108413882627fa45bc935137122d645488b5913e0bea3f0ca0b0fc3248c3f0c7e1124d1fb618887ec9167087c459c22b115f27fc457c98f1429224e10f88938456224e4ff889386b62852448c9011123240c50c488f9416223e3e5888f9162248a446ca11111b1204446c3c1080d222e17287e48ee727ec3b9c4b50c410f0e1e1877286830d04568488986822b3a3a6c74d18c1221e3a68c62910b1d346324883997232f243fccb9197d21f66708ce490f733846734225844a33d243cc22519ed))) (q (q (ReplayFast.packedGroup 6 0x357c145c871051729d4145c28b056f35a415bc2b71acd04361b8810d875e0436086804894eb37bc53aca6714eb280c44142b7856e0be22a6c54d0de51d6e3ad8a0a94b335a452cca591acd1d5e5058757857e1d5e47887578eae1f82539ca1514e70bec539c59f14e7258c1444a718202072a537c8f10e2929b65058a6d85f629b62cf8a6d91321d8a150c2a114db294415142b99ad20ae66b382b9857229b61578a1686db0db417c4a6981f6072a533cd9f14cf1f4c6ce487d90fa27fa532c8530321298e44d8a63914a0bea530cbe914c30d9c5f34a5f85c616aa141cd3705070a0c69a4a5d8642297634280be94a7014c529c81d147d293634c8a0a949729dc3114a47916626f2522c8530d91290e1d8825e948327bc520c66f147f16242d64a3d85f628f62cf8a3d91361ba251dc9fb1477188c51dc6191477229425a4a398c4628e653f861c946f167c3744a33834a0742517c843061502ee40e80bb902e02ee40d80bb81762822516c88f140d0c861908a2d864e0bd2515c9931457262c4c847eb84462852116c8b3045b08b44cf45d191861faa2dec5d10b7b16f417d4a2784da005a512cd69144b0adc6b34a238e1e1b4a510c30f0749287e08089f4820b0a7c082c10505f128764738a0a94370d9c50dc009025d284e02889f4941f0c4c17b4a0d820227d2502c98f137d280e6f08a03908a378a4f9c82d13e727fc4f9c19b043127c62d989f184c604ce09982c893df014c4f7c1710cdd27b631089ed911619da4f5c49d0c4127a645989be8d83131c360c6c105f5279e26389e78d721c8a4f2c4b90999278e416867893b302742e448ed91b223b647682fa936312d44d8c95b0df525464a888ce8f6f1edc50a45f78bfa17da15acd69056b0ad46b346c193fe1b063e786c18d820bda068c0d105551b0636087249347268c17b488597d2221608e8be685173514145cd5b051735dc145c86f05173694145c8850517115c145cdf3051721cc145cda3051721b4145cd71051735cc145cd690517359c145cd5705170ad4145cd3f05170bd4145cd3705170a2c69a44bb853212ea2fbc5f705f526964e589c0934712e44d1c953099915a62b489a3813a268e1888974934306844d0c19b0e39267e0d0899f833614324cece29133b0e94713499b872e0be24cbc8b31379264650a8987844627fa4c2c7cf130b27fc4c2c2f7130b066c4c2c5690b91260e2b889838ad20bda0acc9ff02b3068c0acc159043126062948c768e43116c3c6415d983a05760ae8c1a8d4b282c352c6a50e431f443fe45eb8bca1c821c3c5e5070f17ac2cd41f7870e07de0fb89fe809309841aa4011870600460fa8011802201260248a1685af284416bc66f05af0ba416bc8a705af0b5c2f0425f84be0bb2154c2a9140d25fe25c894a92fb1f0442a49758972216a4b9c4d70aa902a615280a981520a7a13dc8ad04f525c650a8971846611c24b7c233142925b660e896d905a306a3bdca270ef7041c3bd496b849e11aa4b3cac912cf00dc565427b86b209ee455827b829a09ee01e8a06824f2fa4093c12717cd04b613d812c897320e425c495f8ab6020e043808381060bd230fc7c10c3f215c30fc22f125d04be097861e92b328244acc0550b65248e33b89238f56248a44ec9fb113b284444ec89d12b3234c4acc2e70c41255e03b89f4929f2dcc4a7c09916e10a1e69b8287850e34d24a5c85b12972a2c42b45b38b6628223fcc5cb0ff316ec3fc41cd839a252e0db86fa8977061425d49498cfa07c249fc9550ef124b625a861a92571b6c495c95d0ef124a60ce81d2921b0ba44ff49058b3e1d8a477c8f305f521f617d887d8d6221f6317872290f7178443dc2df09d921de47789c2889707a433b441b81f6075a1eec37507bb0dbc17c43499c520d264828e2685ff106c17fc2ff069310b41a4c44d06932f7c1a4c34907bb0f541eecc0b07bb14841eec52907bb21dc1eec44f07bb2f841eecbf507bb30441eec02307bb10e41eecbfb07bb304c1eec34f07bb30b41eec76707bb21ec1eec44b07bb30a41eec74d07bb32041eecc7d07bb0f7443ecc9710fb324c43ecc8f10fb219443ec83b10fb20cc43ec78f10fb210443ec86310fb217443ec85110fb21f4486c869121b219c486c319121b34c4486cd2f121b34b4486cd47121b350c486cd3f121b357c486cd5b121b355c486c871121b35dc486cd731219249e1388354924b167c36149238c6e0bea48ec18d04b9220e6a488839a8a220e441891c9243225c490c9511311247e18782f8923b357c48ecd5b123b35d448ecd71121b21bc486c86d121b3694486cda3121b2214486c873121b37cc22b44618e52118639b8460910f221c4fd49099416242644b89098dd2242617188d2920f1034483c4171177285445dc72f13fd222639d88898e561182443c67d02a5213e1e184068fcf00d44fa4037806e27d23cfc0710f3f01e417a47959a5234ea18bcd291a810896112831686830d043cf478f99161e7a293cc8b0f290f5e1eb8c7287bb0f7463c4525980e3082290cc07184d147e5ed8bec87ab2f6c5f9434b86960f521a0c34108971e3c1eec3dd0897149c225c5250837148420dc51f0693112c1a4c349083514663f38a0085ff0bfc44343458a320d121a3c519068d0d0e28c83428f27146444343418a320d023c7c5190f25) (ReplayFast.packedGroup 6 0x1b6636c89f8967b27d459ec101167b014459ec035167b098c59ec077002d2cee4768b3b85f62cee4c589be9673282c59cc7cb0ff900ce01982f4966f302c59bcc0d166f300459bc1270a3d2cd63fa85569667156c599c1470aa92cc64148854965f206c4dd4b2d831a095208dc1290237046c23b4b21964227e2595c05113e902ae20080ab815610220f9c9fb03e713540f9c1f314952ca64738a0a964f239c50543b387662c9e49a8408964b206c42d4b23903627e2590c81b118d1ce6137873895f3032c57cc0cf0b612ace5b98ab396e22ace2b78ab3813a27fa249c96d09272c3424943fb90a20fee1fd8ab399922ace2938ab388ae2aca226c44d15f1279e4f389fe819303241634b1f84e627d222bcc1d08af18e460d44539b4a114e229845790e6115a30ec61b0c3b29f430e49e793ce0bea58ec8e714152c6e0808ab096330d6458cc03702992c5e0ce838494ef29dc4fa4b1580ea0bd222bcdf308ad2c4e5f48b138bee2f9a588ca151623263c4f243078656115206dc30701b52c3e40d8854961b3074586cc1b161718e4585c16513fd2a164fe8a858dfa2a1654286f6961306ac584c1b5133d2c1e1e38408960b1f2c50545438f6e150e4598543843e150e43e85438a8627fa46ec9fd11bb1aa437e48a9844223722bcc9ff0af32b842bcc9950af31c8c2bcca590af31d042bcc5791431227e0978be6830705fc0c1c1830cdd1f96459825883e718640f9c67703e722a40f9c89f03e70bcc3f241ef83de07ce0f986768eeb14e43ba4b0395e22c0e1d689b88eeb152c3bac77501052c063e58a0a8fa71f4c5054aff8e522bfe3978afd93fa1d2e1e08a14872b0e543a54afb93fa2bee0ce8afb83aa2bee02683849107231c441c1850b2504ee0d8813b8cde04ee33b813b82d2286202ec05d027517361ac85cd87f2178228dc69b1415135e4c784cc869f042c55842ff8b9a0bfe6e2888285171734145cdc50515042608482ff9b8a0bfe26b82ff8b9a0bfa00ac015069d113e00a851a868b135c1a2434789ae0d1a1eac10907a90d0e1a1844e8f27135c3c9434182120d0626b834088a73714229451f8212147a22bc5cd08ad11662e6845890e73714439432f9b8a0cba57cc10917bd2bde0848be08047008c5fd4af5897a095a579c0390c310ade3db82b7896a0ade15b89fc830b0614579c29305ed2bc649b8af187662842577c3c315df0fac4694aed94162bb64568360895f08cc257ca15095f1cdc257c72f095f27f4257c4af13fd28de5058a3791ce28da575c07711b52ba64758ae9873e2b9e34f867695cb27e4572c7cf11b52b8e3e38a0a95c318d4570c62914312b2e0288acb865616b2564c3c31593255423b44cb89f625d209dc13b09952b1e1d681d294b327fc52cc71f14b32a0c38e4a4988ea292605b82a28a3b1b6c28ec2f70a3b257428e4471942a11c62388a4988e629260788a49881a0be202cc05905f11af650886bd8f6a1af61818ac6887326544dd441f93f2107e40d841f91b60d4625d885a834f069c1a8c6bd13fd005601180158872005660180159802005600a835197ce0d465248be88687135c1a1c34306a32e2c1a8cb8906a30d4420f49679afa259e52c8d7e8b9b38842e6c8eb1c3d008e011810993ea04262e6810993f604265eb810982122f522e6cbd50b9b17345eb44d793ee135e56584d79592135e4b384d789ae27ea00acbf90029107e3c9841e8b87170c570c5bf03a92b7e50588e695bb0edc55b46c18d8227fa51fc053147d28d626a85548aef054c2bbca3502a9026e04d85778aee2b7617a8add862613ea56dc4c115b3275442b4ad78e5e1da256ac95311a52b4e4aa882a95a3295c2044acf833a0be2566c1130be92b1e18082f4958b19843d94ac39a462b0e1368d24958309ac560c11306a92afe4fd8abf8c422afe30d8abf8b9a2af210bc21713fd2af64fa8abd80a22ab255dc0830aad27ce17489f393e619e2377c6ef1577286c1c24ab98e521da255bc103156b0dd40244ab38a4a0f5a558c07703951f0e02b87c38f862ab626a8aad940e2ab2557c03303e92ab64fa8aad80ee2aae26b8aa993ea2aa6131801686cf0d9c3104a518bd2294652882c4954f13545034aa592662622551c8cf154727543224aa196e62a862bb8b70832f1c7c0cbc1950e4506260c48197832e143254fc6bd153f1aa40ea48bf941622fe24188bf942222fe44b88be95372a6c4ff4a9d80ae05e254dc4c70e452a662fb86fa952f271c27648eb91d6282a0d0c1a1152f1b3c0e847b784661eda42fc9d510bd2a561e38384839f03e40e7c19d039d19c63388a9594fa19ca549c677152719cc549c5cd1527014c00b436d86e60db2548c89105112a3e4478a8f8d32282a546c48114292a2e0d18a8b81f20752525c9fb1497292c3104a8982ca0be253fc3a508ed29ee3628a7b9396216207bc0f7125129e64bb86fa930f21644c3c9cb0ec5229e4538986856f22cc15bc21f056d261e4aa898792622622086c39d021916ae2d5898694ab34dc52aca551a6929de6918a7784e6349253aca0114eb1204533c22b04ad260610f82568adf2dcc2b7c56f16e1230e42888c3984a230e3cc88c39302323a2e8cde10ba3378c2d4c3350b530ccc17a42b78ba20ade46182b78b520ade17382fa8517280c145ca67051737bc145cd490517)) (q (ReplayFast.packedGroup 6 0xde4191c4ed06470f0c191c38b06470e14191c9fd06470edc191c67d06470024191c96f06470ac4191c69f064721ec191c237064727d4191c3230c2b014c30ac04f0c2b170c4f9432393f20c8e324832383820c8e1dd8323875a0c8e276832387860c8e1bc832387160c8e4fe832383ea0c8e30a832387720c8e0e483238b5a0c8e1918b578106156a4b7c4ff141519261d68649942219260e386498c9225be05a8a068c930eb4324ca110c930eec324c5e10c9322ac5054615875a185650886158b9a18560e3861592d6185630a864993f6192611c814c8c2b0eec30ac3ad0c2b284430ac5e10c2b22b450544af8a16282223dc21908f7172423dc05d08f700cc23d437994160de61bc84af940e12be1d684af877616ba1bcca0b06f312bc1bcc1c106f308dc1bcc3790c2b1854324c7b70c931a6c3b446158432185639486158ed2185634d8a0a86f318541bcc3b706f301741bcc3ad06f3071c1bcc3bb06f3282c1bcc5e106f328441bcc3790a0518562578615846e18561d68615838e18561dd86158c9218563b486158c2a25be34b89fa8c2b1a7c30aca110c2b178430ac6150169192650886498f6e192639b8649942a192623f8649959213b2257c3ad095f2844257c1c7095f11ac257c69f095f12bc05ac9fb016b17345df4033819a00ce05a8032895f20d45054237846e12be50384af875a12be1dd84af8b5e282a11bc3ad046f284411bc4af046f25ac11bc1c7046f0edc11bc3bb046f192411bc23712df27f44b7c96f16af1da45abc90716af1a345abca0b16af22b42f0496f8d36282a324c4af0c9325ac324c64912df10ac4b7ca1512df10444b7c9ff12df25bc5abc46116af2d5c5e1c76917871a3c505496b8d3e25aa4b7c9fd12df10344b7c3ad12df28444b7c1c712df0edc4b7c3bb12df1a344b7ca0b12df22b42f04649976e1926324896e895f12bc505468d93f61a3633e8576895f1a34257c69b095f12bc3b4437994220de62f08379807a0de25dfc03d02991a361d6868d88561a363468bbf920e2efe2308bbf93fa2efe0e08bbf876e2efe1dd8bbf977e2f0e4fd8bc38cfa2f0e3418384977f0eb45df468d8ed21a363468bc38d3e09723a9c4ed0ea70f0c5e04237942208de4aa84ec846708dc119c2330ea727f43a9c75314292f064fe8bc192be07d25dfca11177f0eec5dfc5e1177f22b45054bbd93ea2ef601c8bbd802e2ef65558bbd84da2ef65048bbd90221fb25c0c9fb170300d45c04bbb80a227d25dcc1151773171c0ea4649849219263248bb9976e2ee64ff8bb98ea62ee611b89fc974b2e9408e438b848a0e2e34f838b895e0e2a59ccb39140d2ede124868c91af235c5dbc8171385015e029805780ae231a5d9c3d3110d22be1e088af833622ba5d8c035140d21d628588c68e43239c4df4349942a0d2643a834986921c82528c19b14a31e0c039c80500e50f6650483d9826a0f660a18a50847b0f6411e4baf965a28025d6c8e30ced230644c88c097472e8c50a4bab93ee2eae36d855a975315045d4c53b0b312e9e40d86a6974b00242fb4ba395362e8e47c87149743120c5d0c595141502e602980b88a67142c2994b9f967a28225cec20d14312a6654c89fc90531a7c414c18d08d502e641480b98172231a5cdc21b173705042e44b99883e156a5cbc219172f037410d4b959aa22e5652a8d4e97270f2c2024b918ffa2e3e16e86c4971b0f245c6c30108092e1e4048b87931a26ea5c2c9ff170b0aec5c2c99315352e0e5a185ac918318d4460cae1118323045c1c7bf0a452e061bb814c962b01f458a4b7f93f62dfe30c8b7f8d3e2dfe350825496fb256c25b48bb881e22ee20c88ba858b033c1624a8793fe2a1e2638a878f9e2a1e3928a87950e1c725bdca1516f722445bdca1916f720fc46f4a6788fe299a5bcc82d16b92dde571818e96eb104454d4b6f9556281a5b6c8ab0ff92bde1cf8a08948327dc520c5470ab504ee3af813a88b32074520433f88b20cfa011c023182929760118c1286870d0c57b4115822a27d2377c3c30ddd1fe652e89f88fcb29f43fc409b8fca2802047c08f01351dee3bd89fa921324245084235846a2852565c69b141515d62ba8a0089df120427741a195e20682547cacb13f1290e2d38a8e926f0c0c52144cf8f6e133a2e6c9370b992b761cc8adc8aef15dc4fd49ef8d3e27ba5b5c93d0fd9105620a845496d306bc10c4b6787920bd25b2c8f10ee52d8e4568b5f92aa26225aec9ff16bb088c5aec411043128e651c89fa96930f1c17c4a77915a232a3cacd570f2b35643cac7951aa108d611a8b48906b29dc50044e9906a13a253bc6a108d51db653b876d8eda28225adc81910a92d665788b59886e2d663c889be96af28045abc7290d192d561e18b558f222d564e48b52944327dc510c4d50aa9154e510855296a728545a9c23309112b4e5698a1096a313ac5044b4f98da2d3e0d38c6e929325244fe4b49878211da30ec61d13f52d1e1e18b4787e213b23cacd4f0f2b29543ca4b458db61bda557c03f155d2d0e0298b4380ae19ba1abc08f06ad1ae626386b98e3e1ae639286b993261ae635c82fa88cb11945a1c4531687368c231c86d08c7118c5a1c9671ad9227644e8922968304045a0c1150c4107860db81e183c219da249c161092524fe49f89fc967f27fc59fc98f0e45) (q (ReplayFast.packedGroup 6 0x13644fb485f8d3e217e34d82548fe734fc3f9c86d0fe735746b8436786ce27ea366c3590d9b25ec20046498e5e16d22e1c981140116ae11585aa8a3b1a6c3b4448b963a0d8a215c9ff0857331c215c457118504e64fc8139903221d205ac0b502730eb409cc1c70273284409cc139085727ec215c239085717340a643bb84560eee28e89fc85d327f4174c2bb16f904e61d68139942204e61dd81398bc204e64568a0a816b10ac05ac139016b280405ac0b505d30eb4174ca1105d30704174c1c705d30ee4174c1c905d30edc174c3bb05d31a7c174c24105d30934174ca0b05d31784174c8ad05d327ec174c18d05d101764ff805d942a01765ae805d8822017602e847685d32844174ca0b05d31784174c8ad05d327ec174c5af05d3281c174c8a105d321ec174c46905d30f0c174c9f905d30ba4245c6cd09172f1c245c5c30917156c245c9fd09172cf4245c6e509172554245ca0909172854245c68109172dd42ed42e994220ba62f082e991420ba64fc82e986620ba643d82e988d20ba632482e9942a0ba624582e990be0ba605e82e980a60ba617487f290bf1a1442fc9ff10bf248c4734649942219262f086499142192643d864991ce1926491864996f219da05ac3ad016b0eec05ac0b50c9327ec324ca0b0c932844324c8ad0bc102d605a86498d3e19262158649827219265008649875a19265088649839219261dd8649831a1926505864988d21926324885f90be24364aa890d942a243623f890d8aea24365ab890d84ae24364ff890d8f6e2436486895d8baa2576251895d953625764fa895d85d62576547895d8d022822486c69f121b1784486ca11121b2284486cadf1245217e1dd885f875a217e508885f8272217e500885f9416217e234885f8c92217e05a885f831a217e34f885f8856217e4fc885f838e217e1db885f93fa217e533885f942a217e465885f8b5e217e5e3885f940e217e42f890d94122cf242fca0b10bf23a442fc66f10bf1afc42fc81d10bf1f1c42fc85f0d0102d61d680b5942202d60e380b5877602d650580b5919602d62d780b5915a02d605a8a068a572714374442b8a5610ae4b7842b941210ae09c842b875a10ae508842b838e10ae0e4842b877610ae5e2842b93f610ae234842b885624364ae8a1488570eec215c3ad08572844215c13908572804215c52b08572f14215c9fb0857282c215c46908571924215c96f08572824215c1c708570724215c3b70857232c215c95508572284215c8ab085727f4215ca0708572f24215caa308572f1c215c42b121b0954486c257121b1a7c486c21f121910ae1db842b838e10ae1d6842b942210ae5e2842b93f610ae09c842b940210ae295842b941610ae1dd842b88d210ae324842b919610ae4aa842b93fa10ae5e4842b978e10ae0e4842b92de10ae504842b915610ae503842b954610ae450842b885627ce5df89f38d3e27ce12189f2977f2efc4fd4bc994022f260c68bbe978f22ac5e3ca07178f128c5e3c009178f27d45e3c67d178f00d4281495d94022576505895d8c92257623f895d8aea2576533895d96ae257612a895d84ae25765d7895d93fe25764fe895d8d3e25763db895d92ba2f1e3698bc789462f1e31b8bc791aa2f1e4fa8bc78e4a2f1e3398bc78f9e2f1e0298bc78b062f1e11c8bc78fda2f1e1398016978b0eb45e2ca11178b0eec5e2c8cb178b22b45054bc393321c7a5abca0116af11fc5abc57516af299c29e452b8a562d5e4fd8b57875a2d5e5088b5787762d5e2f08b57915a282a551c0530fcf1f9c554452b92de14ae504852b827214ae500852b875a14ae508852b838214ae0e3852b877214ae0e4852b876e14ae1dd852b96ae14ae120852b849a14ae551852b8b9a14ae508852b88d214ae4ad852b92aa14ae50a852b847214ae2ad852b8dba14ae372852b8da614ae5dc852b8baa14ae251852b82a214ae004852b8a562f0e02f8bc385f22f0e08d8b7588262dd2551ca0b154711a4551c3c315470634551c24d15470904551c69f154727f4551c385154707d4551c67d15470024551caa3178728545e1c40d1787239c5e1c47b178724245e1c4ff1787128c3d54aa380122a8e5088aa392422a8e27f8aa389462a8e55186d2977f28445dfca0b177f09ec4654b57838e2d5e1d68b5787762d5e11c8b578aaa2d5e5ab8bbf829a2efe30b88ca96af0eb45abc5cd14212a8e0f48aa395ce239a514caa310ad278e40c88288c932804324c9210c93256c324c649142925be505896f903225be3e3885490531f1c42a48218ab6208614784688fe7278c10d464994ce27f230ac21f0c2b088c30ac7f313f90e2e177838b85d61c8a1bcc2f30e490c8e31c8722846f20843e7402193fa00861c280218cfa008609786208033008400cca29003104e61d68139942204e61dd81398bc204e609c8237915a282a09cc3bb02730eb409cca110273178409cc139046f281c11bc8ab141504e64fd813986f204e64fe8139876e04e60e08139877604e61d6813989da04e61e181398c9204e61c58139870a04e633e8139801204e609c82378d3e08de43d8237846e0c8e0e3832383920c8e4b7832385620c8e191861590521856251861593e6185602986158a1618564fa86158fb6005a191c9f906470eec191c3ad06470724191c9fb06471924191c1c10647) (ReplayFast.packedGroup 6 0x2d32617c397185f0e744434c2d817a30b61e08c2d8b6230b601981f4984f0f24613c3010bad308e0bd867287c730241f1c31907c7350c1f1cc1907c7356c1f1cd3f07c735dc1f142a9940e0aa618082a98552175a030c21500c301842e443e39aae2fb20aecc1f02bb14a40aec3e302bb30d40aec15d0a4923764ff88dd8d0a23723b6c2ff08b511961e18384862f0c5c232cd5d08cb1db4232cd7708c924ae4fe892b92560bda232c00108c9283e24d817891bb085c46ec061042909ae5b8826b86ae09ae1358a0e85cf1de4173c2e711b930864178c21906630866508c21991e30863988c21983e308628f8c218a4214a2602c85d17f7219c604435796e60d5e1ab8b7097ef300c5fbc9fb17ef30945fbc52917ef307c5fbcc8f17ef20cc5fbc78f17ef21745fbc85117ef219c5fbc31917ef30245fbcc1917f52ed640b89b896a714a460f487390ba21ce428887390ce21ce18c8873981221ca249cc1d0927124c60d49f3969627ce2a58b4c81bb033406ec0dd16a525a61e085d690f30c6460c430989a60c22176c11313e509a6181826984d20bb2439cc1905fd14f6459853d844614f21d9c3c10765006600c89f488c727f4231c98d10f111761ac87fc867f27f419fc6db067f25a43bc432f862e0cbe6ae832f8eda0cbe6b8832f88c60cbe6b6832f980a0cbe22e832f90e60cbe5fb832f9be60cbe197833f9be20cfa5a7c03502990cfe718833e90f30bdc43cc6db10f122562b9830a90f325943bc479594221e5645685e08ba71a642e9442b969e10aa3b6c76d0f2911365da844c87f72d3c1fd4109976a04263b68109912a04221a5cbb50695002e3b6800a862f1db418b4341969e0d065da834090831db442043d7969e0f5a00ac01510f32d3c43c4785969e1e1600a8784983f2d3c63b4c198eda34b25fbc8951b41008e0118c2c86870d0c5fb4c17804630ba60acb4f18f5304e5a78c7e98131db46974c078eda34c2602c8951b452ffe44a8da497eb0d0c5fa4be59c620d225c7c03502a12b466ad8ad19a7e2b466bb8be48afb03d42bec10705f1142618185088737130c1cdc4d10737171c1cdcae10ced0d56568840684d72dcc135c94f0af904461d4811186e2044613581118736044608883548a1309a428442dd8d8a0b7616e87fc8ceb1a7c33acb8f10050b7616e8674855302dc1544bfd95fe2ff624d89fe88b31a7c22c4bfb9a922fee43582fe8efb1df44fd4bf980be05425f9c47f17e7120c5f9cad314291fce195864288a72854229c74508a7259426642ff912a0bfe6a482ff9a8a0bfe6b082ff9aea0bfe43782ff80020bfe22982ff85fe1fce6d187f3972a1fca5f7c3c107091ffe3ff89fa80e701cc0e845a38ca6168a31dc8e30c752fb66f78bed9406119244fc89f17d12fae69f8be59aae119644a846497c712ac5d54be193fa2f8650a8be189ae2f863a28be18df212e25efc34317bf2ed45efcb4f17bf1db45efc89517bf2fd45efcc0f17bf30a45efc74d17bf31ec5efcc9317bf20bc5efc34717bf10b45efc44d17bf2fc45efcc0b17bf30945efc52917bf31dc5efcc8f17bf1e645efc42917bf219c5efcd2f17bf27fc5efccc917bf253c5efc85117bf0d145efc31917bf0d2c5efcd2d17bf147c5efcd4517bf14945efcd5b17bf0f5c5efcd7717bf149c5efc00117bf08945efc31717bf355c232cd7308c92f764ff8bdd834a2f6e4ff8bdb811a172238bc71713f51e3e5a7878e94bb239c597435386a627f23c7c7990f1f1e3c52ecc9f14bb0f5c52ec12714bb147c29242a18542281a227c6e9089f06f42cf4015804600562278015802a297622b89fe802b008c00ac44f002b005452ec15d1869008e1a18023804629765fa8a5d97b629764fe8a5d94ba2f760938c0097b70d0c5edc02317b72fd45edca5d15871cc4601476d8eda2b0e5038ac2889f30b42274bd9829a2f66273836c97af184c5ebc0370299273624089cd8dd227364e68a1486872ed41a14bd5868e2f562168bd5885e2f565c48bd5929e0d12561cac313e92f4e00f8bd380760bd2151c809175500be503802f84c600be1b5802f825a00be154802f854600be168802f805e285a46cc8d917a3264c4dd4bcf9bc22f3e2748de28afb15f44ff4bcd986a2f360ae8c2494ab352452acd5f14ab358452acd4f14ab29546a14bcb877e122228ac75d0a29265647988cc932326544c8c98d1321129e4fd84a79162129e34c84a78b8e129a5e4c6e317930d644074bc791ca1ff25e2c8b3178b263c5e2c79114ff29fc50a4a518fa62c3a211c9ff0847074c211ca5108472014211c68508470f4c211c4230b9121d64fc8875904a21d25dfc3491415076e0f681db83b619da0dec66f037b06f43394b7d90462df64a089b8912b367c44ac7d31b39087610e889496f309545bcc25d16f31a5c5bcc7b70ed125be34c866e8dc70ddc4b7451791a6145e28b86e38dc62de608a862096eb1a5c55c4b5d83ae2d7605a81d496af2bc45abc3ad13711eb634f87ad86ee1eb2547c39305f127ce07c82f892df25bc50544d7942a135e3a284d693031a843b4497993f625e60a68979941625e61bb896f8f96281a4aec3c312bb0d644aec979081104ce09982c0921b19cc486c66f121b0b64263423793f208de4638237846e1692461c8c7118709e4441486d86da21b61d4835489b3))))) (q (q (q (ReplayFast.packedGroup 6 0x66c56bc66515af0d7456bca3113e92b565788ad592462b564fa8ad5822a2ac2543cb1b150f2ac4543c9fb150f177c5a0493b8e6e1da2272c84309cb20fc272ca1909cb07ec27249298c26155248bc077122f040437048cb81e624a216bc6d91411068622181a183420b5e16b88cb963627d22b9c9230ae727fc2b9c21f0ae7066c2b948bf8a76156a377c84310ad15ce33b8573924631aa1c1c9df0707272c54d42d783420b5e55b82d788fe0b5e50a82d794160b5e45f82d7926a0b5e56982d78d060b5e2d782d791960b5e50382d791ce0b5e1c182d78cc20b5a1c1cab70707282c1c1c8bf0707239c1c1c8a1070711fc1c1ca1507071b4c1c1c44b070715cc1c1c1c507070e0c377c69f04f50e0e0d3838393fa0e0e33b838392460e0e340838383d20e0e4ff838394120e0e17d838387061bbe56e86ef801219f22b9c1a70ae702d42b9c1d70ae704044fa444b922e112e225859e85af282c16bc11505af1f9416bc4a305af23c416bc9f505af318c16bca0705af00d416bcba505af282416bc68105af1f1c16bc69f05af1d8c16bc35902990b0e34d8ad6834327dc0d0cab7034311fc0d0ca150343282c0d0c9fb03431a640d0c8ad03432bb40d0c8bf0343234c0d0c37d034317840d0ca09034327f40d0c9f503432bc40d0c32b034301dc0d0cabf03430684161c7b305871a1c161c6190587281c161c4c305871344161c6ef05870744161c19b058727fc161c2d705870b0c2b9c73f0ae719dc2b9c1ef0ae724042b9c9c50ae7275c2b9c1690ae728642b9c50d0ae716142b9c5730fe50b0e50582c391d60b0e1618ada8ddf2adc377c47f0ddf2854377c9f70ddf27ec377c8bf0ddf282c377c6990ddf22b4377c9f50ddf01dc377caed0ddf2824377c0510ddf1784377caf10ddf0df4377c9fd0ddf1ecc377c6870ddf281c377c6190ddf2aac377c1130ddf0684377cabf0ddf2bbc377cad50ddf234c377c93b0ddf24f4377c1bb0ddf286c377c6ef150f0e0c543c247150f2b7c543ca87170531d627d8c52974b27d45d2c0510fcd25465088951912e2542580c98b0d931b24580c85313752b665058ad989062b665088ad991562b664698ad988fe2b6650a8ad994162b662418ad994222b665808ad995b2318a1bac14d06eb15dc1bac37517492ade5008ab788d62ade34d8a0a92cf0ebc55b4871940a27fa000c871000300044b3c9671ae91ef641f87bd8f7a215a639c54718e714dc639c6db18e713ec639c9bb18e70a5c42d4c7189f62152637c83f0fe931b64ff8c6d833631b633b8c6b905a0862634ca0b18d31f2c634c8a30ff9319e1b08a08947b19dc51eca0b147b1eac51ec637147931965058c658b3e1892631c8ab18c71f2c3224c4f9416313e3e58c4e98c318dc27f47538b921d4e04b875298af1f4c3fe4a45941629162e58a45893a29162dd8a45913628da3abca0b0eaf262c3abc8f10eaf1d5c522ca4518ad317e2418c5f8b4e281262ec14b0aad316e0d3893e95ab2b545084a3f903a28fa62cc98b1375315e4c58c5791a22702218c791086310c44df4c558d2e2f3e5e789b897db205c414456f885a15be2b78bed8f262fb65a68bed93e62fb60c28b729543282c550ca1115431f2c550c8ab145109ae550826a86af331c1abcbf506af303c1abcc1706af27fc1abc45706af30a41abc3ed06af304c1abcc9706af20dc1abc86306af21a41abcc0706af15bc1abc44d06af2fc41abcc0b06af30941abc3e906af30541abcc9306af20bc1abc85d06af219c1abcc0906af35241abcd5f06af00541abc83d06af21041abc87f06af280c1abcdef06af10ac1abc31906af30641abcd4506af0c5c1abcd5b06af08941abcd7706af149c1abc00106af2fb41abc3d706af355c1abc52506af34fc1abc51f06af0a0c1abc3570695314e4c789c298a32e045034c4b967a281a13ec98f04fb0d6c13ec49f04fb294c13ecc4b0395058e40b81638f8e21520afc15f02c7058c13ec27d07c50ae650482b99afe0ae615c82fe97ef2fa45fbcba517cd2216664888590fe2216601888593f622165ef888597ee22165128884989f22642604c4d885a113261ecc3d141515be1a3856e989704543374c4984a6312605d8c49965226e2472c8e51769311e40b882886af0d5c1a24c45873a31161cb867c878b0bcc1e2c703078b07ec1e2c1b5078b27441e246c793521b1e4e8885a8873202421c43c58eaa0f161e286c78d8e1d625e7c81d179f205c5e7c5ad179f2d0c504498d8b522122361ca1507f712e436143e38a420f8e29483e3983e0f8e64783e38f320f8e21483e387f60f8e43383e292cb058417c46c3942a1b0e361896591be25964c6896592ca0bda5c1c32b170521de40b88768ba317445e7c003179d15be216856f885e15be5c5856f8ade0d12621c34b0a3d310601a8364987f29fc39f4b6996d227fa61ec8ab187b1f2c4074c3b901230ee4c689c09873063412c4bd393ea2f4e27d8bd386262f4e2aa8bd380722f4a0f3c9fb03cf18640f3c62303cf079c531402f82be00ba5e5ca15179710445e5402f805e0be261bc4d50aa92abe34b8ad6819b0334557caaf05e930ce5ac840897cb1b8c22e408b8812022e04585d684df281c137c26f17cb0c0c14f476d97ca282a073cd7f01cf2824073c0e70edb28943b6c99d0ed930c65a58c318eea) (ReplayFast.packedGroup 6 0x23636d808d92860236505808d811a026615e809991f202664b1809998ca026651b80998d8a026634080998d9202661328099940e02661708099941202663c8809993fe02665788099942202663678099950a026610f8099971a02661ff809997ba0c82046cab7011b0214046ca11011b169c046c677011b120c046c481011b2854046cb87011b27dc046c945011b1b6c046c943011b2bc4046ca0b011b20b4046c4c7011b27fc046c08d01331b1404cc7fd0133167c04cc88b0133112c04cc1db01332a1404cc21f0133066c04cc21b013302641e5c531079712e442b408d956e0236042808d94220236505808d8902023650a808d890602362d3808d811a0f2e35583cb8b3e0f2a046cab7011b0214046ca11011b169c046c677011b131c046c481011b2854046c483011b0234256c1a1095b1b24256ca85095b262c256c1e105f5023655b808d810a0236508808d94160236240808d942a023648a808d911602360468a8489431d44517446f95e211be58d89f487972c0417d416b810a05ae508816b88de05ae0b583cb956e0f2e24183cb8796128627584a1941212862d384a18862128624084a1942a128662f84a193fe12864fe84a193d212860cd84a18432128624684a198ca312a237c16b08df2adc237c08508df2844237c48308df0f2c237c4eb08df2824237c5a708df26e4237c81d08df10c4237c48108df2854237cc5f08df27fc237c9fd08df27a4237ca0b08df001c237c5d508df31a4237cbad08df2cac237c19b08df281c237c21908df0f64237c16107ed10166348c6487ff27fc1ffc19b07ff28441ffcb8d07ff0fac10b43f793fa0fde33e83f7952a0be21e5cab7079702141e5ca11079712041e5ca15079705ac1e5cc5f079727f41e5c9ff079726744fa416b956e05ae042816b942205ae240816b8b4e05ae505816b942a05ae0b583cb91f20f2e14e83cb857a0f2e63283cb940e0f2e34083cb94122cf20d0c085034328440d0cab70343169c0d0c6250343281c0d0cb8d03431b140d0c9ff0343087c0d0c483034312040d0ca15034319dc0d0c19b034331b40d0c82d034310840d0c21b034326ec0d0c6850343214c0d0c303172505ae55b816b810a05ae508816b8b4e05ae5f2816b93fa05ae578816b834205ae241816b928605ae240816b942a05ae0b583cb811a0f2e4ff83cb843e0f2e4a283cb94160f2e0cd83cb8da20f2e36783cb8ae60f2e33783cb8cee0f2e21083cb895a0f2e41683cb93760f2e5cb83cb84360f2e04c83cb87ee0f2e3e583cb922a0f2e42983cb940e0f2e1e583ff880a0ffe1818bc087ef2adc1fbc08507ef28441fbca0b07ef12041fbca1507ef169c1fbc9f707ef1b141fbc59f07ef076c1fbc90307ef24041fbc6ef07ef215c1fbc4b907ef14c41fbc53507ef28641fbc17d0aa9023655b808d93fe023610f808d810a0236508808d94160236240808d942a02362d3808d8ffa02361b0808d946e02363e5808d94120236246808d940e02360cd808d971a023610d808d811a0fde34283f786420fae03d893682d7250c0b5ca0b02d7263c0b5c90d02d7131c0b5c92302d72cbc0b5c2b302d7171c0b5c4a302d716fc0b5c8f102d723340b5cc6502d728dc0b5c6c502d705ac1f5c76507d71f441f5c50f07d7144c45e4265942a09964c7826594ca0d6a0d0caf103432c6c4fa4085956e02160d08085890202162d3808587fa02161ff8085942a02165058085810a09964fd82659486099634c8265915a09963f28265940e09963fe82658c3209964fa80f380720d92042cab7010b0684042c3fd010b0ffc042c483010b282c042cad5010b1204042ca15010b169c042cc3b010b0214079c95501e72624079c8ab01e7281c079cc4701e72eac079c55501e72824079c81301e71fb4079c03701e72154079c26501e71f4c14f4085956e02160d080858902021650a808595aa021650580859242021655b8085834202162d380858906021656a808593fa02164f480858902021650a808598be02164ff8085987602164fb8085941602161fb808587d6021604280f38d3e03ce34d80f384b603ce079846f894211be45b846f8ab611be4c5846f902611be251846f833611be369846f83ea11be0c384238a960bda079c9fd01e727fc079c66501e71e0c079c19b01e703cc211c10308470284211c46f15bd021655b8085834202162d380858906021656a808593fa02164f480858902021650a808598be02164ff8085941602161fb808587d602160cd808583ea02162378085870a021608c8085810a108e56d84238862108e00384238baa108e5d6842395120862042c805010b108c042c08512bd2b560d08ad5926a2b561fb8ad5963627d20d0cad50343282c0d0c5e1034322b40d0c9fb03432b540d0c5af0343281c0d0c1a115df13ac5cf499d80ee267608086e081cf3524073cd5f01cf0004073c99d01cf116c073cd4501cf039c577cd5b15df0be4577cd7715df0a1c5f54adf97360be256dca0515b710c456dcb3b15b716fc63649f3969627ce5a689f393e62b6e29c82f695ab068456ac93315ab282c56ac8e715ab2b5456dc9fd15af27dc56bcc730ab52b5656a8ad794162b5e49a8ad795e22b5e34c8ad793f62b5e58d89f495ab24d456aca0b15ab239c56ac93115ab2bc456ac90915ab2b5456bc9ff15af)) (q (ReplayFast.packedGroup 6 0x1e4c081c42d02071134081c3430207303c081cc1702071d9c081cc1302071e14081c9f702070994081cb87020726e4081c813020727cc081c34502070d2c081c3d50207302c081cc2b02071d34081cc1502073264081c86502072104081c4eb020735fc081ca09020726fc081c98b02072074081c43102071a7c081c4f50207393c081ce5f02071db4081c9fd02073284081c127020727a4081c19b020720dc081c51f0207096c081c5c902070864081c86302071484081c0d302070354081c0a302070244081c869020714a4081cc070207307c081cc95020720bc081c85d0207219c081cc0902073524081c86b0207040c08fca07023f0ddc08fc3d9023f0ffc08fc3af023f071c44341039942040e4fe81039806040e50181039416040e6f781038f96040e42b81039396040e3b1810386b2040e44c81039146040e4b6810385f6040e2928103861e040e1eb81039922040e3cc810390a2040e18c81039832040e17f81039ad2040e6b38103944a040e157810387ee040e08f81038206054a0afccc902bf27fc0afcbd502bf11340afc34302bf303c0afcc1702bf1d9c0afcc1302bf1e140afc83d02bf21040afcd5102bf2fc40afcc0b02bf30ac0afc74d02bf30540afcc9902bf20dc0afc86302bf21a40afcc0702bf21fc0afcc9302bf20bc0afc85d02bf219c0afcc0902bf35240afcd5f02bf00040afc94f02bf0d140afca0702bf280c0afcdef02bf0d2c0afcbdf02bf147c0afcc1d02bf057c60d43cb81320f2e34f83cb810a0f2e50883cb94160f2e1e584ad940e12b634c84ad889627d2237c4e708df2f64237c36d0ef50f2e55b83cb810a0f2e50883cb89060f2e2d383cb89020f2e50a83cb84ca0f2e5c383cb928a0f2e1e5846f93fe11be5d5846f93fa11be578846f833611be1c0846f8ff6075a1e5cab7079702141e5ca11079712041e5ca150797120c1e5c98f079727dc1e5ca0b07971f2c1e5c6ef079709941e5c94507972bc41e5c5a707972e1c1e5c09907971a741e5c7bd07972eac1e5c55507970e041e5c55b0797215c1e5c9f5079727f41e5c4c5079712ec1e5c10107972b841e5c9a103ad099655b8265810a099650882659416099604c82658d36099667f82658d3209962408265942a0996501826589ea099672782658906099672f82658eda09966f782658b4e09964fb8265986a099613283cb8c9a0f2e5c383cb983a0f2e23783cb86c60f2e62f83cb93720f2e27583cb90260f2e4f983cb94120f2e4ff83cb97160f2e64383cb93ea0f2e59e83cb96360f2e4ce83cb9a9e0f2e1d783cb993e0f2e5b083ca88df2bc4237cb1b13e9099604282659422099604c82658d3e099650582658d320996132846f940e11be4fa844b82022e021e5ccc90797300c1e5c9ff0797253c1e5c793079710b41e5c44d07970d0c1e5cc0f0797305c1e5c7670797304c1e5cc9707970d141e5c34b07970f541e5cc0b079730ac1e5c74d079730541e5cc93079720ec1e5c863079721a41e5cc07079720bc1e5c85d0797219c1e5cc09079735241e5cd5f079700541e5c865079721041e5ca09079735fc4424265810a09965088265879609961f98265956e09962408265942a0996132844b8906112e2d3844b9876112e505844b8132112e34c844b8d3e112e4fb844b889611be23784ad914612b644084ad93ea12b63b784ad820212b636d84ad829a12b601b855c88df2adc237c08508df2844237ca0b08df0264237c69b08df33fc237c48108df2854237c26508df317c237ccc908df321c237c01508df30d4237c69908df300c237c48308df169c237c36308df2e2c237c9ff08df253c237c79308df10b4237c44d08df0d0c237cc0f08df305c237c76708df304c237cc9708df2194237c84108df0f2c237c3af08df124c237cc2908df1d34237cc1508df324c237c83b08df218c237c86908df301c237c44b08df2fdc237cbf108df302c237cc2508df14a4237cc1f08df323c237c83308df2174237c86708df3024237cd4908df21ac237ca5508df27dc237c54908df280c237c4f508df393c237ce5f08df1db4237cdef08df2d84237c34508df0d2c237c51f08df1e3c237c52508df2144237c3d708df0c64237cc1908df3514237c31708df0894237c52708df327c237c99d13e9112e55b844b810a112e508844b8902112e50a844b84ca112e62f844b93fe112e4fe844b933a27d21e5cb1b13e909965788265963627d2121cab704870214121ca110487120c121c48104872854121c5a7048730ec121c9f7048726e4121c81304871b6c2ad416b94f626f204ccab70133021404cca11013305ac04cc4830133169c04cc09904871204121ca15048730ec121c9f7048726e4121c81304871b6c2ad41e597d207965f381e58bf217ea04ccab70133021404cca110133120c04cc5a70133120404cca1501332e1c04cc9f7013305ac04cc46f0133251404cc6db0133250c04ccbe50133282c04cc08d0133045404cc6cb0133171c04cc5bf013327d404ccc650133167c04cca0701331b1404cc68101331b2404cc03501332e0404cc7d30133282404cc7910133262c04cc98f0133121404cc26f0133054404cc24301330bec04cc217013317f404cc1e51509023655b808d810a0236508808d890602362d3808d8902023650a808d970e02364fb808d928a) (q (ReplayFast.packedGroup 6 0x4264fb8109956e042604281099422042624181098b4e04262408109942a04265058109813204264fd81098d320426005810984ca04265048109811a04263ab8109948a042651d810993ea0426028810994860426503810984c6042603b81098072042600f81099276042667f81098e6204262a48109990e04266bf810998be04264ff8109929e0426664810986c604265c581099aa2042660081099406042627a81099c9e042672f81098eda04266f78109986a04261fa810987e604261d8810986ca042636281098ffa04263f0810982d6042647c8109914a042640e810992da04263218109812e04263428109850604265b0810997a6042608481a1892a0f32046cab7011b0214046ca11011b1204046ca15011b002c046cc5f011b27fc046c099011b27ec046c9fd011b066c046c08d034319845dc408d956e0236042808d94220236240808d942a0236005808d98be02364ff808d93fa02360cd808d8b4e0236241808d93d20236505808d8132023604681a187be06861d781a084cb282c132c7c704cb205c0b541a193fe06864fd81a18d32068633b81a1886206864df81a1843206864c581a182ca068631981a194c60082046cab7011b0214046ca11011b1204046ca15011b002c046cc5f011b27fc046c9fd011b066c046c1d1011b01dc4fa400b8132002e4fd800b95e2002e562800b95e2002e55b800b810a002e508800b9416002e04c800b93f6002e34c800b8902002e50a800b8b4e002e005808d928602360d0808d93fa0236046826586b209965b2871a83432adc0d0c085034328440d0c5a7034302640d0c9fb034312040d0ca150343120c0d0ca0b03431a640d0ca3d034327fc0d0ca430343281c0d0c19b0343087c0d0c1a104cb0af4132c48d04cb0784132cc6d04cb086c132c62104cb1084132c35904cb0acc132c9bb04cb2e34132ca0904cb2074132c3eb0d09068655b81a1810a068650881a18b4e068604c81a193f6068624081a1942a068650581a18d32068651e81a1946e06862cf81a186b2068644d81a0823f27dc08fcab7023f021408fca11023f120c08fc481023f285408fca0b023f026408fc9fb023f1a6408fc93b023f33fc08fcc87023f30d408fcc01023f1cc408fcbf5023f303c08fcc17023f1d9c08fcc13023f325c08fc015023f332408fc865023f210408fca43023f354408fc9ff023f253c08fc793023f10b408fc44d023f2fc408fcc0b023f30ac08fc74d023f305408fcc93023f20ec08fc863023f21a408fcc07023f21fc08fc549023f281c08fca03023f13d408fce4f023f397c08fc76d023f37bc08fcb61023f099408fc345023f327c08fc34b023f20bc08fc51f023f217408fc867023f302408fcd49023f357c08fc001023f2f7c08fc3e3023f307408fcc1b023f2c3408fc287023f058408fc63f023f18cc08fc2f9023f298c08fc007146d002e005811f80ee27d2005cc8700172adc005c00b023f021408fca11023f282c08fc099023f27ec08fc699023f169c08fc677023f19bc08fc11f04f32d8413cc9f704f32bc413cc9ff04f3099413ccc9f04f309e4157c483055f1204157ca15055f2e1c157c1d1055f294c157c1a7055f26ec157c98b055f28ec157c2af05ff1b6c17fc85b05ff250417fc9c705ff27441a942af89020abe50a82af950a0abe30382af8dd20abe4e682af938a1de213cc16904f327dc13ccab704f3021413cca1104f3120c13cc48104f3285413cca0b04f3026413cc9fb04f31a6413cc93b04f333fc13cc73104f3152413cca4304f3300413cc4f504f3393c13cce5f04f31db413cc5a704f330d413cc0d304f3035413cc24704f3057c13ccb8b04f3297413cc81b04f3029c13cc58504f31e4413cc98b04f329ec13cc21504f328ec13cc7c104f318b413cc7f504f32ea42504265833609960e8826580ee27d208fcab7023f021408fca11023f169c08fc00b023f120408fca15023f120c08fc35b023f09e456b400b956e002e042800b9422002e04c800b93f6002e2d3800b93fa002e578800b9486002e6a8800b940e002e600800b89ea002e727800b8902002e241800b9cbe002e3b6800b942a002e4fb800b96c2002e005811f8336047e0e8811f80ee27d2005cb8700173284005c9fd0017321c005ca0b00171a64005cc35001727fc005ccc70017115c005c98f00170d6c005ca3d0017008c005cb2f00170acc005c81d001709e4005c00700171d9c005cb8b00172824005cd7f00170fac005c9f3001715bc005cc13001709ac005c44d0017325c005c34500170d0c005c83700170d2c005cc0f0017218c005c3d500172cdc005cc29001710ac005c74d00173054005cc9300173084005c85d00170cb4005c31b0017301c005cc090017002c08fcaaf19fd002e650800b802a002e663800b907a002e4ff800b88ae002e011800b8ece002e609800b992e002e41b800b90c6002e005811f90fe047e4fe811f9406047e6f7811f86ae047e18c811f913e047e60c8103944a0bfa04ccab70133021404cca110133120c04cc3cb0133169c04cc9b90133204c04ccb6101332b5c04ccab70133021404cca110133282c04cc09902071a6c081ccff02071204081ca1502070f2c081cc5f02073324081cc3502071a64081cc030207120c081c5a702070d8c081cb8b020727fc081c94f0207) (ReplayFast.packedGroup 6 0x28ac012ca6f1429003e046800f88ce003e643800f942a003e0af876c80032804000c9fb0003282c000c9ff00030234000c001001f0da4007c0d5001f034c007cbed001f2824007c555001f1354007c9f5001f281c007ca8b001f00e4007c051001f098c007c327001f007c007c00f004b1f4c012c855004b2024012c8131755003e503800f9412003e4ff800f8152003e152800f8d0a003e0078025804a04b60d2812d85ea04b6190812d859204b6155812d819e04b60338214804b2e6c012c21b004b0be4012c067004b0094096400199fe00066648001990e000600a8001980200064fd80018e6200061ea800193fe00064a780018f2600062a4800196c200061a28001885e00065f8800198160006615800187da000664b800190ca00064208001822a000650080018d3e000650580019cbe0006046800188ce000610f80018446000611980018482000664f8001942a00065948001906e00065018001911e000643180019aa20006084800190fe000632680019c9e00063b6800193ea00060858001986a00060ff8001889a00063e98001992600063fe8001905e0006452800190ba0006249800197f6000661280019a9200065a980019abe0006647800180020d5e3cc835790a20d5e43c83579a8a0d5e1ab875193de01ca1abcdef06ad19363268a1483ff04540ffc9fb03ff1a7c0ffca0b03ff27fc0ffc08d03ff088c0ffc23303ff09040ffca1503ff15540ffc4d503ff27d40ffc1ff0ea301cc3a8c2a90c9b19345b141ff80a207fe5f68a0880e7239c039c07303ff030c0ffc0c503ff0d8c0ffc59703ff2bc40ffca0903ff07440ffc1a5064101ce04b807383fe01ce3428073876201ca36fc9fd0dbf284436fc3c90dbf1b7c2eb438593fa0e1602c83848c6718cc500474d902e1d36504874d90361d3640e874d8db227d2366c9fb0d9b12d44f546c98ea21b263a787f48cc30f0c1aa405993fe01661e480588b6723ac2d9464d942a19364fe864d92aa1936499864d86ba19360d08c5a80b30f1c02cc68500b32e6c02cc059043518fe2d484728c671a5c45c45fd93ee17f640485fd902e17f640985fd941217f636d85fd8f86155a2fdc7d310a90b7e16f82fa89d316a4274c00309d117e64fb85f989aa15522d3c3cf05f1161636c89f48a6b2bc429ac3590a6b25ec204413182620e121f6cc1707d9008e01185348adf305c29a4343868630422a5c343181d0f565fa8c0e86970d2c1ea43ed87da304a29ac76718250fa61f48c14889b1d3460a442f885e1132294cbcf13f1147e3ab8a14889f113c50544f38d4e282a1bac37513f5139e53e8a4485530aa450843b389020eca19fc267067d038e071886c89671f9450542ff85fe282a225c44b13f512b653b8a10878b22fc4fb4297852e0f12250cc27142112564b48a10885b30e450043ff8fe627e2174c29d05d10fde5338a0087eb0ab45c243f3806a2bca1f5c7d30fa90c9e19383ea87c71a7c5eb435586aa28421efcaf10d990f2e3298bb6874f2bc41d342ff91420bfe47087fc811b282c046c2ff011b1a6c046c08d08d50d5e50383579aa20d5e1418ad0865b042c4fa408d92ae0236196808d85fe023604683579892002a196c08d065b002c196c483065b282c18dca1106371e5418dc9fb0637178418dc0fb0637109418dc0370aa90bfe00582ff811a0bfe50082ff85fe0c6e50a831b89020c6e505831b8f2a0c6e4fd831b81f60cb218cc8a514350bfe18c82ff85fe0c6e500831b89060c6e505831b93ee0c6e046831b80160c6e473831b8aaa0c6e3e1831b94120c6e3e3831b902e0c6e3ad831b934a216218cc2ff0633023418cc79514150bfe18c82ff86360bfe50082ff86ae0bfe04682ff98760bfe4fd82ff80160bfe0c682ff81f60bfe17f83cb93fa0f2e5d5837d93f60df6409837d8aaa0df642a837d806e25e217fc08d05ff0bfc1beca0906fb205c4dc435794020d5e4fd835780160d5e07d8357811a0cb6005832d93f60cb60c6832d8aaa0cb658c85e08637280418dc9fb0637002c18dc0fb0637023418dc4830637284418dca0b0637178418dc425063700dc2aa431991ce282a17fc00b05ff27ec17fc18d05ff120c17fca0b05ff239c17fc0fb05ff023417fc12505ff0bfc18cc3f306330ebc18ccc2f06332ecc18cca9d0633281427942ff811a0bfe3328870855f357c157ca551aa10a1e505828794220a1e3e5828791560a1e3c0828790ae0a1e4ea88ce84f30d6413ccbe50ffd07e63ba81f8848712e449241e7912206420d0ca15034314dc0d0c6db034312e4259416b834e05ae0ef835282cb28540b2c8ad06f9047e4378bfe821321a460340998d3624ea046c00b011b2bc4046c34f13e9021650580858f962db2005cab7001727dc005c08500172844005c48300171204005c5a700172854005ca0b00170264005c9fb0017290c005c6990017281c005c00b011b317c046c9ff011b0994046ca09011b0234084c5c70213090c084c677021310c4084c9b9021326fc084cb4302131b4c084c9fd02132074084c98b021322cc084c1af0213079c084c1e902132da4084c3eb02132ab4084ca6302130594084c217021327d4084c11302130f24010408d956e0236042808d94220236240808d942a0236005808d98be0236241808d8b4e02361b1808d971602360468109823e)))) (q (q (ReplayFast.packedGroup 6 0x2a2c04cc4d50133281c04cca0b0133003c04cc8e701330ebc04cc3b101332bc404cc6a101330264060c09f01830d8c060ca150183039c060c8e501832d64060c81d01832824060c64301831a14060c30101830efc09640a39416028e4fd80a3801e028e32989808023298c496400f92ae003e4fd800f9416003e00780118aaa00463e1801197da2822007ccff001f3324007c08d001f27fc007c001001f1464007cc9f001f321c007cc01001f27ec007c731001f0f54007c94f001f1e4c007c549001f2804007cb61001f0d14007c42f001f2fc4007cc0b001f30ac007c3ed001f325c007c837001f218c007c109001f0054007c83d001f2104007c259001f003c008c1fd0023306c008cc2500230fa4008cc93002320bc008c85d00232fec008cd49002321ac008ca0b0023088c008c23300231934008ce4f00232854008ca03002337bc008c8e70023397c008c467002330d4008cb530023323c008c79900232144008c87900233514008cd6100230044051c1cb01472bc4051c36301472e2c051cc4301471494051c3d70147149c051c22501470c5c3b6401199fe00466648011811a00464ff80118002004628c8011993e00466438011980200464fd80118e6200464a780118f2600462a48011940200465b08011868a0046217801197e20046605801184b20046007801183fa004660d8011984a004661a801196a6004664780118f320046428801190f200461ea8011985600461f68011992e004641b801190c600460848011802a004641e8011908200461f4801199260046417801190ba00465fd80119a9200464358011834600460d38011834a004650580118446004611980118c9a00467278011942a004672f801188ce00460dc80118aaa004626a801193ea004650380119aa20046089801186aa00461e180118ef200460d0801197da00461888011941200466bf801185161db2007c9fb001f282c007c8e7001f1a64007c1d5001f27d4007c10b001f27ec007c08d001f27fc007ca0b001f0004007ca01001f0964007c255001f0754007c115001f0744007caf1001f0044007c4d5001f088c007c519001f08cc007c64d001f393c007cb61001f034c007c0d5001f327c007ccff001f1524007c731001f3004007ce5f001f30d4007c363001f2e2c0074011844600464fd80118a3e28ea000c001002301dc4fa400193fe0006000801193fa00460cd801193f60046505801183a2004657880118022028e50880a3915a1782008c9ff00230004008c9fd0023066c008c1d100232bc4008c1d500230454008c9fb0023282c008c0110147239c051c69f014711b4051c24f00e5008610f85a2802327fc008c001002327f4008c19b00230744008c3b100230754008c0ed00232bc4008c11500231a7c008c9fb0023282c008c08d00232804008c9f70023170c008c21f00230354008c05900230e14008c1f5002301a4008c8e700230d8c008c13700231354008c9f50023281c008c03900230084008c42100232704008c81d0023205c008ca090023098c008c64300230244008c68500230044051c30101470304051c2d1054d0086473802193fa00864ff8021843e00860fa80218d3e008610b80218b92008610c802188f600861808021814600860528021942a00862ec80218042057e13283d8826f27ec09bc619026f0c6451c400192ae00060008137942204de4fd8137941604de45681378bc204de34f813795e204de3d9813791a604de31081378dd6156a000c9f700031a7c000c00108d5039e50a80e786d6039e1f080e78e36039e17c80e7883a29fa059c0e70f1900064fd80018aaa00064fa8001800202ce12780b3965202ce34f80b3941602ce059813795e204de0e58137869e04de08a81378e9a04de4c081378cde04de57381378e6604de39a813782d204de4be87f48167093c059cb290167282c059412d8bae04b65b18c3e8167027c059c36301672074059c81701670b5c4fa407386c63152000c00100e727ec039ca0b00e72fb4039ca0900e7155455e400193f6000634f8001941600064ff8001811a000608a8001800201ce1ac807381d201ce47380738c3201ce3108073911e01ce40680738f5e01ce2ef80738bda01ce4fa8073940e01ce3e980738f8e01ce5458073807201ce1b58073941201ce17c807380a201ce1318073801201ce0998073854e01ce17d807380e602ce1b480b3814a02ce5cd80b3834a02ce0dc80b3864202ce05b80b3816604b61aa812d914e04da039c69f00e7282c039c00100e70d64039c8e700e727ec039c11500e7223c039cd5100e733fc039ccc900e7321c039c01500e73004039c73100e70f54039c5b700e730d4039c56f00e7325c039c86500e72104039c0e900e727fc039c9f500e72a2c039ca0700e70dac039c2f900e72c34039cc2900e71134039cc9300e720ec039c86300e70424039c87f00e72804039c80d00e71f1c039ca0900e70144039c26300e71f4c039cdef00e71864039c03900e71ebc039c2a700e738c4039c54900e7397c039c08d00e7119c039c21f00e7088c039c23300e70904039cc9f00e72854039c64d00e701cc096ca03025b393c096c283025b02dc096cbbf025b351c096c355025b357c096caf1025b2d84096cbdf025b0d8c5c54001800204b608989f4804b088c012c233004b) (ReplayFast.packedGroup 6 0x2824057c7c30aa9008e34f80239402008e060802393fa008e61a802381da008e1208023825a008e01180af956227d2011cdef00472d84011ccff0047321c011c0010047115c011c023015f325c057c015015f0304057cca1015f20dc057c451015f2104057c9fd015f3004057c9fb015f397c057c08d015f2bc4057cb57015f0ec4057cb59015f2814057c363015f13ac057c813015f30c4057ca15015f2e2c057ca09015f09ac057c347015f1744057cc4d015f0d14057c54b015f0d2c057cc29015f302c057c44d015f3094057cc93015f2d4c057c82f015f323c057c449015f1e64057c109015f10a4057cbfb015f3524057c86b015f02cc057c0af026f2ab42aa40b393fa02ce50a80b3878202ce23380b38ee202ce1d780b3994202ce64380b389ee02ce57d80b3885602ce00780b390f202ce71880b3911e02ce72780b3940e02ce6a880b2825b0004096c69f025b0304096c9fd025b27ec096c08d025b0454096c7ab025b19dc096c9ef025b18dc096c12d026f282c09bc88f026f298c09bca07026f188409bc80d026f1ba409bc361026f27d409bc7d3026f222c09bca09026f01dc09bc1cf026f044c09bc263026f074409bc13702bf26fc0afc9bb02bf24c40afc81d02bf0d540afc133169104de4578bc4825b27f4096caf1025b2d5c096c3b1025b070c096c1b9025b2d64096ca05025b0d8c096c81d025b30b450a40ed800203b653a80ed942a03b613e80ed80ee27d2060c0c101db27ec076c6991415030600080c1818203b6394876881830304076c8e7141503064fd80c1818203b64fa80ed869e03b62fe8b5681830304076c0ed025b2ac44fa40ed818203b600080ed887203b64fd80ed93ee03b657880ed96ae03b627580ed902603b650480ed8db603b64fa80ed80a203b6556855681830004060c9fb01832804060c08d01830304076c9f701db0964076c7b701db0454076c66f01db1eac076c67701db18d4076c62901db18dc076c9f501db01dc076c0f901db044c076c0ed025b0744096c1a7025b077c096ca0b025b298c096ca3b025b2d04096c4d1025b1354096c5ed025b12d4096ca07025b1ff4096c6e9025b0d84096c7c1025b1c5c096c53b025b1de4096c3c3025b0d54096c64d025b24fc096c931025b0e94096c90b025b0d8c096c90f025b144c28740ed93ea03b633b80ed8c6e03b631a80ed8f5603b633780ed887203b64fd80ed8f6e03b657880ed96ae03b624f80ed86c603b64f480ed89d603b640980ed83e603b638680ed941203b636d80ed940e03b613180ed8dfa03b625a80ed941603b653180ed947603b644080ed89a203b61d080ed8a2a143a060cb290181004600889fa81830304076c9f701db03b4096cab113e903b600080ed887203b65ab80ed902603b636d80ed95e203b627580ed941203b64fd80ed93ea03b602880ed955a1562073c81d0b0903064fb80c18182039e08589f4818327ec060c11501832804060c00101830234060c439018327bc060c66f01831eac060c677018305a4060c629018318dc060c9f5018301dc060c0f90183044c060ca0b0183223c060ca63018328ec060ca0701832034060c36101831ba4060c6a5018300e4060c7c101832824060c71701830c9c060c263018314ec060c7430183007c060c0ed01830744060c04101830304073c24101cf039c096c81d025b206c096c853025b225405e40e79376039e1ad80e78f22039e38980e7942a039e18580e7874a18fa060c1d10183069c060c08d01830da4060ca530183039c060c1df018326e4060ca5701830304096c84f0ef103b65ab80ed893e03b642980ed8e260c2a073ca0101cf0744073c1a701cf0234073c36901cf294c073c7b701cf077c073c9b901cf0304073c40901cf0f0c073c16b01cf1de4073c9410db5030649880c1896a29e2048c59f0123262c14440018002024604880c193fe03064fe80c1922e27d2051c8091755024604880a395e2028e00080a3963627d204cc39d156902465058091813e0246404809190262eaa039c5a910b501365f68a08801f29fc39f400193f60006505800193fe00060078001942200064568001800201364fe804d83360136508804d8bc201364ab835c800327fc000c001009b003c026c9fb009b282c026ca11009b22b4026c04d00e71a84039c95700e7145c3b4404d811a0136500804d8a32013612c804d844601364fe804d86f62852007c00f13ed00be1ac802f915a1002007c957001f27fc007ca0b001f27ec007c08d001f0004007c00f005f27f4017c519005f1a84017c021005f066c017c4f7005f0744017c115005f03b4017caf1005f0ec4017c385005f0cb4017c04d005f04dc017c46d005f1354017c8e7005f01cc017c09f005f27d4017ca07005f2d64017c5c5005f19dc017c8e5005f0354017c0d3005f2074017c217005f1724017c219005f2824017c301005f0244017c3d9005d003e4ab800f93f6003e2aa800f93ea003e051800f9416003e00780998d420266000809991ce02664ff8099811a026604c80c183a203060e580c1869e03060d380c18336030608a80c191ee030633780c18cee030639980c18e6a03060b480c18fea03063e080c190aa030630f80c19012030640980c18c0e03064ae8b448133023404cc0a3013327fc04cc9fb0133155404cc9f50133)) (q (ReplayFast.packedGroup 6 0x33650480cd83aa033634080cd83c629fa011c023019b140c066c03513e9008e4fe80238046033646780cd833a119203dc399060d0086010807b820227d2010c02100f72c6c4fa4021804201ee000807b941601ee1d6807b95e201ee341807b904e01ee1dc807b876e01ee2d7807b940e01ee34d807b915a01ee4fe807b8b2a01ee3b4807b917601ee483807b8cfa01ee346807b8a0601ee01b807b848a01ee4fe807b95762522010ca0b0043008403dc10113e900864fe802180020086066802193fe0086370802183360086332802180f600865788021875a00862e680218aaa00861f1802180421d4a066c0cd01db2c6c4fa40cd8002033604680cd95e203361d680cd876e033641380cd8d0603362d780cd9142033650380cd8d36033632480cd8b2a03363b480cd942a03363db80cd88ee033606680ed8aa61a02066ca09167903062f8800e8047233c011c3c3004729fc37440018002008e01180c1963627d2051c66f014719cc051c2d3098d000657880018146000600080c189d6030650480c18046030661e80c1940e2cf2000c0010183239c50540018146000600080c18d36282a000c00108d902be28d8be48003028c000ca1100030004057c0af01830234060c02301832f24060c40901832bfc060cacb0ed102be57880af86c602be50880af876202be00080af96ae02be04680af814602be50280af942a02be5da80af941202be40e80af96b202be05780c18046030606080cd8492033607680cd93fa03361e080cd8b62033650580cd8d3603365f280cd892a033604a80cd819a04b64fa80f780ee190a076c0a301db0004076c72901db1da4076c69b1415030605180c1811a030612e80c18ca603063b480c18d36282a057c001015f028c057ca11015f0234057c69f015f02bc060c0e701832bfc3b440af941602be50880af814602be12780af95e202be5ab80af91ca02be1b180af903a02be50480af8db227d2051c0a3015f239c50540a38046028e05180af963627d2051c001014702bc051c0b30147008c051caf1014726e4051ca05014713ac051ca1501472824051c0a3018327f4060c08f01831a7c060c0850183281c59e40b3902602ce49989b8815f2c74057c0c1015f27f4057ca11015f008c057c08d015f02bc059c09b0167127c059cb1b13e902be01180af815e02ce58d89f4815f0304057c001015f0234057c023015f2804057c9fd015f2844057c7ad015f03b4057c0af0167205c059c24101671a7c059caf101670ebc059c49f01672814059ca1501670f04059c0b301ef046458b40ed942203b65ab80ed86b603b63a5840881830304076c8e71415030601180c1818203b657880ed963627d2060c9b90183204c05140b3941202ce04680b3978a02ce31280b3940e2cf2057c0af016701dc4fa40af804602be59480af816602be57880ae8167072c50640af937202be1b180af89d602be40e80af941202be2d68bba8047008c057c9fb015f282c057cc47015f27dc057ca09015f1f0c2aa408f9402023e046808f84560962011c9fb0047282c011c69900470004011c8e70047008c047ca11011f22b4047c5e1011f27d4047caf1011f24c4047c077011f2274047c1150395008e4fd80238046023e505808f8d42023e45c808f811e02be05780b3869e27d2047c0af011f023c059c023016727ec059c0c10167282c059c6a101670004059c9fd01670234059c8e701672b14059c67701671eac059c635016718a4059c6370167298c059caaf01672854059c22b016727dc059c8f701671ffc059c72d0167187c3fa40af941602be05780b395e202ce47280b3941202ce4fd80b393ee02ce3e18554815f2bc4057c023015f27ec057c0c1015f282c057c6a1015f0004057c9fd015f0234057c8e7015f1c84057c9e9015f2814057cb59015f264c057ca15015f0f04057c769015f1c0c057c677015f172c057c5bb015f298c057c5db0dd1023e011808f93f6023e060808f9416023e350808f93fa023e059808f815e023e45c808f81ee023e000808f811a023e127808f9652023e04780ed937603b64ab80ba811f223c047ca07011f263c047c08f01db2854076cb7701db1cfc076c3c101db2824076c10d178902be01180af93f602be50580af8d4202be05788b881cf0d54073c40901cf12a450340af818202be01180af941602be47380af816602be4fd80af8d4202be00080af93fa02be04680af848a02be12780af958a02be33780af8f5602be05780e794a6039e03b89f4815f239c057c9b9015f26ec057c35b015f02bc073c79101cf2854073c93101cf0f04073c5db0e7d02ce01180b393f602ce50580b395e202ce47380b386c602ce31980b395e202ce04f80b391ca02ce50480b3849e039a011cb290047008c4fb408f8d3e023e4c7808e815f1a7c057c35b011f2854047c3c1011f223c047c355140d008e50080238182008e4fe8023811a008e011808f8136023e12c808f8182023e4fe808f8456023e50a808f93f6023e000808f965e023e4f4808f86b6023e24f808f8566023e562808f9412023e4ab808f811e02be34c8a0a811f2d0c047c81d011f27ec047c08d011f0744047c0bd011f0774047c22d011f14d4047c08f015f1864057c327154d008e01180af93f602be0b780af815e02ce4ab81ca815f2bc4057c4eb015f) (q (ReplayFast.packedGroup 6 0x6e038801b8f3e006e00d80cb8642032e3fc80cb800a032e00680cb961e032e5d580cb8fa6032e4fe80cb8592032e3ba80cb81960342141c00105072514141c9430507239c141cc6505072854141c3b3050727f4141c6a7050720245d5427d8d3611aa135c26b04fb27dc13ec00104fb239c13ec69b04fb19dc13ec66f04fb251413ec51d04fb07ec13ec55b04fb155413ec17d04fb051c13ec13b04fb187c13ec97d04fb1f0413ec35904fb26d413ec85704fb31cc13ec83f04fb27f413ec3b3142909ae34d846a84cb176c312424995e2092649a840084671f2c587422d835e27fa105c7c70417235c105c2eb0d8907fe0c382f683e726e40f9c9c303e7104c22a41e3903a078e22389b881e31004078c0f1080d077e0f98a0683b3063427741d585b61fb20e7c0370aa9070e3b684f482d70d2427a41378ee213d2074c6b913fd02365f8834280b727d402dc101029900660208018807f27f401fc2bb1361008626a8021804200fe2e5803f8b7600fe25a803f916a1872010c61900431eac45a4001826e000600080218d32282a000c001004301dc4fa4001807e000609b800180020086010805b9422016e1d6805b8396016e02d808d81d20236046815f86b2057e475815f81da057e1b58a2c81db057c17c408d80020236010808d942202361d6808d826e023604680ed81da05ae1aa816b82d6281a076c13701db03b40e1c08d038700040e1c021038728440e1c3ad038711540e1c03f0387072c0e1c0e90387016c0e1cac5038703c40e1c2f9038704fc0e1c3590387282c0e1c361038705ac0e1c8e7038728240e1ca0703872d0c14a416b941605ae473888e82bf0e4c63340ed800203b601f80ed86b203b619580ed86c2282204bc5f3141501360cf8b66807f282c01fc957007f023401fc001007f008401fca11007f0eb401fc8e7007f04dc01fc699007f2b1401fc401007f0cc401fc409007f02ac01fc15f007f072c01fc1d1007f016c01fc16b007f27dc01fc04d007f27f401fc1b9007f281c01fc303007f00fc04bc2f5012f03b404bc9f7012f06e404bca07012f0cc404bc097038710640e1cbed038711540e1ca09038703ac0e1c12d03870be40e1c121038727d40e1c2630387190c0e1c81b03871e9c0e1c5fb038700e415240ed811a03b600080ed804203b650880ed875a03b647380ed866203b64ff80ed93ea03b608980ed97da03b634c80ed93fa03b61e180ed941203b609680ed85f203b618a80ed877a03b650a80ed8e8a03b626b80ed924603b65f080ed8df203b641c80ec837313540dcc8b10c3100fe4fb803f834a00fe01f81b993fe06e633781b980a606e605e81b98b1206e633b81b992fa06e62ad81b98c522ea2026c001009b0084026ca11009b0eb4026c08d009b1004026c05b009b0744026c1cb009b239c026c137009b1a64026c331009b02ac026c409009b067c026c3c7009b06e4026c2f5009b27d4026c113009b013417c41b9860606e64478a0682d700040b5c02102d728440b5c3ad02d70d3c4fa415f8002057e010815f9422057e1d6815f963627d209bc001026f008409bca11026f0eb409bc9fb026f2c6c4fa404d809a04b61c9841481db250463a40cd942a03362d480cd85ea0336207847880430084066c9fb019b282c066c699019b0084066c9fb019b282c066c8ad019b27dc066c001019b209c066c331019b255c066c81f019b0744066c115019b16dc066c619019b1884066c9f5019b130c066c4d1019b0d84066c8e7019b1cfc066c61f019b0824066c0cd01db27f4076ca8701db04b4076c0ed026f04dc0afc66f02bf0f142cc4137941204de473813793ea04de3218137841604be33b812f8cde04be177812f82d204be323812f8a1e04be289864a825b27f4096c4d1025b130c096c9ff01db19dc076c3c515c103364fd80cd9416033645680cd92ae033640f80cd904e03360e880cd822a03364fa80cd8226033619880cd8b6e033647380cd8ffa03363e980cd9412033602880cd8d0e033650380cd84c6033609980cd8c32033630f80cd8e7e033631080cd8336033606680ed8dda156a066c9ff019b27ec066c12f019b0824066c2e5019b282c066c8e7019b1344066c4c3019b19dc066c66f019b0784066c635019b2b84066c5ff019b1804066c513019b143c066c589019b156c066c1b310b500864fb80218042033650580cd819a03b641480ed900e03b640880ed8db6156a066c0cd01db2c6c4fa40cd8002033657880cd875a033650580cd8b5e033650480cd940e2cf2047c69b15710086010808f963627d2010c021011f000421b40218042023e08089f480430084047c1cb12ad00865058021800200864138021915a0082011ca150047169c53f402180020086046802193fa00860108023875a008e57880239402008e011808f8d3e023e347808f811e033650a80cd9542033650380cd8aee03360ec80cd83aa033603b89f48047239c011c023019b0004066c3ad019b2bc4066c951019b0214066ca07019b27f4066c9f5019b2cf4066c077019b245c066ca09019b0754066c7c7019b252c066c681019b069c066c2ff0705008e0008023811a008e4738023810a008e5038023876e008e1d6802395e2008e01080239402008e4fe8023942a008e11580238046033608c80cd93ea033659e80cd80ee) (ReplayFast.packedGroup 6 0x239c02dc01b00b7284402dc05b017702ec068c93501a30004068c69b01a31b4c068c31b01a31ac4068cc610ced02ee02d80bb800202ee00d80bb942202ee49a80bb91ce02ee34d80bb8da602ee18d80bb8cde02ee33b80bb8a3a02ee0fd80bb83d204ea038c05300e305dc337405b8d3611aa00dc3810037006c02dc00b00b7239c02dc69b00b7016c038c25300e31204038c48300e302ec038ca1500e326ec038c09f00e31b1c3b4405b8d3611aa017c59f07f5006e4ab801b8002006e34d801b93ee006e00d802f80b600be4fd802f8b8e00be253802f940e00be473802f80e200be068802f8aaa00be4fa802f8b8a00be01780eb81d603ce1ac80f386d603ce1b880f381f203ce3fe80f386c203ce17c80f38fa603ce4f88a08805f00e4017c365005f03ac017c1c7005f00bc40740eb8b8e03ae36980eb834e03ae0eb80eb955603ae1d68b5080e30004038c01b00e31a6c038c07101d727dc075c05b01d727ec075c5c701d71b4c075c1a701d7129c075ca0701d71474075c3cb01d7239c075c30301d7156c075c16301d71554075c97301d706c4075c14701d71b54075ca0901d71344075c9f501d727f4075cb4301d7098c075caab01d71f0c075ca9301d7044c075c1c701d719bc075c16901d707ec075c6ff01d70164075ca1901d70d54075c8ad0c3d016e038805a817f13ec581405b91ce016e057805b93ee016e4b5805b8472016e0b1805b9412016e02d80bf940e2cf202dcc3700b501c64fb8071800201c605f807193f601c62e3807180e203ae00d80eb91ce03ae34d80eb894e03ae2ca80eb8da603ae50380eb96f203ae0d380eb93de03ae06880eb835e03ae2d680eb86c603ae40d80eb875a03ae0f980eb805e03ae0eb80eb81d603ce4fa80f38efa03ce07c80f38ffa03ce0af80f2835f01dc4fa40bf80e202fe00d80bf91ce02fe34d80bf800202fe05780bf8b2a02fe28e80bf8ca602fe12e80bf817e06be4fa81af81a206be0d7820b9036082e4e1820b84ca082e503820b9882082e10586c484cb239c132c00104cb1f2c132c625041719d40ecc2eb094506be34d81af8b2a06be28e81af8ca606be48e81af81ba06be03b85ac81bb000406ec05301bb014406ec5c105b9034640e80d18662027a05fc001017f165405fc51d017f194c05fc25d017f247405fc8e7017f006c05fc6d3017f2b9c05fc0d1017f07a405fc1fb017f1a6c05fc66f017f000405fc6d3017f147405fc13b0b29023e0f487e280e327dc038c071011f0004047c9fb011f171c047c01b011f239c047c4a7011f058c047c595011f1b4c047ca07011f2824047c51d011f255c047c1a7011f0c04047c303011f194c047cb79011f1554047c7c3011f0344047c459011f085c047c791138501c6038808f8036023e473808f8d36023e000808f815e023e2ca808f8586023e28e808f811e02fe50a80bf8ca602fe57f80bf93fa02fe27780bf83b202fe06880bf822a02fe2ea80bf8b7e02fe4fa80bf847202fe0d780bf940e02fe18080bf82c602fe50480bf84c602fe5d280bf80a202fe3d880bf8f3e02fe19080bf95f202fe06e80bf859202fe52880be835f09940d7c0851865034636980d18dfe2b9a038c0d100e327fc038c01b00e3239c038c69b00e30004038c59500e31474038c65300e30974038c1af00e31754038c5bf00e327d4038c26b00e3281c038c7cb00e31894038cc6500e30b74038c67500e32854038c05300e3128c038c2eb00e3082c038c72100e3270c038ca0900e31044038ca3f00e3206c038c47500e3024c038c0710ff109ae5f6826b967a28220d7c001035f14740d7c595035f239c0d7c69b035f1b4c0d7c66f035f19dc0d7c1e9035f07ec09dc6530277155409dc55b027705f409dc147027704ec0d7c0cb035f1f040d7c9010d89032e0d880cb93fe032e0d780cb8daa032e0c380cb8eaa032e1c780cb884e1d6200dc9f70037000400dc69b0037239c00dc9350037006c065c0cb04d727ec135c5c704d7250c135c24904d70d64135c71b04d709ac4f6401b84f2006e00d827d800209f613e828393ee0a0e4fd8283894e0a0e161828396ea0a0e5038283942a0a0e4fe828394ae0eca13ec01b04fb000413ec93504fb2bc413ec8e704fb1a6c13ec0af04fb102413ecaff0ed109e634d846a84d70004135c9fb04d7171c135c69b04d70d64135c27904d70d84135c7c31411032e57880ca8037006c135c8e704d70344135c96b04d727dc135c16304d71554135ca0904d709ac13eca0704fb09f4141c7c313f509f65048b3c84d70004135c9f704d71554135cc3704d7129c135c0fb04d71364135c0af029903464fb80d181a209ae0b1826b941209ae28e826b8ca609ae2aa826b923a09ae3e189fa81a31a6c235401b8036034600080d184d603462e380d193f6034649a80d195e2034647380d18d36032e3da80cb87be2ce200dc001003709ac00dc5c7003727ec00dc1150037006c065c96b01972f24065c2390299006e4fb801b8002006e135801b93ea006e2e3801b93f6006e2df801b822a006e4ff801b926a006e4a2801b95e2006e473801b8d36006e13e801b815e006e28e801b8472006e055801b82a2006e329801b829a006e034801b8326006e141801b940e006e181801b8ab6006e5f6801b8d0a006e504801b80a2006e554801b84c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4664fc8119903a04660008119926a046622c8119803604662ac8119831a046607d811991ce046620a81198a9e046662381199412046640981199012046611c811997560466212811982aa04660a6811993fa04662f0811982320506622814187f205061b6814193d2050654e8141828211522acc9f90ab327ec2a7cc470a9f27dc2a7ca090a9f1f0c2aa43fd8a9e0ff61fe855988fe156650a8559890615664fc85599036156647385599386156654b8b248aaf22b42abc9fb0aaf03ec2abc1cf0849153e1fe854f93f2153e40d854f91ce26e222cc3fd08b327e422cc1e908b3120422cc47f08b3206c22cc9b908b3178422cc91b10a907a61fe81e993f207a640d81e983d2116647384599372116624185e083d3225c0f4c8a103d30ff40f4c9f903d328540f4c8e703d311640f4c2fb03d322ac0f4ca0703d322b40f4c9fb03d30d640f4c54f03d3128c0f4c6d303d307a42abcae70aaf27d42abc1010aaf00d40a6454f93f6153e0c6854f93f6153e07d854f86b2153e0a6854f806a27d222cc98b08b3206c4e143fd80160ff622c83fd93f60ff60c683fd81f60ff62aa83fd84720ff60a683fd88f60ff61fe85e088b3002c22ccc4708b3155422cc9f708b31f0c50440918bbe024604884b4885f0d1c217cc4d085f10bc22cc4591715147e3d882f48a3727e428bc81b118d14561b5851586e2126a14fca07053f098c14fc29f0a2b1f4c63843ff8f8e0ffe40b885481bb27ec06ec18d01b909e61ff8279865609e2287c39f0a1d144e61b89f68a1f2fb4504450986aa14265d38a06850f2804143c255050f0a1c12d445988b20d1227fc7c10d1113f645684f792aa13de5528be289eb10ac50444ef941213be1cf895889d702dc153413193fa04c61e3813089af0a3c4614495806e12564b989fa89272804249c22b04b1122e4998b9886f30de428642e985d216f223dc03708f70d6423dc617029911e6476847998b20bea23bc69b141511b64fc846d90322152235c9f908d71664463446793462852232c9010bd50a1e143846594d611965788465891627e2143c28708cb2bc4232ca4f08cb2854232ca1108cb2554234428793fa0a1e578828793f20a1e2328287887e0a1e220828794160a1e143846682072824081cd7f0205119e42a84678d4e119e50384678fd2231a143c9fd050f087c143c9f9050f2bc4143c465050f293c143ca0b050f120c143c441050f10fc143c7b7050f0a1c233ca1108cf2854233c27508cf20e4233c65108cf254c233c59d08cf245446f428793f20a1e5788287942a0a1e2338287850e11ae503846b93fe11ae405846b902a11ae505846b8f9e11ae4a8846b88d611b6360846d898e2f0a235caf108d7282c235c9f908d72054235c7cf08d72844235c8a108d728a4235c7e90b25119e4058467902a119e5058467942a119e46a846791c6119e233846b92a21b02233ca1108cf2854233c83908cf1944233c95308cf244446f44659036265a22ccb7308b3260c5b844579266115e41189b888a32054353444793f2111e46d8447902a0fb221cca1108730db421ccb0705f110de50584378f8e2f1a215c31f08a910a600d8429961e27e2213c399151d0b4e3538a0a831327fc0c4c18905a71f7c169c7cf05a5108600d8b22883b1dec0a64415940210560c6825887f70c9417a43ed93f20fb617b83ed90162b921f0c76b14210f560d381d287971f1c5ad43a194220e862ad83a197560e8637283a1926613b21c7c4d516dd0e260b388da870b27dc1c2c4f9070b2ea459a43838d2e1412114ca070453282c114c65904532304114c65504532b84114c0a30453131c114c7bf04530b6c114c523045308a43ce4381962a072a1bdc35906f71c6c1bdc2270ff90da651881d086bb0d241aec6a303ad0c263e683098a020c2218cc9fd063322cc18c435793b227fa1a7c9fb069f226c1a7ca63069f12741a7c1e10c450d261d6834980360d264fc834995e20d2640d8349813e282a1a1ca0b068729b41a1c8a30ec50cb6125832d84ea2b92093cb13024f2984093c9fd024f049c4fd431b90461fda157cd49055d0c665f789fc862f2c8418bc16711890c2e3b0830b92762a32008c9fb002316ec008c5cb0021078e57881e2860f239c4b742ff8e5e1da2178c29d05e30aec178c2bd14e50bbe348830c85af0a342ad42d38d6614c2168c7cb14150b0e1e184cc852b04ec4ff428b807227d2141c9fd050727dc141c5410507157c141c1490df909f61e38bfc80f301e428442798a121a12135c9ff04d706b45ed401b8036282a132c4b910ad0986585896484a71e44129c4611379090e1e182438d66090e354824387122c4207bc81d01ef205c07bc81b01ef03dc504420b92ae1ea20f9ca3513ed020e4fe80838106153a0e3c8f9189d06be4e88a1482ef1ab44fe416384c213f20afc6030ded04ee50a813b8d6204ee359824281e72854079c3c10bb503ae1ac80eb8fa61ff206ec9fb01bb03f45c040d18822115205dc61101771f14374405b8f22016e20889be8037000400dc05b003727d400dc5c7003727ec00dc5bf0037045400dc01b0177284405dc9350177239c05dc69b017716bc05dca07017700d405dc07701772e9405dca09017721dc05dc7c70177205c05dc4ff017702ec068ca2705e102ee4fa80bb809e037202dc00100b7) (ReplayFast.packedGroup 6 0x1a8c043c421010f2bac043c3f9010f2854043c1a9010f1404043c55b010f1554043cb25010f25f4043c147010f16a4043c2d7010f0a64043c849010f11bc043c4e11099012e00d804b93f2012e08a804b8b8e012e4fa804b8692012e0e5804b83a6012e03e804b80ea012e0d3804b93ee012e1fc804b83e6012e3b4804b940e012e351804b942a012e025808786aa021e1e180878782021e0af808793fa021e39980879752021e214808784422c92025c4210097006c025c9f900972e64025c555009724cc025cb2500971834025c9c300972624025c5a916a9004e50580139422004e00d801393f2004e08a801384a2004e34f801391ce004e2108013894a004e4e180138a7e004e50380138ed2004e2a780138bf6004e2f0801388d2004e59280138796004e1ac8013915a004e5aa80139392004e504801393f6004e50a801393ea004e0c980138316004e0e780138672004e19b801384c6004e2818013854a004e009804b942e012e043804b8096155e04985578f6216a22a7ca110a9f17842a7c8ad0a9f27ec2a7c3590a9f10a42a7cc4113e914fe508853f915614fe3e58802894b2844252c01b094b24cc5cc4019806200621c5c22b0717088c0fb4329851a2eaa148c8ad012d0a3642a828d8522215a062c9ad0e45030e02980c3818a030e061828d8656129203cc32900f107de50581f7851a07de00081f793fa07de4ff81f78d5207de36981f7928a07de00081f793fe07de35481f78ab607de5d581f7901207da172c69f05cb0634172c88f13f50afe4fb82bf89aa1552028c051057f006c500415f82be157a158c9fd056327fc158c6a905630e2c158c2e509450a364fe828d8a7e0a362ad828d892e0a3642a828d90ae0a3614684fa824f0ac4093c2bf024d152e4ff854b8e8a2cfa29fc0010a7f282c29fc7cb0a7f1f1c29fca070a7f282429fc5c70a7f2cf44fd42298cae08a2294c4db0a5102ee05d8a0a86131a7418441c7838e282a272c4770a09136e40d89b8892b006c24ac9f9092b206c2c8446f93ea11be4fd846f940e11be01a84da8477285411dc9fd047727fc11dc74504750e46504839193ea0e461398390804300844fd40e78d3e039a14ec4e51429062612581888177182c05d412d863e04b201fc29d007d06e60dc89fa867f11bc4fd40e384620cfa070c0e101c5026e00d809a87070e0c500407191d601c218bc01b062d0fe600d8b2085d304ac0a842e585ca297a0fbc9f703ef14ec0fbc55503ef051c0fbc85503ef25f40fbc7d10af105062a581419586023208cc9fb023315dc08cc14d0233017c1ee408793ea021e02587e680d3155c2f0405180a201a6034808793c6021e5d380879412021e5038b3c80a301a4028c08700a32824028c05102332e9c503408780d2021e412882880a3239c028c9fb00a322b4028c00100a324d4028c98900a301a4028c9f700a327d4028c55500a3156c028c81b00a326e4028c33100a32fb4028c69900a3098c028c051010f27ec043c8ad010f1ff4043c7d3010f04cc043c73f010f021c08cc001023324d408cc459023301a408cc4ef02330e6408cc43b0233174c08cc58902332afc08ccaad0233270c08cc6eb023303e408cc9c5023327f408cc8b30045021e62b82c080d327e4034c00100d3006c034c93500d31164034c11900d301a4043c8d1010f270c043ca2b010f0bac043c259010f1a7c043c08702831cfc4fd408793f2021e62380879412021e08c80878d4e021e5038b3c80d327e4034c11900d31a9c034ca0700d3311c034ca0900d32cf4034c14100d327e4034c00100d3156c034c11900d32154034c7d300d31a9c034ca0700d3311c034ca0900d324d4034c45900d3006c034c9fb00d322b4034c98900d327d4034c05100d30ba4034c9fd00d301a4043c259010f026c043ca47010f270c043c3310b6501a64fe8069941201a6000806993f601a64fa806980a201a61318069878601a64fb80698bc201a62aa8069892a01a62ad806981a601a606a80698d3e01a6120806987f201a636980698c4201a603b8069834e01a60fb80698bc601a62f38069864e01a600f8069978201a60348087801a021e043853f8642119e15582c887f31a7c1fcca0907f327d41fcc05107f3098c1fcc00107f304541fcc5bd07f3005c1fcc2e307f302c41fcc5b30dd10ba636e82e98de20ba637282e985d21b4a0a0c9f9028300040a0c935028311640a0c01b028304640a0c2570283239c0a0c9c3028322cc0a0c9fd028305041fcc9ff07f3263c1fcca1507f314f41fcca2b07f309541fcc69f07f30fe4233c4a30da50fe644b83f992b60fe637483f985ca16aa0a0c01b02832bd4000411993f204660008119926a046622c811982320506473814182820fe634f83f987f2119e4fd8467915a119e2e984678b8e119e3be846795ce119e310846782d2119e0f78467838a119e12084678c3e119e4fb84679312119e3fa84678786119e1e284678ab6119e36984678a7e178a0e2c053038b20740e2c001038b1afc0e2ca3f038b28240e2c1c508cf2ab44fb43f993f20fe600083f9926a0fe622c83f982820fe634f83f991ce0fe640b83f9810a0fe650483f9940e2cf20a0c01b028300040a0c25902831edc0a0c4bd0283204c0a0c8090283156c0a0cbab028327f40a0c493028322cc0a0c7df08cd)) (q (ReplayFast.packedGroup 6 0x27fc0acc00115c9046e49a811b9266030208bc4e51401044650081118446044623f8258818300045cc4069884201a623b80698a0a01a6060806980d22842060c47701831414060c7690183006c060c8db01832e9c060ca0701830444060c0c1022f27fc08bc707022f239c4e1411181ba27d2060c30b018311dc060c7690183006c060c50501830304088c9fd02232e9c088c8c70223014c088c0130223239c088c9b90223270c088c9f50223044408bc50f02f1044650381118222045e3c881178906045e28a81178936045e2148117964a045e4b9811793a2045e29f8117822e08d2060c0c1023710841b740c18842030623b80c18a0a0306060811b80d22842060c47701831da4060c7290183194c060c25301830564060c0c1023727ec08dc3490237046c185c10b13e9046e5d3811b940e046e23b811b8a0a046e3b4811b8e52046e4ff811b9276046e50a811b8026046e185811b84a6046e329811b91ce046e4dc811b93ea046e088811b82360e561aa83958a1e0e561de8a0e823722b408dc00f02370f0c4c440c188ee030628280c18ed2030639480c193fe030649d80c1942a030600980c18ca6030607d80c1974e030621080c1940e030612980c182b203062ab80c191ce03064dc80c188fe0306060811b872a046e1a4811b86ee046e06f811b823615661de855982a6156600784088aaf10841b7c05306df006c46340c18b5e030650380c19422030600980c191ce03061ca80c181be03061b780c1823603060608152872b0e542abc1790aaf056c2abc49b0aaf27d42abc3dd0aaf0edc56041658906059623f816582ca2842098c9fd026304c42abc3c70aaf18842abc8ad06a90c16332830583a60c160d386fa81b70c1406dc0db01ad153e605854f981a153e601854f8e62310a29fca070a7f1f4c29fc7a50a7f1f6c15244e393f6138e0a884e3806e1552260c5bb0f5511a61e18469878211a2252c6a907a9125601b85548743014450543398742097619c825c87b71d7427143a19166270a1aeca0106bb063412c434f8d3e0d3e505834f810a239a19cc01304ad0bb612b82ed8f6e0bb611182ed8b860bb650a82ed812227f2057ca0b015f1f04057c0af09810a5e3038554845b1ad411640138026282a0a5c9fb02971fd40a5ca190297188c0a5c14b0ac109464a28b98849f1064215424593ee09164fd8245943209163fa824598ba188a117c461045f27f4117c3c7045f0f24117caff045f27fc117c411045f2854117c907045f22ec117cb15045f0bb41ae417b8e6a05ee39e8afc82db1f040b6c92f015f08bc42c40878036021e4fc80878842021e47380878852021e42d808792fa021e3e88087836a021e2cc80879432021e33d808782f6163a009c013010f021c057c0af02db05b4122c69f048b1da4122c421048b27ec122c251048b1254122c317048b06a4122c97d048b27dc122c245049f1fd42aa42458e66091610382458e7609164fe82458c42091650a8245878214d20b6c69f02db1da40b6c9fb02db28440b6c8ad02db20040b6c62102db05240b6c20702db006c0b6c42102db12540b6c1a902db25f423540af810e02be4fd80af815e05b6508816d915a1782057c421015f027c057c8e7015f270c057c413015f006c057c9f9015f1a7c057c769015f004c057c251015f0914057c0af02db19dc0b6c67b02db05b4127c173049f142c127ca09049f2c0c127c455049f236c127c325049f1c1c127c9ff049f0854127c67f049f0864127c09d049f1a8c127cbcb049f01cc50a40af884202be47380af938602be04380af802602be12880af849e02be34f80af884202be00d80af8ed202be4fb80af815e0a5e4be8297862e0a5e179829780360a5e3b4829783f60a5e210829791ce0a5e4fd8297918e0a5e32e82978fea0a5e1a78b7e815f06a446d40878026021e12280878d3e021e0c680879416021e00d8087943a021e4fc80878cde021e33b808789f2021e4fa80878842021e3b4808783f6021e19c8087813e021e4e180878e06021e4ff8087852e021e1a48087815e021e08080878742021e332808794e2021e563808793fa021e04383db8e6a0f6e4be8384874304041d0c349074327fc1d0c4210743027c1d0c4130743006c1d0c9f907431b4c1d0c4950743069c1d0c1d7074317241d0c07d074302741d0c555074300dc1d0c48508510a5e2108297813e0a5e209829780360a5e2108297918a0a5e42d829785360a5e1d0829686732bc419cc42106730ce41edca7107b704041edcaeb07b727dc1edc1d307b706a41edc08707b725f41edc7f50aa90ce600d8339928a2e62047c677011f1b14047cb91011d0cde210885485330484152419387b615fa025c1330255004e00d801393f2004e34f801384a2004e009804b963a012e025819383260a662ea829987f20a66285829989f20a6628082998b7e0a6650582998b6a0a6634f82998ab60a662aa829983620a660a3829985320cde1068337839e0cde50c83378cea23ba14cc5550533156c14cc1470533006c14cc625053311bc14ccb990533108414cc4df0533251414cc58105330e443f641cf844e2e720c9c69f032709440c9c01303272c740c9c04b0327282c0c9c11503270d240c9c1cb0327074c0c9c9f5010f00c4043c01b010f27e4043c07d010f16d4043cba7010f) (q (ReplayFast.packedGroup 6 0x19e001806783ee019e4fe80679286019e4a280679652019e12b80678f6e019e1c58067804a019e50a806780ce02362cf808d85f60236129808d8d860236374808d93560236356808d85c202364fb808d98e61bca033ca0100cf095c033c7b700cf0d54033c3c300cf27f4033c00100cf1aac033c4b700cf27ec033cb2d00cf0784345405994160166001805993fa01660008059928a01663e5802d851a00b64fb802d8db6156a001c001000724d4001ca1100072bc4001cb290007006c001ca010007000c016c3c1005b0ecc016c395005b0d54016c69f005b12a45034003942a000e00d80039402000e0008003926a000e50880039286000e4a2800395e2000e5948003800600b61aa802d881200b629a802d940e00b6254802d941600b634f802d8f9600b612c802d8ec600b6272802d84ca00b647c802d8d6e150a001c0010007006c001ca0100072854001c93500072844001cb2900070f24001c003005b026c016c791005b22cc016c98f005b26a4016c69f005b27fc016c85b005b272c016c02d00b30b9402cc71b00b3281c02cc24900b30c0c02cc19b042d00b6001802d942a00b600d802d940200b6287802d935200b642d802d939600b6422802d907e00b6421802d800200b642a802d931e00b649a802d942200b604d802d8d3e00b6459802d8f2200b61e4802d81aa00b6069802d965200b6368802d95ce00b6337802d830600b60b4802d93fe00b6135802d8d3e00b6000802d926a00b6508802d965200b638d802d8c4a00b6340802d849200b6503802d941200b6181802d864200b617a802d8d0a00b610a802d863a00b6033802d8c5a00b63a382aa80070004001c93500072844001c3c900070f0c001c01b00072804001c50f00070354001c0d300072854001c94300072514001cb29000700b4001c7b700070964001c69f0007282c001cbed00072824001ca130007000c02cc18b00b310b402cc7ad00b3092402cc059011b0234058c115016316fc058c2390163167c058cc65016327d4058c15101631b14058ca070163098c058c12301631f4c058c30301632e94058c7b101630bd4058c0b108cd023600d808d940202363db808d885a0236594808d9416023634f808d95ce0236337808d82d2023650a808d8ab602362aa808d836202360a3808d82fa023614e81e680b31a7c02cc7b700b3000402cc9f700b3144c02cc13d00b302ec02cca3d00b3281c02cc55b00b327fc02cc30300b31b9c02cc19b03f1000e50480039416000e1e480038786000e4fb8003942a000e4fd80038a26000e50380038aaa000e4b9800393ea000e131800380b2000e4ef80038972000e36280038e36000e3748003800602363e9808d84de023644d808d8c1a023617a808d8642023614b808d85920236067857280b3000402cc9f700b327ec02cca1500b3064402cc85700b31f1402cc915030900b650a802d800200b64a1802d8e2a00b601680598b3e282a016c01b005b0004016c935005b2844016ca15005b2514016c3c3005b1334016c4b9005b1454016c259005b1a7c016c83f005b210c016c715005b27dc016cb29005b282c016cbed005b2824016ca13005b00b402cc9fb00b3144c02cc7c500b3281c02cc55500b30a5c02ccaad00b30c9c02cc1bb00b327d402cc39b00b3044c02c402d800200b649a802d942200b61e4802d928a00b650a802d878600b6266802d897200b6001802d8a1e00b600d802d940200b6505802d97da00b6504802d864200b628a802d84b200b6594802d942600b634f802d8d6e00b6093802d857a00b61e3802d81aa00b6069802d928600b6578802d831a00b60c5802d83c200b60ed802d974600b62df802d92da00b62dc802d929e00b6491802d8c6200b6664802d93ea00b61e6802d805a02363e9808d830602363e5808d853a0236503808d85fa023635e808d84c6119a016c01b005b33fc016ca15005b20e4016cb61005b0004016c945005b27dc016c831005b27cc016c42f005b0234016ca01005b0634016cc35005b15bc016c785005b30a4016c44d005b3264016c865005b2104016c345005b2ca4016c935005b2844016c7ad005b062c016ca0b005b2fb4016cbf1005b37bc016ca03005b393c016c855005b2034016c9b5005b206c016ce5f005b2e2c016c1c3005b310c016cc0d005b3094016cb53005b3254016c83b005b218c016c109005b00b4081c6170aa900b61a2802d988600b6601802d8a4a00b61eb802d992200b6419802d90ba00b65fd802d9a9200b6435802d868200b6428802d90f200b615c802d820600b6091802d805a14e62be81508a2b000428ac6b70a2b0af428ac01b0a2b280428ac9430a85143e50a850f8036143e500850f8002143e49a850f9422143e4a1850f928a143e2e1850f84ae143e4ff850f8f6e143e459850f8a1e145638a85158486145659f85158c5e14562cf8a0a8a1f006c287c0010a1f24d4287c2550a1f2bc4287cb2901cd13964828a0a830b0a5c4f64051803601460288185942206161ca8185942a06164ff8185931e06162868185830a139613a84e596221396147855a830b06142ad442393ee108e267855a872b28041cac481072b0e2c12c436f8a72108a14bc7c3052f28e414bc2970c310c2e42a830b90260ca2129c7b704a70e2c53942358cca08d6518878282b3) (ReplayFast.packedGroup 6 0x144046c01b011b2804046c02d011b1edc046c07b011b000c046cb29011b27dc046c08d014327f4050c7bd0143026c050c21f0143270c050c9ff0143204c050c2d101431bbc050c26501431f7c050c19701431574050c4d301431314570408d87420236508808d857e02364fd808d8aaa023626c808d8616023607d897880a300b4028c01b00a32804028c24700a100b603d802d803600b6500802d874200b6508802d800600b6594802d84b600b612c802d886200b6241802d941600b64dc802d937e00b6409802d902e00b64c7802d811a00b6289802d8f9600b601680a193fa02864fd80a193fe028607d80a18336028605080a5824a029610c80a5875e126a046ca07011b2824046c08d014b27ec59e408d93ee02363e1855480f7006c03dc3a100f7284403dc3951429014600d80519652014600180518742014650880518b4201464dc8051903a014626d80518dae27d2001cb290007006c001ca0100070004001c93500072514001c94300072844001c00300a3002c028c48100a3120c028ca1500a32e1c028c08d00a327ec028c18d00a302c4028c0bb00a327f4028c05100f7096c03dc7b700f701ec052c21f014b0294069c06701a727fc069cb3f01a70bdc069c961098d01460018051811a01464fd80518016014607d8051800201464a2805180360146500805193ee014600180519652014649a8051942201462408051942a01462418051970e01462ad805186de01462aa8051811a01464fd8051847201461238051817601464fe8051801601460588051937601460c68051941601460a6805192f2014623d805187ce014642b80518ec601462f1805183ea01464ef80518336014205dc0030177006c05dca0101772ca405dc001017724d405dca110177120405dca150177120c05dcb870177251405dc9f701771b6c2ad40b1800602c600d80b1940202c659480b1800202c649a80b1942202c624080b1942a02c624180b1970e02c64a280b193ee02c605880bb8db6156a058c01b01632804058caf101630004058c9350163000c058ca1101631204058ca1501630234058c7910163263c058c00b016327ec058c18d016327fc058c9fd0163087c058c25b014327fc050c19b01431724050c0a1083501ee000807b941601ee058807b93fa01ee355807b8d5a01ea058c01b01632804058c7b701630004058c93501632844058c0030163282c058c4810163250c058c9450163087c058c8b30529029600d80a5940202963db80a58002029649a80a59422029600180a58016029624180a59652029610f80a5916602963bb80a5893226ea046c001011b006c046ca01011b27dc046c003011b2ca4046c935011b2844046c481011b2854046c483011b002c046c08d014b27fc052c98f014b0acc052ca09014b1f0c2aa408d800202364a2808d8006023600d808d9402023649a808d94220236241808d8902023650a808d965202365c3808d811a029600580a595e202960cd820a811b2eac4fe407b800201ee4a1807b928a01ee00d807b940201ee3db807b871600ba033c9e5142901860008061845a01862e78061842e01860508061814a09a202cc44d00b32f341f440038036000e00180598002016649a805995e2016602c8061940e01861aa80618786018603080678d3e019e046825880c301ec030c01b00c3282c030c00300c30004030c93500c32bc4030c05900c3281c030c35500c30f0c030c06700c30234030c25900c327f4030c9f700c307dc030ca1100c32514030cb2900c32eac030c49700c30ca4030c55500c32fb4030c55b00c30f14030c26700c30014030c80900c31f04030ca0900c331cc030c4cb00c30cac030ca1500c30ef4030c3bf00c302ec030c06101631154058c70501630e7c058cae701630e6c058c115016327d4058c9fb01631e7c5d2407b800601ee4fe807b800201ee4fb807b926a01ee578807b80b201ee503807b86aa01ee1e1807b928a01ee594807b816201ee3bc807b80f6034e4d58c7280f72ca403dc00300f707dc03dca0b00f7000403dc93500f72bc403dc05900f7281c03dc35500f70f0c03dc06700f727dc03dc94500f727f403dc0b100f71de403dc1a100f714dc03dc54700f713ec03dc0bb00f7284403dc3bf00f70ef403dc53b00f70a0c03dc9bb00f70ca403dc85b00f725f403dc06100f71f4403dc4bb00f72b8439340618006018650580618002018649a806195e2018602c8061940e01861aa8061878601860468061942201865f6806186620186504806188aa018603d80618726018617c806191ba018603080d38606034e050825e81771e4405dc411137502c600180b193fa02c600080b1941602c649a80b195e202c602c80b1940e02c61aa80b183ee02c650880b1928602c64a280b1965202c612180b18d5602c635680b1805e02c61df80b1816202ee3c880bb882202ee15189ba81630004058c22d0163000c058c93501632bc4058c0590163281c058c35501630f0c058c06701630234058c9fd01632844058c5cf0163085c058c0a101630294058c3030163097c058c3df016310dc504402f805e2852046c9fd011b0004046c01b011b2804046c9f7011b2514046c7b7011b0e2c046c1a10ab5019e50580678002019e49a806795e2019e00d80679402019e02c8067940e019e1aa80678786)))) (q (q (ReplayFast.packedGroup 6 0xe028800384b2000e0018061965201864e1806190aa01863c88061813601864c880618dc601864fe8061881201865d58061847201861be8061829e01865058061825201861ff8061866201861e980619412016e1c9845480030144000c0b50001014600d8051874201465088051940201460198051872a014650a8051805a0146005805184b201460018051965201464f48051937201465c3805193fa01464098baa8067013c019c9fb0067282c019c03300a3156c028cbed00a3125c028c54700a32824028c4fb00a31a9c028ca07167900ce027803393f600ce00d8033940200ce5058033874200ce5088033805a00ce0058033800600ce5948033800200ce4fe80338f5a00ce0288033871600ce1e0803387c200ce045803397da00ce1d68033839200ce0e08033893e00ce0f1803396b200ce504803386c600ce36f803383ea00ce5098033842e00ce05e8033931e00ce01985b080a32ca4028c9fd00a31a7c028ca1500a3014402dc6c500b7016c030c9cb10ad016e50a805b8742016e508805b8006016e594805b893e016e4e1805b9026016e42b805b93be016e25c805b93ea016e027805b93f6016e000805b80ee016e07b805b8202016e0eb805b83361dda028c04f00a327ec028ca0b00a31f2c028c7c700a3281c028ca091679013e027805187422842027c04f00a3006c028ca0100a3000c028c00100a300b4028c5c700a31b4c028c00b00a32ca4028c9c300a3204c028c80900a3014402dc25700b7293402dc66f00b7071402dc28500b7133c0ff4051805a01460008051800601462e38051809e014643b80519412014659480519386014640d8051901201464098051893e01464df8051874201463698051801601462898051940e01461aa805187860146028805b80c2016e4fa805b80ee016e13c805b9416016e4ff805b8d32016e02d867680c30c4c030c3c900c305dc17b405b8d66016e37f8b1080a300b4028c00b00a30004028c00300a3171c028c04f00a30e84028cb2900a3127c028c01b00a32804028c51300a3281c028c35500a31b4c028c38b00a30f04028c3bf00a327f4028c1f700a327d4028c6a900a3016c030404f80f6013e016804f8002013e2e3804f9652013e050804f8d3e013e337804f8006013e369804f80a2013e0278079803601e65008079848201e64ff8079897a01e65088079845a01e64fa807980ee01e604680798a5201e6061807983ae01e63428079828a01e603c81de80f7006c03dca0100f7000403dc5c700f72ca403dc0a100f71a7c03dc00300f71b4c03dc05100f727fc03dc04f00f712f403dc38b00f7285403dc21f00f727f403dc6ad00f70c4c03dc07b014f13ec053c71b014f272c42d40a18036028650080a18006028600080a1805a02862e380a18da6028602880a193fe028602780a1897a028650880a18716028650a80a1843e02864fe80a18d5a02864c880a18016028659480a1857e028650380a18aaa028614580a193ea028605080a78626029e18080a780f6029e17b80a789f6029e1ac80a78fda029e58180a7930e029e13680a786aa029e3e984ea81430284053c001014f00b4053c5c7014f000c053c01b014f2804053c6d3014f0144053c04f014f27fc053c21f014f27f4053c00b014f12f4053ca11014f0954053c9f5014f01dc053c555014f1344053c6ab014f1e44053c22d014f2ca4053c08d014f075c053c113014f0404053c0b1014f1004053c0f1014f0d64053c261014f14b4053ca0b014f084c053c699014f0ffc053c0a7017704bc38d40b1814202c600d80b1940202c600180b1800202c62e380b18da602c602880b193fe02c602780b1897a02c650880b1932202c610f80b193fa02c62aa80b1857e02c650380b1871602c650a80b18f2202c611680b1860602c65d580b1878a02c634280b1902602c610980b190b602c631e80b18c5a31ba050c02d01430004050c5c701432ca4050c67701431a64505408d96520236581808d8762023634280f680f7284403dc02d00f7002c03dcb2900f70c4c03dc0bf0155014600d8051805a01460058051965201464c780518e2201463868051942a01460fb805195ce124a027ca0b009f006c027c02d009f0004027c5c7009f2ca4027c00b009f000c027c3a1009f2844027c259009f2b9c027c2f3009f1b4c027c791009f2da4027c69f009f1234027ca63009f27fc027c161009f07cc027ca07009f08b4027c80d009f1ba4027c437009f2824027c327009f085c027c301009f013c028ca1500a3167c028c55500a3001c028c28b00a30984028c9f500a30dac1b2404f9422013e4e7804f877e013e2018a7e805b006c016ca01005b00b4027c18d009f27ec027c051009f013c504405197da282a027c9f7009f1f0c2aa402d80a200b600d802d940200b6016804f8f6e013e001804f9652013e000804f809e01ee4fe807b813601ee28c807b938601ee052807b8eee01ee07b89f4809f0284027c003009f0004027c04f00f7171c369404f8002013e4fb804f8142013e03d804f811a013e503804f8006013e356804f8aaa013e3e1804f93ea013e504804f80ee013e085804f809e02c65de897e814b000c052cb29014b006c052ca01014b270c052c42309f5028600d80a1940202861d080a19422028604680a1940e028606e89f4811b) (ReplayFast.packedGroup 6 0x29e3b480a78e56029e39980a793fe021e11a89fc802727ec009ca0d0027004c043c087014f2844053c11b014f1784053c47b0aa9027e1cc82f8810f022c043c9fb010f004c043c477010f2c74043ca0d010f2f94043c9f5010f0534043c035010f281c043c2331415002e000800b8016021e4a28b9880171084005c00b010f027c505400b9416002e0058087822e021e23f80879742021e50880a68017002c043c0870163171c058c9fb016308e4058c1150163004c058c14d01630d641bf408788ee021e00580879422021e50580878026021e28280878ed2021e02b80878f6e021e04380b193f602c605880bd86b202f644b80bd914202f605e80bf8cee02fe49180bf93ea02fe41680bf847202fe05f80c396d2030e49a86d2817f241c05fc461017f10744fe40bd92360cda058c00b06fd021e00580879422021e5058087926a021e5088087915a1782005c08b001702f4005c22d001702c4005c9fb0017282c005c8350017002c043c5c7010f14cc043ca09010f27d4043c4a7010f281c043c0b5010f1a84043c769010f1edc043c0bf010f021c061caff018705ec061c22f018727fc061c2190187239c061c31701870fe4061c81b018719dc061c501018725f4061c1fb01870984061c7170261021e058808793f6021e5058087816a021e2538087940e021e2e380878d42021e3b4808786aa021e45680879002021e31080878986021e1038086817f098c05fc399017f044c27840bd816202f64fd80bd8b8e02f636980bd80020942058ca0d016302c405eca0b017b11dc05ec013017b02f405fc8e7017f27d405fc0c3017f032c05f40c39416030e22e80c38ffa030e05d80c38b8e030e452808e817f000405fc08b017f282c05fc51d017f03dc05fc477017f030c05fc013017f02fc069c59301a71404069c1cf01a503de0d8855a819703542aa40bf811602fe23b80bf818602fe4fa80bf817e032e50580cb8a3a032e08b80cb8026032e0d480cb819603de28080f781a603de0e780f78aaa035626180d5898a3142069c6e901a711ec2aa40cb8f6e032e33780cb8ce6032e0de80cb8aaa032e2ad80cb8baa032e0fd80cb8196034e23d844e8187022c061c001018713e4061cc230b2502fe04580bf800202fe50580bf8a3a02fe23b80bf802602fe39680bf8e5602fe2aa80bf8ab602fe23d80bf828e02fe3fe80bf8dd202fe0c080bf844e02fe2cd80bf8b32164a05ec001017b02f405fc5c7017f1b4c12840bd802602f65e480bb84720532058c057022d004e34f801380261412053c93503d1029600080a5903a029633688c6813726bc38f40698002026a02bc08b00af282c02bc9f700af01a402bc00b00af27ec02bc01300af155402bc03700af015c052c9fb014b03ec052cbc90299015e00080578016015e4fd80578aaa015e01b80578ab6015e50580578026015e508805781f6015e212805780ae029626b88d280af022c02bc17d00af051c02bc9fb00af00dc02bca0b00af11ec02bc14d00af11dc02bc5b500af19b402bc4f900af1c6c02bc7fd00af06c40e7400b88ee002e3b4800b8ebe002e00580578842015e000805793ee015e1ac8057918e015e46d80578352015e0b380578cda015e374805786f6015e10680578fea1552024c455009310ac1fd400b9416002e02b800b8092002e353800b940e002e4fa800b90aa002e005836480930124052c9b50f2901260248a0a81371f1c23640498d420126241804980ae0126024809b8522026e1a484008093120c024c0570093012404dc349080101260008049814a012650a80498d4201263b480498026012604d804995fe01261de804987ca01264ff8049884201262798049918e012650380498092029e08589f48093022c024c0530093142c024c17900932824024c0490935026e241809b80ae026a052c483014b015c052c09b014b0004052c08b014b1a84052c769014b1cdc052c9fd014b0bfc052c9ff014b1edc052c3c9014b1084052c4f3014b231c052c8db014b281c052c569014b1a8c052c21b014b09f4052c10d095d015e5058057814a015e02b80a79422029e45680a78bc2029e4da80a790b6029e00080a791b6029e2ad80a7897624ca02bc08b00af27f402bc81b00af000402bc08b00af1a8402bc76900af0f2c02bca0900af0e7c02bc7b700af1a9c02bc85500af216c02bc97d00af281c02bc7d100af06d402bc9f700af155402bc30300af0c0402bc8c700af015c053c9f5014f130c053c8db014f059c053c7dd014f2864053c31f014f1cac053c889014f0bd4053c9ff014f06b41ab40a58002029650580a59302029639a80a58e66029621080a592fa02964fb80a58aaa029646380a587121fd2050c6a903a1026e1a4840a811b00045c4408b93f2000203dc5a90efd00ae049802a80f300d40ab40778fde282a030c21f04b90146241805180fe0146040805187561af2027c3c3009f25542044033933e07d2016ca07005b0a84145401b84c6007a005c0390aa9000e3db80038456000e2d5800394f21982000c9f700030144000c001000726bc001c01b00072804001c02d0007002c001c03300072024001c81300070964001c7b700070294001c55b00072eac001c4b10fbd000601680018016000600d800194020006027800193f600061d080019422000601980018002)) (q (ReplayFast.packedGroup 6 0x2d62b6808a8167159c04540ad8002164a02bc001118d013e2b1808a807b206c045400380ae000e0c68003800600f612d803d801627da001ca0b00071edc001c5b500070004001c08b000702b4001c9ff0007088c001ca15000703ec001c0570007282c001c003007b206c01ec18d007b0a1c01ecba7007b145c01ec04f007b239c01ecb2f007b281c01ec377007b014c01ec0e1007b198c01eca09007b27d401eca7b007b058c01ec03d016700d4059c26301671f4c095405781f6015e00080578116015e00180579036015e46d8057816a015e0ca8057831a015e505805791ce015e26d805795e2015e02b80b387aa02ce4a280b393ee02ce04580b3903602ce00580b384b202ce24080b392ea285202bc00100af022c02bc00300af282c02bc81b00af231c02bc0ad00af27fc02bc18d00af239c02bc4db00af2bc402bc8db00af02d402bc19500af013c02bc0b300af091c02bc22300af285402bcba700af0ffc02bc59d00af281c02bc97500af282402bc6e300af251402bc45700af058c02b40b5800202d604580b5831a02d600180b5903602d605680b593fe02d646380b5809e02d605980b591b602d60b380b5941602d605a80bf844602fe10f80bf942a02fe4fe80bf89fe02fe07d80bf91ce02fe26d80bf965e02fe57880bf974e02fe50380bf97da02fe59280bf90aa02fe1bb80bf941202fe42180bf938e02fe0bf80bf82c602fe34580bf823a02fe2f58152809f056c027c0fb009f014c027c179009f038402740b5816a02fe04580bf831a02fe05680bf93fe02fe12c80bf890202fe50a80bf816602fe00180bf941602fe07d80bf91ce02fe26d80bf965e02fe57880bf974e02fe50380bf86ee02fe05f80cb928a032e0008b98817f155405fc037017f11ec05fc14d017f184c05fc609017f1ba405fc9c5060902d605980b58b6a282a04cc0ff013102ce04580b3800602ce3db80b3941602ce0c680b391ce02ce59780b3816602d612c80b5890202d650a80b593a22c92059c00b13ed02b604580ad800202b650580ad800602b640d80ad815a02ce46d80b38e0e02ce47389ba815b0004056c08b015b02d4056c0fb015b282c056c003015b206c056c18d015b236c056c451015b281c056c8e7015b0ddc056c35b015b2cbc056c0b3015b2c0c056cbd1015b2df4056ca15015b1c3c056c481015b02b405fc3e1017f102405fc415017f27f405fc3c3017f155405fc68b017f00dc05fc2b706e902d60008b98815b002c4fb407993ee01e626a855480af1ee402bc1d300af0db402bc2f900af069c02bc0f70811013e1cb8a0880870004021c043009f02b406d40038006282a01ec37700f1000e001803d90aa040a001c003007b2b8c50440038116000e001803d81f600f6563803d834e00f6065803d80ae00f6241803d86ba00f63db803d831a00f61cf803d820600f63f8803d81a600f60bc803d864627fa001c7cb0007281c001c7d100071b8c001c0570007120c001c35d0007000c01ec03d009f087c027c9fd009f022c027c001009f27dc027ca15009f015c027c483009f0d74027c7b7009f12ac027c55b009f0f14027cbab009f1504027c0bf009f2054027c8c7009f236c027c167009f013c548403d800200f6371803d8f9600f6503803d800600f650a803d80ae00f6241803d86ba00f63db803d93fe00f601e80b595e202d64da80b5935602d619680b592ea02d649e80b5928e02d61aa80b58e2a02d625f80b591e221f201ec9ff007b044c01ec6e3007b063401ec10d007b27f401ec0fb007b1b4c01ec0b5007b08b401ec41b007b2b8c01eca09007b0e7c01ec7cb007b281c01ec967007b1b8c01ec483007b063401ec03d0247055c091c67d024727d4091c12d0247121458a41138002044e04581138cd2145a086c6a9021b03ec086c6d3021b1254086c14d021b183c2aa40038002000e02b80038906000e1ae8003831a000e08880038456000e4ff800393fa000e3548003892a000e07d8003816a000e0ab8003829a000e08180038bde000e46380038006043633486d28207022c40d40f7878603de0ee80f7825203de34580f782a603de304855481c3142c04540d38116034e1d680d381f6034e0e980d383fa034e06180d380a6034e0bc80d38a162bda065c08b019702fc065c4130197015c065c48301970d74065c18d01970eb4065c0fb019726bc065ca690197074c065c0310197030c065c0530197142c065ca0901970e7c065c17901970124065c1fd01970c4c0ac40c38002231a05fc001017f02fc061c9ad018726ac061c8c701871fb4061c0fb0187022c061c18d018727d4061c0530187142c061c66301872824061c39f018709cc061c17901870384061c85501870b4c061cbe501871f4c061ca0701870b1c061c0350187050c061c12b02ad02fe0458822809f02d402740bd8b3a022a058c0010163162c04540a78a12022a050c1a70141004e000801389ae156a005c08b00170004005c0130017002c053ca11014f206c053cb25014f10a4053c5f9014f0884053c555014f0fe4053cb99014f1344053c48b014f1fb4053c5e1014f1e8c053c2cf014f0e44053c8ad014f0fac053c7870fad002e045800b8016029e1a480a78026029e59280a78852029e4fa80a78442029e2aa80a78ab6029e18b80a78366029e3fa80a78d26) (q (ReplayFast.packedGroup 6 0x131c066c1b7019b04ac066c855019b25f4066c915019b2ccc066c30d029d00fe01f849c80bf013c02fc06100bf04ec02fc11500bf09a402fc8e700bf099402fc25d00bf038402fc9c300bf28ac02fc7b700bf16d402fc25500bf030402fc9fd00bf203402fc08500bf1ba402fc36100bf282402fc05f019b141c2f0405f93f6017e503805f95ba017e08a805f91ce017e070805f93fe017e629805f942a017e4e1805f8246017e392805f8ce6017e4fa805f8166017e029805f80ea017e01a805f84c6017e03e805f8bc2017e045805f9482017e00e805f97ca017e271805f853e017e02f80cd890a03365a380cd874a0332091c65502471c4c091413b93fe04ee134813b91ce04ee132813b84ba04ee070813b938604ee3db813b8b6a04ee12a813b93de04ee06e813b827605de01f817793f605de5068177831a05de042817786c205de5738177940e05de50481778e2605de3f3817795d627d209dc2690277239c09dc2650277097409dc7b7027716d409dc0e10277270c09dca2b027727fc09dc0dd027727f409dc13b02ef05dc0bfcbad02ff1c4c092417784d205de473817784ba05de3db81778b6a05de4ff817781ba05de12a817781c205de5d78177831e05de4fd81778fa205de3e081778c4205de0be81778e4a05de32e81228277248c09dcbaf0d99037626480dd912e037645680dd924603765d789fa8183239c060c9fd018312f4060c9ff01831aa4060c6d301831edc060c2b10183123c251406181c20186060806195e201864fb806181c201864fa806180160186027806187ee018603080dd942a037611a80dd84d603764ff80dd8432037606e813b926625d206ec04f01bb26ac06ecaf101bb284406ec48301bb097406ec0a701bb1edc06ec3c301bb2e8c06ec94100cd030647380c184ca0ce2030c04f00c32bc4030c9ab00c324d4030c94500c3250c030ca1100c3120c030c0a700c30184060c25d01830f04060c9ff01831edc060c13b1745013e4fb804f81c2013e473804f809e030644980c182ee030657880c183be03064fa80c18182037611a80dd93fe037612e80dd931e037650a80dd8902037650880dd926608b2060c0e10183002c060c8e70183013c060c8930183077c060c791018305dc060c93501832514060ca1101830494060ca7501830a6c060ca15018305fc060c27512e9013e473804f82ee013e02780c1926a030649980c0809f2844027c04f01bb1edc06ec25d01bb077c06ec48101bb285406ec9d10115013e508804f93fa013e0ef804f91ce013e0bb804f95e2013e070804f84d2013e0f3804f940e013e4fa804f809e03760f180dd8116037613580dd84de037624080dd942a03764c580dd939603764e380dd8dd2037634580dd85c2037625a80dc84df2844137c9f504df27f4137c35504df0974137c3c304df28ac137c26f0d15013e0ef804f93ee013e4fa804f83ce013e503804f9422013e4fe804f91ce013e0bb804f95e2013e134804f805e013e1aa804f84ba013e1e1804f9456013e4c8804f8db6013e027827384d609ce379826f896a09be2fb826f93f609be506826f97ca2e3a135caf104d71b3c0f0404f93ea013e578804f9286013e0f08778805f077c017ca11005f239c017c177005f1204017ca15005f00bc027c2cd009f1ba4027c9cb011500be508802f93ea00be473802f82ee00be578802f805e013e02781e187aa07860d38368809f239c027c177009f2844027c02f009f0e9c027c94d009f1f64027c481009f077c027ca15009f0384027c9fd009f2e1c027c9f7009f079c027c6db009f13fc027ca7b009f1f44027c25f009f0494027c127009f27f4027c463009f1de4027c6fd009f013c0f0c96303c327140f0c5eb03c31d94374402f890200be473802f942a00be5c3802f93fa00be0ef802f81c200be01781e193ee078623181e18d4e078602b81e1824a078627f81e18db6078602781e1940e078609581e1824e07864fa81e18ef2078637e81e192c607862f580dd88f2037606e81e0805f1aac017c6ad005d09a634f82698d3209a6540826990be09a6132826983ce09a6503826993ea09a608d826988962842132c3fd04cb2844132c48302ed000600088c684bf000428d42518002094212dc001083d0236046854e81172c9404542538636022a124c4fd0115091e27b808a848700045cc4237800211aa119c4db011508be000848a845b00045cc421980020cb210bc3090115082e228808a840f0e1404541ff8002111a0c4c189011507f61ab808a83f300041f641f7811a310a0fac08d069507a60468c4c83cf2e9c04541e396fa022a0efca5d01150776597808a83b7000443a41cf97c6022a09cc001027107260008236817302e404541c58002231a0e1cba9011507065d3808a837b2c9404541bb8002220a0d8cb31011506b6597808a83532acc04541a180022b920cac001083d062e00088c6830b0004463417f930a022a0bec387011505ee00088c682ef0d8c04541698f9e022a04ec09d011505662ce808a82af00042d2414f8b36022a098c599011504be2cb808a82571404045412789f2022a092c00111b5048e000858c8227142c045410d8956022a07fc815011503ee405808a81ef206404540e19036022a06bc00101ad036e2b5808a81a7159404540cb8ae2022a05fc5830115) (ReplayFast.packedGroup 6 0x960738025812200960478025928200961e1802593fe00962868025816600960338025809e009600c802593560096241802584ba00963db802584d2009647380258b6a009612a8025812600964fd802580c20096578802581ce009601280a38122028e28680a393fe028e04780a385b2028e16680a393fa028e07080a388be028e1df80a38146030633780c182de03060b980c18a0e03061b080c1958e030650480c180620122051c9fb014704ac051c16d014705f4310409184d627d2047c061011f0064047c04f011f26ac047c483011f0974047caf1011f1edc047c5b5011f0954047c8e7011f039c047c093011f27ec047c025011f023c048c57b01230244051c3f5014709ac4fa4091809e0246241809184ba02463db80918b6a0246030809180320246578809193560246049809184aa0246473809181ce02464fd8091804a024604780918af602461e1809193fa0246134809193ce024625a8091913602463108091822a02461ea868a811f27ec047c25d011f1edc047c5b5011f0954047c8e7011f039c047c3c3011f27f4047c269011f2854047c715011f0bc4047c8f1011f0244047c9e7011f27ec047c49d011f27f4047c305011f1b34047c353011f05bc047c915011d00961e180258f6e00964fe8025928600962a28025890e00961118025804a29ca049c01901272bc4049c04f0127120c049c8e701270974049c7b7012716d4049c2550127039c049c3c301270184049c09301472514051c6cf014706543bc409384d2024e4738093941a024e027809380c2024e00c80938906024e12e809395e2024e3db80938b6a024e12a809381ce024e5f280938802024e05580938786024e07080938a0e024e563809387aa024e04980a38062028e17a80a3819a028e42a80a38f8e028e3e580a39412028e50380a3825a028e56e80a38d16028e08e84e28033017c00cca110033239c00cc2650033097400cc7b7003316d400cc2550033018400cc0e1003309a400ccb030033039c00cc3c300330064051c11501472834051c16f014719bc051c12b0147049c051c9f5014728c4051c9fb01471edc051c0e90147069c051c0a303a10066473801984ca006602f801984ba00663db80198b6a006612a801981c200665088019960600660738019878600664e180198f2200660308019809e00661348019803203060e980c183ae03060f380c184be030650380c183b603062aa80c193ea030602980c19412030601c80c184c6030603a80c1803a030605180c193f6030606080dd97ca2fe2051c0e10147239c051c9c3014728ac051c7b70147171c051c48701471b4c051ca63014714f4051ca150147022c051c9cb0dd10066473801984ca006612e80198f6e00662da80198146006650a80198aea00664ff801980be0066508801984aa00660708019960600660738019877e00661de8019834e00664e180198f2200660308019809e0066134801983ce006612f8019940e00660ed801993ea0066092801980a6006600c80dd84de037650480dd84c6037638980dd800e037602480dd8726037657480dd85f203762e580dd80ca03764fd80dd806a0072051c1a70147239c051c0e10147270c051c98f014727fc051c1a301470694051c8e701470994051c05f01470974051c7b7014716d4051c25501470384051ca1101472c0c051c0e701470f0c051c0610147028c06ecbaf01bb27ec06ec9fd01bb038406ec25f01bb1a2c06ec08b01bb25f406ec77901bb04ac06ec12701b9028e07080a391ce028e4e180a384ca028e02f80a384ba028e3db80a38b6a028e12a80a39422028e58180a381ce028e1e180a38f22028e03080a3809e028e13480a393ea028e05181238cde048e09781238256048e09381239412048e06080e993fa03a607080e98d1603a604580e992fa03a63bc80dd836617aa066c7a7019b182434540c1942203064fd80c197ca030605580c1809203061c980c18732030617c80c1825203060a880c1806a03060f38a068147239c051c26501470974051c7b70147017c051c5b501470954051c0e101472844051cb030147039c051c3c301470184051c1cd0147270c051c9fd014709a4051c4050147281c051c1cf01470754137405f91ce017e132805f84ba017e3db805f81c2017e4e1805f9456017e030805f93fa017e027805f84d2017e060805f80be028e11180a3942a028e4aa80a3819a028e05180dd81d2037606e81238922048e4c48123839a048e26482fa81d30184074c9fd01d3239c074c26501d30974074c7b701d316d4074c05f01d3088c074ca1501d32ebc074c24913f503760d380dd93fa03764aa80dd81c2037647380dd8cde03764fb80dd8d1603764be80dd8ef203760f781c2819b2834066c9fb019b22b44c440a3958e2b4a02fc26900bf018402fc8e700bf099402fc25d00bf038402fc9c300bf28ac02fc7b700bf16d402fc25500bf030402fc9fd00bf013c02fc9ff00bf017c051c1a701471c3c051c70d0147028c066c0dd019b2b9c066c5e1019b05bc56340a3822a028e54f80a395d627d202fc9ff00bf09a402fc06100bf239c02fc26500bf097402fc0e100bf270c02fca2b00bf1edc02fc5b500bf095402fc9fd00bf04ec02fc03f00bf27ec02fc18d00bf017c051c4c90147225c051c2fb014703a4051c0a3019b))))) (q (q (q (ReplayFast.packedGroup 6 0x7661d481d982a2076633e81d98f8e076650481d984c607661c981d9817207663f4825e81730c7c05cc0b90a3d06be2e381af93f606be23f81af845606be4fa81af847206be20881af802606be1e081af8baa06be2df81af941606be2ed81af84ba06be34f81af822a06be31281af8dd206be50381af912e06be28181af894606be00481af8cfa06be2fa81af873206060ed8a088027171c009c47f002708ac009ca1100271754009c5bf00271554009c55b0027051c009c013030309740c0c41103031a7c0c0ca0b030324d40c0c5af030321ec0c0c469030313b40c0c821030318ec0c0c5db03031bc40c0c6c5030306040d7c46f035f13740d7c34d035f0ed40d7c9dd0379004e2e3801393f6004e23f8013823a004e115801386ba004e5058013802606be34f81af91ce06be50581af93fe06be50881af847206be2ea81af822a06be48481af898e06be25181af8ce606be00481af822606be50481af835e076645581d98a06076650381d995ba19f2009ca0b002727fc009ca110027156c009c9fb002708e4009c11500270534009c27b00271784009c8d300271b2c009c93d0027004c0ecc28f03b319540ecc65f03b3199c0ecc16903b324240ecc71b03b3076438e423f90b608fe42b823f903a1f720fcc23f03f3099c0fcc27703f109f601a89fa839f073c13ec23f04fb03ec13ec12504fb03042ad41cf839e015a13cc4d904f300e45034105854e0416099810484e7239c4dd4107820e249a138c8e7138509be11a89f484cb0744132c1d304cb28c44fa425d823a097610f8258849301845054245847e091613381a08467120c508421d875a284210dc7cb0179038e35480e38412038e3db80e38436038e071821d8456087610f821d942a0876286898e843718dc10d40e38d52038e10480e38f6e038e0db80e38946038e17380e393ee038e071821d8a6e07fa0dbc6a9036d086e3db821b8e4e086e392821b93321faa104c11d04b107ee50881fb875a10220c2c623030b06143be41ef84a207be34781ef8cbe07be29e86d2829f15040a7c1c3029f053c05641e38d56078e2df86d283af26bc0ebc0bf0e3d07560c28622839f0a4c05641cd91d2174a0dbc2510da506be50881af926a17820d6c29b02490666435819990fe06665ca8d46831f05a4056417584662c720a5c9f7029713542aa40f394460492008c0111475035625180d58b7e035647c80f2811f22b4505402b836e00ae504802b91d600ae1c1802b832a00ae508802b830a00ae1ac802b81aa00ae337802b8cee00ae093802b825600ae4fa802b811e00ae241802b875a00ae1c9802b873200ae505802b880200ae055802b881200ae4ae802b913600ae452802b916200ae4fb802b898e00ae416802b940e00ae0c7802b84c600ae015814b9162052e1ac814b81c2052e4e1814b8bf6052e179814b854a052e531814b8242247a015c251005709ac015c02b029706bc0a5c9fd02971bdc0a5c68b029714ec0a5c253029707ec0a5c97d0295023e475808f81aa023e4fa808f82ea023e119808f84a2023e135808f93ee023e475808f81c2023e0c2808f837a023e42a808f8442023e0d7808f8c46023e261808f8cee023e0d6808f85e6023e119808f859a023e070808f93ea023e337808f824a023e2ad808f811e06660cc81cd93fe073609881cd846a07360fd81cd8c4e073616f8352835f185c2aa417591d605d6578823281ab06dc06aca0901ab23ac06ac19501ab0e0c06ac18501ab05d406ac17301ab0e7c06ac39701ab0e7406aca0b01ab03540d7caf10465035650880d58006035652580d5940e035631180d5839a035611980d5835a035607080d58cba035612880d593ea03560e580d583a603564fb80d5831e035657580d581aa06be13181af825e06be03281af85f206be07081af942206be1ac81af8bf606be4be81af811606be42a81af854a06be0d581af922a06be09081af826206be20481af85de06be24081ae839b038406141b78226097a0cac8ad1415063e01c818f806a188a0c2c6070aa905fe17a817f962a28ca015c9ff0057066c015c21f00571e0c015c21b00572e5c0154177846a1c8a0b6c6a902db0944369413b8c3604ee5a0838e825f27d4097c0550039048e6f181239bc2048e19981239406285208ec00b13ed03a6138835e81cf089c45440dd8b8e04ba066c00b13ed030605f835081272244505409193fa02460e18778811f0774047c7130ced019e122806784121882030c0f71051009647d8025843a148a00cc019004b0094030ca1100c324cc1164025809e009600c802595e2009603080258906009612e80258f6e00962da8025804a019e49a80679262019e499806792ee019e033808f93f6023e506808f87aa023e0ca877880cf0974033c7b700cf0244033c35300cf1bec033c2ed07e9009602780258906009612e80258f6e00962da802584aa009600c802593560096578802580c20096070802591ce0096073802587860096049802593f600960478025928200960488025804a019e1118067942a019e38a8067899a019e03380c19202030648180c1908603060c280c193fa030609580c1824e030609880c18bd61532051c1d301470744051ca3113e9009647380258032009602780258906009612e80258f6e00962da802584aa00964d5802595e2) (ReplayFast.packedGroup 6 0x18e3db80638136018e12580638622018e07f806383fe018e4be806390aa018e0c5806381a6018e06d80638fa6018e3e880638fd2018e33480638cc6018e3368063858e018e1f980638286018e00e80638172018e03180c1815203061ee80c180ce1ba204dc1690137026c0d040a582ea02960ef80a581c2029649980a59322029610c82f680731edc01cc275007308c401cc267007300e4052c175014b077c052c8b3014b09ac495403984ce00e6118803984ea00e6504803980aa00e60858039817a00e63db8039873e00e611f8039907200e61408039942a00e601c80a5845602961dd80a587aa24aa04bc00b012f280404bc097014b094422c4097812e02960ba80a5926608b204bc00b012f280404bc097014b11fc052ca15131d025e04b80a5821627d204bc00b012f280404bc1df012f025c052cad9140d025e00580979402025e0ef80978906025e4fa8097817a025e0528097813e025e04b80c18d32030657680c18522030650480c180aa03060bc80c18c72030628880c18bc203064fe80c195e203061358176812f002c04bca01012f077c04bc9f5012f02f404bc0a5012f027c04bc9fb012f00d404bc0970183198c060c06901832824060c39f01830154060c0c3018305e4060c0c107b1025e4fa809793f6025e01a809786c2025e04b80d59412035602a80d5818603560bc80d582b6035631c80d587b2035639180d588820f5205ec8ad017b22ac05ec425017b2ec44fd40a58016029650080a583be029623f80a5942a02963a280a593fa029624180a593ea029604f80a5814a02f657880bd887e02f622080bd876e02f655080bd940e02f605e80d586c2035650480d589de035616a80d593ae00e2061c9f50187098c061c119025d02f634c80bd80d202f634680bd941202f602a80bd87b205e2052c745014b27f4052c1df014b027c052c3d5014b08d4052c139014b2824052c39f014b0154052c179014b18e4052c71d014b02cc052c0bd014b086c052c7d3014b281c052c959014b08fc052c81d014b0294061c9df01870714061c6630dd102be4c781de8017002c4fb409f93ee027e08b809f93ea027e0c6809f82e6027e0b8809f8d3e027e4fd809f9416027e456809f8c0a027e503809f8aaa027e2ad809f847e027e268809f8206027e0d9809f8186027e057809f824e027e334809f8cda027e033873e80e703dc414403995e200e61d688ce8027004c01cca0903b5004e009803980ae0382009c22b0027004c01cc47f0073047401cc4930073035401cca070073045401cc1cb0073199401cc9ff0073074c01cc19f0073067401cc1570073060401cc09f00730f5401cc69f0073195401cc667007327d401cc0df0073086401cc03900e70bd4039c07301df314c077c93312e901ce207807380e6122206fc0bf01bf26bc38e4039940e00e6131803981be00e642a80398fa600e642d80398b5200e62aa8039807203be05480ef81de06be38d81af93c211c2076ca0b01db00f4076c7e910a9027e23f809f813e03b617a80ed862603b64fa80ed839203b650480ed84c603b60d780ed93f603b62ad80ed941603b650480ed8d3e03b647380ed915a03b60fd80ed80a603b63fe80ed8c5603b61cc80ec83f7015c0ecc0ff0375072608981c8835f2b740d7c2f9035f103402d418180fa27d20abc01302af04540abc1d302af06740abc19f02af072c0abc3d102af0f3c0abc09f02af0bd40ab409f88fe027e04f818082af01f44fa409f881e027e096809f813e115206ac11d01ab282c06ac47f01ab124c06ac69f01ab239c04240c1903a0712028ca0b00a3071c028c63b0809004e00980518b8e01464fd805180a203061bb80c1940e03061ac80c1835e030611c80c1869e0352028c5c700a30454028c9fb00a311fc028c11d00a308ac028c35d00a306bc028c23900a31554028c55b00a3051c028c051018327fc060c14d01830f8c060c15701830d3c06041579416055e089815782ae076647481d981a6076616e81d98ce607663dd81d98f922b82060c1150183171c060c9fb0183004c060c9f5018308e4060c55b0183282c060ca07018303040ecc55503b30f8c0ecc15103b3051c0ecca0903b3098c0ecc25f03b3282c0ecc05303b3199c0ecc1d903f72e440fdc6c503f7215c0fdc4a303f723cc0fdc1b303f723d409841d9941207663e981d98c56076609981d9873219f2060c9f501832074060c05701830494060c855018320a4060c0c103b312140ecca0903b30c440ecc263017106be0d781d98b8e076611c89fa835f06bc0ecca0703b3004c0ecc5c703b327ec0ecc1d903f707ec58e40d58b8e035600980d59416035623f80d5845603564fa80d58baa035619f80d58012035620680d581aa09de168864483f711fc0fdc22b03f71eb410441d98b8e076608a81d9802607664fd81d9941607661e081d988fe076611581d98baa07660a681d9881207660a881d98d3e07661d481d98cfa076600481d9881a076606a81d9963a18920d7c013035f0f040d7c5c7035f27ec0d7c47f035f0ddc0fd4051802601461e080518b8e01464fd805188fe0146115805193ea01462ea80518b7e014608a805184ba014620880518d3e014650580518bb6014658e80518c4a014638d80518d8a01460d78051940e0146204805180a2076625081d9806a)) (q (ReplayFast.packedGroup 6 0x27fc01fc003007f13fc01fc097007f08dc01fcae1007f1d240354039812e00e600b8039875a09ba00bc251002f282c00bc003002f248400bcb5f002f27f400bc01700731b4c01cc9890073254c01cc10d0073156c01cc18700730bdc01cc0ff0073216c01cc9c704e1005e50580178006005e2e380178b7e005e2ea80178946005e4fd801793ea005e31d80178b3e005e00480178472005e19f80178d3e1ba2007ca09001f10ac007c31f0589000e00180e08017171c3694003812e000e06680039402000e50a800388fa000e01c80038822000e08880038446000e34f800380aa000e4fa80038006002e4fd800b963a002e5f2800b8472002e080800b82f6002e0a8800b810a002e089800b940e002e504800b9546002e56e800b84c6002e0df800b80fa002e575800b8016003e0fe800f94920172001c05500070944001c09700072854001c47d000700e4001c0cd00072804001c11100071a7c001c2230007171c001c1950007000c007c9fd001f2c9c007c3c1001f066c007c9c3001f0c64007c077001f00fc007c13d001f0d9c007c00700b9000e0668003812e000e50a80039402000e01c80038222000e34f800380aa000e2e38003943a000e00780038006005e0bd801795ce005e03180178e7e005e100801793ee005e0e1855a801f025c007ca15001f11f4007c0cd001f2804007c039001f088c007c111001f1a7c007c055001f171c007c195001f2874007c251001f270c007c077001f27bc007c9f5001f1044007c77d001f09e4007c773001f001c007c881001f282c007c017001f2034007ca09001f2c7c007c07b001f003c034c0f900d31ec4034407b87de01ee1f8836480ef0bac374405580aa01de01c8077819a01de04b8077942a01de23e8077875a01de137807793fa01de5008077844601de2088077814601de0d28069845a01a60478069862201a64998069837a01a603d898880ab00e402ac0cd00ab025c02aca1500ab11f402ac3ad00ab09bc02ac9fd00ab280402ac11100ab1a7c02ac22300ab104402ac9fb00ab2c7402ac7ad00ab283402aca0b00ab021402ac1d300ab01a402ac1a500ab282402ac22d00ab290402ac55500ab092c02ac31100ab27d402ac1bd00ab09e402ac5a900ab0a7c02ac3f1091100e601c8055801627fa01fc0f3007f2c9c4e1400b93ea002e005803f942a00fe0e2803f824a00fe10c803f837a00fe42a803f848600fe2aa803f8ab600fe0ed803f848a00fe029803f825600fe069803f844200fe16b803f862200fe5b5803f966600fe13c803f941200fe58f803f95c200fe01f80558aa2015642680559092015619980558b52015604180558f62015608a816c807f1e5c01fc789007f138401fc78b007f0e4401fc46f007f0fac01fc5d5007f1a645d64039807200fe4998242807327fc01cc0550073049401cc1bd0073015c01cc9f5007301d401cca15007301f401cc5a90073025c01cc039007f069c01fca31007f215401fc221007f04ac01fc9f7007f002c01fc0cd007f280401fc47d007f01dc01fc209007f124c01fc7b7007f27f401fc3f5007f2c7401fc555007f270c01fc55b007f282c01fc279007f1c4c01fc14f007f25e401fc691007f00fc33b4077963a01de03b809b8482026e34f809b824a026e059809b816a026e4fb809b8016026e04b809b942a026e23e809b9386026e3c8809b9326026e383809b8e26026e2d8809b8912026e495809b8cee026e1e1809b87de026e3f6809b85b6026e01f809b9532138a02aca1500ab27fc02ac09700ab141c02ac3ad00ab074402ac05501372c7404dca1f0137026c04fc9fb013f1a64505409b8016026e08a809b9386026e33b809b8e260492007c9c3001f1e440074055834e015608a80558016015604b8055819a015623e805592ee01564bd8055926601564d58055926201564d98055837a015642a805583060156110805580aa026e04d809f941a27ea04dc69f0137045404dc1450137027c04dc09b13f9015612d8054813f188404fc5ed1245026e249809b9612026e34f809b95ce026e570809b8c42026e0a48618812f05d404bc933048501de03b8a0a80d71c8c035c1a700d501de066807794020062035c03913e9018e5058063915a018e34c80638e7e018e113807680ab280402ac25900ab124c02ac7b70ef100e61d6803986d22b1a014c9f70053156c014cbab0053094c014c1ad1375005e34c8aec801b131c006c63b0ce5002e505800b93ee002e031800b8f96002e005800d940200364fa800d8216003605e800d813e003604b800d84aa0036104800d82720036504800d80aa003604d800d8626003601c800d83620036052800d8f3600363ce800d89b2003626a800d963e003600b800d803a00364fd800d82aa003658a800d801a00a65208029805201ae62289fc80532824014c045005305e4014c06b00530b04014c5e9005300a415540a584fe02960708860813727d404dc00b0137280404dc10b013704e404dca090137015404dc0630137027c04dc0970137082404dc7b70137029404dc39f013705e404dc6390137081404dc20b0135018e00580639402018e04f8063812e018e104806393ea018e0858063817a018e503806393ee018e09c80639412018e02a80638072018e0528063873e018e0bc8063840a018e31c806384c6) (q (ReplayFast.packedGroup 6 0xcc0abc0a502910556047821c82931fa442a408f80ee023e047814994160526117814980760ff20a3c9550005021e128808795e2021e49980879756021e04389f4811f08bc047c08f0285051608b84068007000c46941438006178209fc003119104f61e38a1082770f245084119877a284208bc3bf142104261818a1081f701dc07dc481142103ce1b98a1081df0dc450840e986d6284206fc37714210376119807681b3295c5084033864a00ca05dc0bb13f502e619280b881af04ec4fd409f813e27ea025c3250095035607089c2819b036406b40cb80f6032e41e884081870d1c0f4402d80f600b2060c07b180902f608981cc816b1f2c42a40a9815e2852052c9fb014b27d4052c393014b0e64052c57d05d1027e2e381848137282c04dc6990137298c51b409780f621ca041c0b30e4901a607c8069833a2d7202fc9330341015e1aa8057810a0b0a026ce4d009b000c727403b80ee00ee505803b8076017a025c3b90e7100ee08e803b82ea00ee001803b802e00ee569803b942a00ee025803b93fe00ee01d81108097282c025c06100972824025c9fb009705d4025c003009716bc025ca0700972b74025c5e100970d64025c06900971254025c9f50097140c025c1f90097098c025c04d009700cc025cbab009703fc025c05700972154025c05300971f4c025404d86222eaa01dc03b009b0c44116403b80ee00ee120803b802e00ee001803b905600ee569803b942a00ee0ba803b93fe00ee208803b8efe00ee03b803b848200ee01d804d81f6013607f8baa807727fc01dc1250077216c01dc5a900770cd401dc1a503f900ce40e8033817200ce42a80338fa602a200bc003002f13b400bc01700670714019c0ff0067156c019c28f0375005e03b80179416005e4fb801780c2005e504801793f6005e0ba80178006005e2d78017940e005e56e80178bc2005e450801786b2005e341801790f6005e276801793fa005e0e7801780a6005e095801793ea005e2ad80178aaa005e41080178202005e01a8017828e005e2378017829a005e281801789be005e26e80178482005e33e80178b02005e1a680178726005e1c88017876a005e11f8017802e00ce25d8033938e00ce4ed803386de00ca00fca21003f007c01dca0b00770944256401f8106007e503801f803e00ee505803b80ee00ee04b803b800600ee241803b86aa00ee1e1803b93fa00ee4fb803b8ab600ee2aa803b878a00ee2a0803b8a8e00ee01d804d824e01360ec81c48077134401dca15007727f401dc8910077013401dc791007726b401dc98b0077115401dc03b0137121c04dcb7b0137298c04dc6950dd1013650a804d83220136144804d907e1b2201dc81d007713fc364401f80ee007e001801f940e007e041801f812e007e241801f86aa007e50a801f8aaa007e145801f8486007e07f801f838a007e03b801f80a6007e188801f93ea007e1e4801f878e007e241801f84a2007e566801f8fda007e42a801f8f46007e136801f8fa6007e504801f858e007e160801f801e007e05c801f962a007e17a801f809a007e07c801f803e00ee17c803b8076026e09f809b8286026e109809b9416026e4c78270812f09440ba408580ee02165088085890202161e083548107020c042c25102e9020e50380838106021650880858a5e02164568a0a810701dc041c47f0107000c041c35501070f0c041c3c1010727f4041c0850107020c04bcacd13e9021603b8085844602162d5808593fe02160db80858c061552041c0770107000c041c47f01070d54041c3c1010727f4041c3bf01070ef4041c083010b0474042c077010b11fc042c9ff010b1044042c111010b0344042c0e1010b1a7c042c125010b021404bc0dd012f282404bc049012f0c9404bc1a503f902164ff80858936021610a80858196021604e808586222eaa041c0770107000c041c47f01070d54041c3c1010727f4041c5c7036d01ee08e8cfe80ef0474500406b926605d2034c10113e901761c6805d847a08ea02ac98f03b900e613a8188805b11240844003812e000e1d68003800627d200bc0ff0fd9000e0018017802e00b6086802d92f600b61ac802d812e00b6066802d940200b6241802d80aa00b6504802d80ba00b6518802d8ab600b64fb802d811e00b62aa802d81d200b60a3802d93f600b601b802d82a200b6264802d941600b6455802d940e00b60168039860200e658a8039825a00e633e803993fa00e65d580398a6e00e607f80398fda00e60ac80398fa200e61c8803987b611ba016c017005b025c016c003005b0334016ca01005b0174016c08f005b28c4016c9fb005b1554016c037005b282c016c8ab005b11ec016c4c9005b1a7c016c359005b0544016c055005b2824016c0e9005b120c016c40b005b00b401cc365007304a401cc0b70073190401ccb1500730c3c01c405d80aa0176504805d802e017602e806993f601a60808069941601a64558069940e01a65518069838a038202ec08f002d015607b80559052282a01fc66700ad00e609682f8802f025c00bc01700730eb401cc003007300e401fc9af007f26b401fc9ab007f314c01fc9ff007f09bc01fcb5f13f900e65058039800600e60708039807e00e601c805593fa091a01fc003007f215401fc7d1007f216c01fc843007f005c01fcb33007f) (ReplayFast.packedGroup 6 0x9601281c283070b8c37441618b96058625a81618b8e058608a816187aa058650581618d3205863388161829e05861a981618dfa05861e181618a82058629d816186aa05865038161842e08a20a7c7010159051e07481478056051e09f814791d6051e07b81479412051e50581478d32051e26081478732051e0d98147915a051e0a781478b96051e2598147942a051e374814780c6051e2a9814782c2051e0bc8147828e060e006818392b6000a0a3c5c7028f04540a3c165028f19540a3c1c3028f060c0a3c2eb028f29640a3c147033710440cdcac903370f540af41838b96060e24e8183896a060e4ad81838dee060e54186f482f323f40bcc8f505f5058645681618d3205860698161800605864ad8161801a058617d816191ea081a0a7c0e9029f00ac0a7c8eb029f282c0a7c699029f19dc0a7c629029f19bc0a7c12b029f018c0a7c14f0ab5051e0c6814784ca051e0d381478406143209fca0b027f00ac09fc0e9027f051c09fc8eb027f1a6409fc9f5027f04fc0b0c67702c318dc0b0c4c102c3298c0b0cb4102c31bb42ad413f81ee04fe504813f941604fe074813f805604fe475813f8d3204fe260813f828e04fe33b813f8c6e04fe531813f836604fe0b6813f839e04fe0b2813f83a604fe0ce813f884e04fe18a813f80f204fe263813f940e04fe05e813f975604fe2ad813f927204fe378813e828f03a40a3c02b028f23ac0a3c0f7028f28240a3ca0b028f1a640a3c9f5028f13040a3c1b3028f04540a3c5c7028f172c0a3c4a5028f074c0a3c235028f06740a3c427028f0c540a3c2fb028f0fd40a3c6e70ab503de08980f781ee0002074c39f01d32824074c073141502f609e835480d3254c001402b805601a61cf8069941201a60398a0a805702f4015ca15005727fc015ca0b0057023c015c8eb00571a64015c069005727f4015c0e900570944015c5c70057027c015c1e30057174c015c7e1005700ac0a3c7c1028f14b4090c12702431b24090c7f50243070c090c843024328bc090c0bf10b503a605e80e9942a03a607481218b9604862dd81219416048634c8121946e048630687a681d327fc074c1a301d32824074ca0b01d31a64074c14701d30374074c08f01d306cc074c1b901d30264074ca0701d30a2c074c35501d327d4074c26301d30474074c42701d303a4090c12102c30a940b0c7d302c3038442a406993fe01a60d98069833601a6051806993fe01a60cd8069828e01a606e8069830601a60bc8069834601a65048069873201a61c98069836601a647580698b8e01a60db806995ce01a609d8069827a01a64fa806985f201a6130806980d205865cb8b14828f27fc0a3ca0b028f22b40a3c0bd028f28540a3c1b1028f06cc0a3c9f5028f08d40a3c14713f902f64ff80bd941602f60d980bd91d602f60ad80bd882202f60c080bd817a0586456816182c206ee34f81bb834606ee50481bb93ea06ee1cc81bb8e7e06ee0d881bb846a06ee08e81bb93fa06ee1d281bb9592000a0d8c251028505864ff8161830205860ad8170817b27fc05ec181017b056c05ec171017b058405ec119017b27fc05ec1b3017b06c405ec1a3017b282405ec427017b27d405ec11d017b094405e416182b605865058161836605820dbc355036f07cc503416186aa058650381c0817b27fc05ec181017b104405eca0b017b23ac05ec0bd02c3171c0b0c00b02c328240b0cae702c32da40b0c161084d06ce0d981b795e206de10e81b7941606de4568142836b22b450541b3887e06ce57881b3807608720d8c39f0363092450441a39416068e07b81a38f8e215208ec1a3023b03e40e9407783de01da071c0e300ed004e00980768223047408841af84ba01da0d6c61500ed068613480768033006403b402f805e01da027c04f00ed05960b28076832b0ff403b407b80f621e20b5cbf300ed0136026816a831b1edc03b4189911a01da0c3c04d0f19061603d82248307047428c4181844601da0bdc24d00ed05e610f807682ef090403b4173845601da0b8c11d04b1056e23f807682af047412a4155831a01da05cc11d04ad02c60da80b183661bd204cc9fb0133075430c405b882e016a047ca0b011f0264047c0e1011f01cc047ca09011f1064047c855011f105c047c08f0163079c058c7d30163281c058c0df01630374058c0b10173014c05cc9f5017300d405ccc410173098c05cc2a90173042405cc2a501730bd405cc7b1017315f405cc12101730d5405cc433017310d43f4409980ee02660708099811e02660aa8099838a0266029809981ba02660f38099940e02661aa809981be026609c809993ea02665048099806a026613180998bf6026615280998242026605c8099831a026604c815781fa055e1cf8a0e8173023c05cc0dd0173079c05cca070173055405cc3550173037c05cc0e1017327d405cc1390173282405cc263017300d405cc5fb01730a9405cc121017302ac019c9f700670494019c13900672824019c1bd006706ac019c97d0067239c019ca07006727d4019c263006700d4019c1c50067059c019c05300671554019c033017302e40abc0a502af1a640abc61702af1fd40abc67702af080437440b993ea02e622a80b9820202e2019ca07006727d4019c13900672824019c263006700d4019c05300670454019c60f0067)))) (q (q (ReplayFast.packedGroup 6 0x37c5c7402583660096006802593f600962228025803a009650580258042009650a802580e600965048025872600961cc8025804e00964fe8025887200964658025811e00964ff8025931e00960728025861e009610d802582b2009650380258fa6009606f802586aa00961e18025805600960c8802590a600960c5802593ea0096029802480571f4c015ca07005727ec015ca0b00572464015c59f00571754015c9f5005701c4012c0350049009e006802793f6009e0d98027888a009e50580278042009e50a802780e6009e5048027803a009e047802793fe009e013802b805600ce503803381be00ce1aa8033806600de0ac80378fa600de01b804381fe010e0c5804393ea010e029804384c6010e14c80a4806f285401bc10d006f25d401bc4b9006f0bdc01bc9af08a500ce006803393f600ce0108033942a00ce047803393fe00ce3a28033843200ce05980338d7600ce4d7850c80570084015ca1500570034015c9fb0057023c015c9ff00571d14015ca0b00570434015c8eb00572c14015c20b0057086c015c85700571b6c015c0b300571aec015c53100570de4015c72500571434015c1ed0057272c1a14027806e1552012c2630149008e05a802393ea008e503802394e2008e03a86bc80430034010c9fb00430074010c1b3004304e4010ca0900430e7c010c4450043282c010c43b00430384010c1e70043029c010c8550043281c010c1190043045c010c7d30043037c019401d801a0076222801d8076046a009c933002726d4009c21912e900362c3800d801a004e4fe801381d2004e01580138366004e475801393ea004e00e8013831a004e01080138412004e05c8013804e004e01180138226004e504801380260096012804395ce010e08a80438b8e010e3d9804383a6010e03e8043833a010e2138043827a010e05e804381e2010e2048043821e010e02181f0804b00ac012c01d004b1c04012c12501c1008e0a7867080270034009c9fd002706cc009c8eb002703a4009c02b00270074009c18d00270084009c209002706d4009c1b10027028c009c19d00271ff4009c7d300271cfc009c20d0027018c009ca0b002702e4009c027002727d4009c0610027223c009ca090027281c009c0030027050c009ca5b00270e4c009c3990027098c009c3c300270b8c009c9d70027008c009c90d00272854009c40f0027014c009c1270027004c012c3a5004b0b24012c555004b0fcc012c971004b01bc012c7f5004b0414012c047004b0254012c847004b0cec012c33d019900860ad802181ba00865058021942a008645680218e7e00864eb8002803b03a400ec02b003b23ac00ec9f5003b130400ec00d003b27f400ec1b3003b0074010c15b00430374010ca0b00432854010c8ad00431cfc010c069004306c4010c59f0043000c010c2350043050c010c9c5004324e4010c26b004305a4286401d81d20076015801d91d60076260801d801a00764fe801d8366007600e8021935e00860128021817e00865058021933e0086010805794c6015e13280578ffa015e0d88057960a015e429805780ae281a012c0e9004b00ac012c8eb004b0034012c9fd004b06cc012c671004b19bc012c637004b0454012c5c7004b1274012c1d3004b0c54012c19d004b109c012ca0903b50076000801d81d20076015801d91d60076006801d93fa00760d9801d803a00864fa8021855a008615d8021932600864918021822a00862e3802187aa008611a8a9a803b03a400ec113003b282400ec399003b0e4c00eca0b003b00ac00ec8eb003b130400ec00d003b27f400ec1b3003b298c00ec01d00430454010c5c700431274010c1d300430c54567400b84a2002e00580218e16049200ec125003b03a400ec02b003b23ac00ec677003b18a400ec127003b1ff400ec6e9003b089c00ec0d3003b1fd43d0400d83660036505800d82ca00360a3800d803a00360b0800d83660036015800d801a00860b68021804a00860d38264803b00ac00ec0e9003b03dc00eca09003b282c00ec699003b23ac00ec00d003b19dc00ec637003b01c400ec16d003b051c00ec9f5003b059400ec399003b0e4c00ec1b3003b1d1400ec701003b285400ec265003b049400ec021003b007407cca0701f313542aa401d93ea0076131801d86aa007608c801d85f20076032801d803a03e612980f984f2157a010c1b3004323ac010ca0d004303e4010c021027f109c09fca07027f04641aa40259416009607480258056009647580258d3200962608025801a009633b80258c6e009653180258c5200963378025827e009630f8090801b051c006c13f001b282c006c165001b00ac006c1b3001b0454006c5c7001b0f54006c161001b0034012c5e5004b1d0437d400d83660036074800d9416003634c800d82ca00360a3800d82c200362e5800d827e0036015800d91d60036260800d804a003615d800d8c6e00364c9800d82be00320b0c3c302c30d540b0ca0702c313542aa415f8b8e057e08a815f87aa057e505815f8d32057e0af8161932a058647981618422058629181618c1a15520afc1c302bd009607480258b8e00960a380258366009608a802587aa00962e58025827e0096015802591d6009650580258d320096260802582ca00965318025893a009625a802582c200960c180258dee) (ReplayFast.packedGroup 6 0x76010801d81ba007609c801d83160076029801d801e0076092801d802e0076389801d8cb60076327801d8caa0076504801d803a008e0b68022801f003c012c7d310a9008e0118a0a803b27d400ec101003b003400ec021003b0074012c025004f074c013c25101a900964fe8025833e009606e802593fa00960ce802588720096096802585ea009635e8025815600962548a0680430874010c021004b282c012caf1004b00ec0ca4021843a00864138021915a282a00ec0f3020d005e10e80178042005e00e801781ba005e00b8025801a009601280278272009e50480279416009e12f802793ea009e0298027801a009e473802783ce009e503802784c6009e0768027887a009e0248027804e00ae573802b82aa00ae0b7802b93f600ae4b987b0804f27d4013c053004f0454013c5c7004f09f43d840258156009600f802593f6009658e802581be00962548a0680430074010c01700430084012c115004b05bc012c677004b239c5054021843a00861ea8021804a008601080278396009e06e8027804e00ae4fe802b8a9600ae50a802b881e00ae0158031962a27d2015ca150057045c015c0a71415009e0108027887a009e10e802783b6009e012802787aa009e3c880278e3a009e05980278396009e0068027804e00ae4fa802b962a00ae207802b819e00ae50a802b859600ae3e98158804f0874013c0dd004f04ec013c0a71415008610e8021839600860e980218062008606e80218042009e1ea8027804a009e006802783b6009e50480278092009e013802b8a9600ae4fe802b827600ae0538a0a804f2854013c4750289009606e8025843a009600e8025801a00960478025834600964fd802594120096012802783a6009e1ea80278cca009e0d28027841e009e4fe802782c2009e024802788aa009e0558027903a009e1ac80278316009e09280278256009e38c80278e12009e0a580278d16009e503802782fa009e1aa8027822e009e0738802804b0074012c017004b0454012c16f004b19dc012c8e71415008600e802182ee008600c8a0a803b037400ec171003b063400ec01d00430874010c021004b009c012c025005727f4015c9f5005705cc015ca3100572854015c1d10057263c015c1a70e45009e101802783a2009e51889f4804b0454012c017004b27d4012c10b004b28c4012c677004b02840624021803a008610e802181ba00860b88021831a00860068021839600860e9802187aa0086101802180620086391802183b6008659f80218f22008650580219412008650a80218092008608b80a6803b037400ec171003b063400ec017003b0074010c9fd0043038c010c16d00430094010c71900430454010c5c700430ac4010c9ad00431c6c05d401d802e007600e802181ba00860b88021831a00860b98021942a00860138021804200ae33b802b805600ce5038033843a00ce4c78033807a00ce1aa803390aa00ce5058033878600ce48982888057005c015c01d0057009c015c021005719dc015c0dd005705c4015c17300572854015c1af00570634015ca0b005700ac019c21b00671ac4041402b941600ae0e3863a80430374010c171004305cc010ca15004327d4010c1150043171c010c5bf0043199c010c02100571014503402781ba009e0b8802782e6009e50a8027802e009e00e802793ea009e33c8027815a009e08a80278b8e009e05980278042009e50380278436282a00ec21d003900864fd802181be2d3a00ec0dd003b05c400ec18d003b005c00ec021003b285400ec98f003b009400ec9fd003b06bc00ec723003b1c7c00ec6b1003b034c00ec0db003b009c00ec033003b062c00ec12b003b0074015c9fb0057027c015c4c300571354015ca0700570d54015c3c30057024c144401d80560072019c1d7006726dc33d402b801a007a00ec0dd003b05c400ec18d003b008400eca15003b263c00ec025003b27f400ec1af003b00e400ec157003b011400eca0b003b27d400ec0fd003b086c00eca07003b0d5400ec0df0039009e06e80278cd6009e2ea80279416009e2cf80278e361aba012c6a9004b05b4012c723004b171c012c08f13f500860b88021831a00860b98021822200864fe80218d5200860b680218e4600863348021935e062a00bc0170043110c010c01700432bc4010c21d004300ec010c6991415005e50580178d3e005e00b802181ba00860b88021831a008600680218d3200864fd8021811e00860108025804a009e39180278f22009e4d78027931e009e0c58027942a009e0ed802780ee009e27a8022804b0284012c4a5004b28c44fa40218d3200864fd8021811e008634f8021802e008606e802182e200860c6802193fa00860b98021942a00864c78021832e00864fe802182b2008610d802192320086503802181be1aba00bc0170043161c4fd40178236005e01080179416005e0d080178d32005e0b58016804324a401d401d815600760a9801d83d60076036801d82520172006c445001b003400ec9fb003b0074010c1b30043282c010c021004b2854012c073004b2824012c393004b0e64012c027004b27f4012c439004b0c3c012c67d004b023c012c9ff004b263c012c8cb004b0094015c24b005709d4015c0b300571acc015c18f00571c74015c9f50057193c015c0f500570144015ca070057)) (q (ReplayFast.packedGroup 6 0x3e333800f8caa003e504800f80aa003e50a800f810a003e505800f82ea003e0ef800f8116003e16c800f92fa003e009800f93f6003e01a800f8fce003e575800f8e1e003a009c0030027077c009c99300271304009c4b500271e9c009c0b100271fd4009c741002705e4177400f822a003e001800f82ea003e0ef800f85b2003e4c9800f8e0e003e345800f8bee003e25a8150801b19a400b400b800e002e4fa800b86aa002e06c800b8bba002e002800b93fe002e006800b810a002e08c800b93fa002e0b6800b8026002e085800b801e002e00b800b83a6002e089800b8aaa002e504800b8516002e0b1800b84c6002e097800b80ca002e4cd800a80270014009c00700270364009c35500270034009c0850027000c009c9ff00270384009c9f500270f0c009c17500272154009c1bd00270884009c013002b269c00aca0b002b01cc00aca09002b005400cc9fb003300d400cc1010033053400cc9ef00332b9c00cc7e700331c4c57540158d32005618380158cee005631480158e06005638680908027000c009c1df14150036001800d800a00364ff800d942a00364c7800d963a0772003c003000f046c0ba4005800e0012004c1750013251412140078006001e1288174800b27d4002c235000b27f4002c549000b0474002cc9f000b321c002c015000b000c002ce5f000b0014003c9fb000f300c003c035000f29c4003c101000f282c003ce31000f01d4003c07d000f2d84003c0c3000f0504003c00d000f1774003c0d9000f0d54003c6bd000f37bc003c019000f06a4003c151000f0534003c123000f0384003c139000f097c003c1df000f0d14003c129000f05dc003c155000f25f4003c08b000f0494003ca09000f35fc003c127000f04ac003c791000f07d4003c08d000f30d4003c09d000f06ac003c719000f098c003c2b5000f0024003cc2b000f0164003c56f000f0854003c1e5000f3324003cc93000f325c003c135000f07dc003c0cb000f20bc003c837000f0be4003c521000f0574003c0c1000f00b4003c0070027323c009c19900270abc009c799002735d4009c8510027025c009c11f002701ec009c04d00273514009c9d3002716a4009c137002711cc009c18700270cbc009c45b00270614009ce290027149c009c8ff00270f5c009c96d0a490036001800d963a00364fe800d807600364998028800b004c002c01b000b0014006c00d003b000c00ec08702e90036006801d91d6007611a801d93fa0076009801d80360076044801d80fe0076002801d83c20076001801d86aa00761e1801d81c200762aa801d89860076268801d80020076093801d803a007e125801f8462007e1e2801f824a007e04e801f90aa007e0de801f83ba007e110801f8e32007e2f5801f8262007e0c9801f8df6007e425801f8e9e007e4c68a14803b2eac4fe400d80260036006801b82fe006e188822c8027000c009c5dd002705d4009c93304590036070800d801a004e0898000801b2824006c263001b0384006c0010017282c004c05300130384004c149001317ec0644003801a000e005800393fe000e047800393f6000e001800981ba00260098009940e00260d18009803600265048009803e0026004801d8bba0076084801d93ea0076127817e801327d4004c00b001327fc004c1a300132824004c00d0013000c004c0dd0013006c004c08f001327ec004c0130013281c004c01f001303c4004c401001303bc004ca0b00130074004c32500130c7c004c69900130d54004c26300130474004c235001305fc004c2f9001327f4004c0b700130024010c0110043239c010c28b004303ac153401d83460076504801d80b6007617c801d823a27d200dc0030439004e005801393fe004e047801393f6004e26a85548007002c001c9ff0007023c001c9fb0007000c009c2510027282c009c8ad0285000e50580038026000e005800393fe000e047800393f6000e0068003915a000e03080038286000e001801b904e006e504801b936a006e0d6801b90b6006e4fa801b846a006e4fe801b92aa006e50a801b8822006e068801b8efe006e499801b864a13a2009c00b002727fc009c08f002727ec009ca0b002722b4009c1650027209c009c1b1002727f4009c23513e9002e00580138026006e505801b8036007601d801d801608ba00dc00b003722b400dc01b003b26d40a1401b8006006e0a1801b8ab6006e147805e8027002c009c15b00272854009c0130037282c0ca40178206062a007c10b0701002e505800b8042002e06e800b8046002e029800b8226002e504800b807a002e007800b803a002e4fd800b8d32002e4fa800b802e002e317800b8c6e002e32a800b94c6002e005801b804a006e013801b85ea006e58a801b80360742013c01d004f27ec013c017004f0374013c021004f008c013c03d004f0494013c713004f1c04013c0d3004f1a64013c655004f18bc013c637004f298c013c621004f04ac013c127004f009c015c355005701e450340278786009e08b80278276009e50a80278512009e23289fc801f0034007c03d001d006e4fa801b8082006e0dc801b8c32006e503801b84f2006a012c04b004b0424012c1e7140d008e0c5803c803b008400ec01d004701fc011c0dd00470204011c6bd0047281c011c1e71415007601e801d801a) (q (ReplayFast.packedGroup 5 0x26001800982ea0026578800984a20026004800b93ea002e11a89fe800f079c5054001800600060068001940e00060028001801200060068001940e000600280018006000607080019416000607d8001942a000627f800182ea0006128800195e20006003800193fe0006005800191ce000634c800184e600064fa80018002003e4c5800f8aaa003e11a800f824e003e273800f8d92003e33b800f805e003e4a0800f8242003e313809a801727fc005c00d0017281c005c0050017000c005c0e10017282c005c0fb00172854005c4ff001705d4005c25100172bc4005c0070017002c007c25f001f0494007c167001f003c008c9f5002308d4008c65d0023198c008c27300230264008c98b00231b24008c02f00232504008c121002312d4008c90305dd003e334825e801b079c505400b8016003607d800d9416003650a800d81c2003627f800d93ee0036007800d800600360ba800d84a20036505800d800e0036473800c801f04044fa400d93ee0036001800d81c200361ad800d93fe00364dd800d82ea0036578800d84be0036092800d82ce0036332800d93fa00362aa800d8c12003630b800d8c260036364800d8a560c12005c007001727dc005c0050017281c005c4d50aa9002607d80098152282a003c9f7000f282c003c0070013079c50340078006001e003800982ea0026505800993f60026027800982f600264fa8009823600260808009806a002606f814c800f282c003c005000f079c503400580060016002800795e205d2002c003000b0014003c11b02e9001600280078f6a001e003800993fe0026001800981c200264fd8009880200261ac8009941600264be800991ce002634c8009815e002637480098d4a002650a8009831200264fd800980060026070800991b2002634c800993fa00260088009898600260008009824e00261e28009846e0026033800991fa1272003c005000f1ed4003c9fb000f000c003c0e1000f001c004c0f100131004004c359001303bc004ca0b0013022c004cbed001325f4004c85500132824004c7d300131f44004c26f0013239c004c1df00131a64004c9f5001327f4004c6e900131e44004c0010013098c004c11d0013272c004c0530013049c004c2f900132854004c3a3001304cc004c18100130514004c4730013031c004c84700132c54004c5eb01ad001e0018008800b000c002c007000b0384002c355000b0364002c005001727fc005c00b001b0034007c00f002727f4009c08500272854009c98f002700fc0ee400f8786003e12f800f93fe003e08a800f8006003e070800f93ea003e029800f824e003e089800f8cbe) (ReplayFast.packedGroup 1 0x13ee00060008003800600160358242800327dc000c001000b0014003c007140d0006000800993fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12000000201000000110020010010001000010001000000001120000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12000000201000000110020010010001000010001000000001120000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12000000201000000110020010010001000010001000000001120000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 53, 56, 60, 96, 112, 132, 148, 160, 173, 184, 188, 216, 225, 253, 256] 0x12000000201000000110020010010001000010001000000001120000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 66 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 1) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 1 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 108 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
