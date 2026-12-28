import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c698c7)) (.fork (leaf 0x10ea1b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762dc59833) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b452825) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1be35c4f85f)) (.fork (leaf 0x10e195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1ef)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f636c6589b)) (.fork (leaf 0x10d18f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2f45682d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc39867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x117197) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021f43685d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc78881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb5d64234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x16e27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c4568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4d893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a232462889)) (.fork (leaf 0x10a16d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15a2744680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde13c1780f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622b4558a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1be35c678c7)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xf61cc35863)) (.fork (leaf 0x1722d44c839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x20220438841) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb9d6c236)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b43584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x103133) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4b88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x15226444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda19416825)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc728e3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61dc39833) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10115f) (leaf 0x20238440861)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e460881)) (.fork (leaf 0x16e2d459893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xb7d68236)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1d439863) (leaf 0x123816))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1121a1) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c456831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11a804)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43b859) (leaf 0x128820))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x112a23)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c668cb)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744a815) (leaf 0x133836))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2ec5589b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x5602c)) (.fork (leaf 0x1e62d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xbcd722e2)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1181ef)) (.fork (leaf 0x1822844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x11718f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b62744d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422644b889) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021fc3d877) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f478881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d895) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xb6d66234)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc32855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1131a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c434831) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x109145) (leaf 0x10ea1b)) (.fork (leaf 0x1622b454831) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b45582d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x12622c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x4e01c)) (.fork (leaf 0x1762d459833) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x13a844))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xbbd702de)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a473869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619431843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1762744d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1722644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1da394668c5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1cc29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde1ac33863)) (.fork (leaf 0x1722d454839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xb8d6a236)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1962ac45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14620c11803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c71863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746689d)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x20230440841)) (.fork (leaf 0x1822e45b839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c17b) (leaf 0x12a824))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b448831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb4d62234)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e27c4780f) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469893)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2b45582d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1b235c6a8d3)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3646b897)) (.fork (leaf 0x18624c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10714b) (leaf 0x5a034)) (.fork (leaf 0x1762dc59893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xbdd742e6)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13224444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fe37c6789f)) (.fork (leaf 0x111195) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x114a27)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x11218f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d2394718c5)) (.fork (leaf 0x13225c4a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc29833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629c51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fa3746689d)) (.fork (leaf 0x13625c49883) (leaf 0x132834))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45b839) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc60881)) (.fork (leaf 0x10e1b1) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xb6565234)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a473869)) (.fork (leaf 0x17e2844f81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1111a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1021c434851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc5a899) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x102145) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b232462889)) (.fork (leaf 0x10c16d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f89d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1181d9)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc59897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c678c7)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16a2744c895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a839) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xba56d236)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b633c6588b)) (.fork (leaf 0x108a0f) (leaf 0x122894))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15a29416825)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1ee3cc738e3)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea39471865)) (.fork (leaf 0x1422644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x124898))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10615f) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x1422744a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xb8569236)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374668c5)) (.fork (leaf 0xf61d439853) (leaf 0x123896))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea35469855)) (.fork (leaf 0x104a07) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c456891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c718a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb4561234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63746d89b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e31c4784f)) (.fork (leaf 0xe618c29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235c69897)) (.fork (leaf 0x14624c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x5702e)) (.fork (leaf 0x1762dc598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xbd5732e4)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0x19224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x73066)) (.fork (leaf 0x1e62dc59833) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x10613d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1d239c728e3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae33c63847)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215429845) (leaf 0x19222424809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22c454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da39471865)) (.fork (leaf 0x1722644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61dc39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021fc3d85f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e478881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17a2744d895) (leaf 0x139842))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11b806)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2d452895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ea1d439865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619430))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc3a873) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x102159) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc5a839) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea354698c5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c456891) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11562326a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12581a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14622c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xbc5712e0)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xde1ac3184b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2e45a895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134838))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c436869) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0xf61cc3583b) (leaf 0x129822))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d81b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb155b2b4)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d232463889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233448851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b22644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1ea3946a8c5)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45a899) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422744681d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb956b236)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce38c51863)) (.fork (leaf 0x114197) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43d83d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb5563234)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f636c6989b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b44682d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1ba36c6a8d3)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c63897)) (.fork (leaf 0x18628c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5b036)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11d80a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x242c0cf8910868f2bfc5548740866f2084485433584d62d64133432d954a242a195ca3d064f075457d4325958629e451a8ad8863f00245638a3b153e2b7a18ecb0b14ee2a4c18b431b8eca0c2218cc8851766222218bcb0b14d50c464cc899b03950c2644a888f039d0c0e58084cf0402098a178c52d112a2192177c91905dd0b9e17388f105df246c0e742ed824e04a40e642eb8716265c58242e981362aa457f42e7960623b40d088f085cb126438d42e386460c840e442e19f3a3eb212fc25f1be50b7612f8df085b7097c6f742d984be37b216ac25f1bd508861108d0685a7088468242d18442340a167c2211a010b0e1108cfe845b08b467c42c1845a33da15fc22d19e90af61168cf2857708b4678423f847e336a15cc23f19b10ade11f8cd6856b08fc66a42b3847e334a158c00b19950abe1298c72854b094c63842a384a631ba14dc25318d90a3e1208c508497092c620428d849630fa126c24d1865095e1268c30846f308c12b823718290a1e12b8c10850b2bcc2ce428195de15fa0b2caed02c9028657880a0813f2bc404f404795da011a13acb07154a20944f9426f900e281441e4261823a2bda12fcde7000237a212eccdd0d02337a12dc1d115f50606578817d0301095614c8afa849f023404442499892312c121c57915f908fe667820519a108b66768cef02fb2bec0be8aff0d1a2c1a112ccdd1696337a110ccfb041233f206ac5cd01aa2c02083ccbb197232345a28c8e81f3328c07c8ca48017002c65a8ca3194a0864005825104a632d40838c6318e632140058253048232d40838cb7193632746468c8f190231c412d8c60843331dc5a14107994a328c62c8b3918b5002e12e810704a631d41288c67049e315c1258c47044a0884116823f048608640058fab1f522f5a005c00b17c9086610c8bf28487090c5fe423f847e302a116c22d183508861108c2a844b092461c410784a60944120824b049a32246458c7718e6318c6328c5918b6314c6208c33020e08dc1128c13182a303c60181411801041e6118c1d183e041c12a425d84a609441208c9f194232346478259190a31cc632825b98a2312459a8c4a84b3323c6468c77167d095e12b8bff03a6300212bc2251805095630a8af684a731a41038c6a84a309041278c54848309441298241046e08946128c27183e304c60a8c0f180604fc6004253849a30d2128c24b1885093e127824d049230da127c24b188909366168003185d092e61d81f3187909261108241185108861168221183108b611f822d181108fe121823f17f5090e12182491f523e9c5ea424980162f8a121c21917e109061108237182d08861168221180d08b611f822d17f108fe11f82411f4e3e945e9424180162f8211fc21917dd08de110822518090886116822117ed08b611682371f4a3e8c5e8423780162f7a116c21917d908961108bf5044a08b47d08f9f179908b60058bda844b08645f44221844208947d18fa1179d08960058bdc84432fac10ccaf117cd002e5768bd8801300245bc800a842300245bb800a841f00245ba800a841b00245b9800a841700245b4800a800f00245ae800a800b00145938006841300145928006840f001459180068007001459080068003000458f8002840b000458e800283e7000458d800283a7000458c8002839f2bcc5778b12839b2bc45768b1083972bbc5798b0e83932bb45788b0c837f002c5718008837b2b5c00541bb957e002a0dccabb001506de523800a8367261400541a7906e001a0d1c835000d06864198006833f20b4003419d9052001a0cdc7ed000506663f48002832f1f8400541958fbe002a0c9c7dd001506463548006831f1a9c003418d8d4a001a0c5c6a3000d0616350800682ff1a7c003417b8d32001a0bcc697000d05de2da800682e716cc003416d8b5a001a0b4c5a9000d058e2d1800682c3158c00141538aba000a0a7c54d000d05362a580068297152400341498a8e001a0a3c51b0005051628b80028287145400141418a22000a09fc50f000504f6003850b000904ee0038509000904e60038505000904de0038503000904d600184ff000104ce00184fd000104c600184fb0001049600184f90001045e00184f70001045600184f50001044600484f30015042e00484f10015042600484ef001503f6275800881f713a400440eb89ce0022074c4c10011038625f800881bb12f400440cd89760022065c4b9001102fe22a8008817b114c00440bb88a2002205cc44d001102de1bb8008816b0dc400440b386de0022058c2f1000902be1758004815b0b9c00240a5857e0002051c2bd0001025615d800081270ad4004408785620022042c19d0009020e0cd800481030664002407f832e001203ec195000901ee0c9800480f306440024075831e0012039c18d000901c60c5800480df0534000406d82960002035c149000101a605f800480cf02e4002404f81660012025c08700010126041800080870204000403580e60012019c071000900c60378004805f01ac002402d80ce0012015c035000100a60198000804f00bc0004025805a0002011c02b000100860028027000d007e0028025000d00760028023000d00660028021000d005e002801f000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x72208fc11f15ed11462288c2085470a8c6564025804a3dc222ac0251edd114e1518cae849309246264437886e3172218cafd0ea61c7a158cd8f0eae3642154cafd0ea219e4391417995fa2bfc3a8872302f21d22152cafd162e08b43aa871e853f3aa448e8eaa852f00140e6428f9b9a08946e542599b3a367c6c78d911b062d6c6bd42539cae225c72c42518e822bfa120ca3d160d0196032853d15ed08fe1848431039d07660ec8afa845b29e453b8b16844b089411682a915f508b63ea8af6844b2c0414b829f15fe1f6457b4221840608040e440f9869a247458140f595fa1c8c5cc871e81af2bfc34487510e89002e1128453044208b41258ceb047e0a94147800b048209441298ccb1972333463b825901ea31dc65d8cb91892312c06b85e515e903d66288c6501f231dc65d8cb918b2316c07a860715ed03e66398c6118e2321c64d80f919610a3e1478c810562041c64b42a58562041c1528c9b1966002c66644539a12344a112cd271a4a114c68a82251a2d114e1258ce705820b4c15ccd091a21092e15c8453054632cc12582a51939114e66482a3195a328c6528cc719762d1c65c42a38496326464b8259049b08dc63e424b846e0a3c64142378546114c22a824b049a114411b44558492313a229c43718bd11462288af7183a14f460f4451983a019460f444f9bb2001c6ed444d9c26001470a44499c42213471144479dbe25cc76e440b88162c147a18a311e81102e7a083e71e8500960128f6d07e63daa012cb05004a3db42058f6a804b009458544459f1a08447c742af9f2a00247cb42a5851e321c157843704a2318a147c2a5088a09241474445886e3182124cc4915fa312c124834f15e9110e70288271c0d08d611a8afe887b2bf453e843b8cfe1c6a21ccafb03c6015c193443798b2027462d41d5997232ec328864b039d07467288e651cce395c72c8e4b16ca390a039cafb03a201cc0ea43ad8a5e25641d64433840e0732218c80510d110be3a98751061110a63908afc884719fc390441f942a27f21fccf2507f23c9a20ec4130ece0e02209c76b0ede0c22205c49707e62c12204c487161510163638af887e72a3c57e43f1904a2452032c06515f50fbe5828427070e0eca074c39f073a0722070c00501d2038417943ed93722c121f5cf2514123c9a1f4cb9512990b3624f82cd136a0ed21f3c42916110be617c841887cb2c2420d8b6308290f8e580829906690f864b48975162d0f7e09181cf000a0bb2175c2eb075d0f76581835109360b3419c43db9cfe238474043bd8ca6195458b42278db61b5c58b40a78db21b7c58b4039954a2c1a018c8450395006600c803915ea16fa012cf6b1eda0ef45408b028033009401180310032089c090401980722bd42df8025004600c401c8af500322bec1e180a687b324b449381ce87af2bec195844307ab2d340eb43d38ec22c5a1e8cd431ab10f3e583868b078d04860908af6879b24545c5891287971fec0e7858f12150f261ff8b14878f2c1c5538311078b27dc5d989fa807b00f457c43c395ee0a6409143c18cea19aa1d8cb0908262dac20b43af88262c221cbcb07154a0c444fb420d9eaa08347ab426596aa09921c1cb0105260e421b5cf251e4e285450b81ce86cb2bdc1b1c2a102450d060918af6855b073c40288f4823b2bdc59b811c813b02742cc8af6855739ec748429d9dd2082c775403b9eee00ea113c02300322bec01c8af5006200942df8af515ee047414c8b010b95083e5b3848882271d2c57f410f870a120a075cb07103e066c0c740a79602172a050c20f1f0100ee1078f7e80370d045814019803200ec0198023002e043c58581130b32003405080a700360ab41b58b0915f603ac4c08113099e2c041b18365077e110408887d503ae089c155410f80322604087418f93f22c1a0bfc2cd02fd061e553868913e505fe4078b0481fb2be4363817f0d89027e04f8af881f72c1c4fa8bcb13f100ee01d8b08807b06340c286c28077009c01d8af900722bd400c81130b32061c585838312b2260457d803d01f60ebc14e8397031e00640898599130203ec00680170142029c00d836b01fa0d8a1d7cb010b79063e43c887310c505ee0bd8af881f7008c01980190226003400b85990142029c00d836b13020c9c1df80fb06c5061e4c0810f8b322c1c054caa5075d027e0c7818b0d8500661d88af7021e027401c8033004600940ed801916122c2c57a809f099e2c042e5409f96162bd41c885ca8033006400b800f001a027c0c080a90896061a1d8cb0915ee02740878033004625f41d84341867e2d7c1a043bf95f6110419343bd9ed6127c7b643b195f6076c193844302fa09d45838bcb075f209448543ad90c22edc42f43ab92522c5a107cf7b041e3df21d3c8450ff61fe21cbc39715ed05ee0bc817b0d850e9633c86c3031a1c8a1d0c70b0e12072a1cdc31114cd0e664498a2b10c50e5e5c68622872b21041bc4393904a222a1c8cb0103f2098a0edc1db15f50e0e5178a37160a0e1420a43819122224c58b437f876e2d7c1dc437d91062edc440426784ce2c02173c2e716050dee583831104e9098e1318b0086f325b44a64377841e130a04ec09d0b362bfa135c26b16010dd61c2838b04ea2c2a1b9c48516150dc657a85ca86df2bfc2cd809e869f02442bd8b02833f)) (q (ReplayFast.packedGroup 6 0x2ccc07645059e0a3c5a16ccef91daa0b6227eceaf1d8113ee7428e9e89f33a1474c44f79cba39ca146c28d1c8d13d67198e46889338cc72642d585aa1122279cd951b5513c66ca8db089df11146bf44ed9ad235fa275cd691b09102e2058d5885670acc69a444f9a3634d2226c2b31a5d110e68d8d2e857b0af427e8eb0857b0a3c27d8e9a851f0a3c27c8e86851f0a3c27b8e74851f0a3c2278e5e851f0a342268e48851b110c14682bd051e37f2221c4431c690a36274828d09ea370a274c4d909e636b226cc44b09e2365a225c44509de3602222c44509da35aa222c40b09d6356a205c2c309d23512161c2b3058634c2127c1f300220b8c12742b3841a0acc68e436792fa0d9a1e7c131022e0f3a1b6c7db0b410d5e55c858281570db4055404d86da01320b5c44b02d50bf622582fc857713641ab416789b2059a11bc2370a09095e11b8ca904ae1114660420d846e0aec2058caa804b08340124501841a1402228c4510a0114fe7918f328a7b3c8479945379e463cc229acf211e6114c677f8f108a4f3bfc78745259d9a0b72291cea71d7914867528ebc8a3f3a9c75d451d9d4a3aea28dce7b1d2514667298e688a2f395473445159caa39aa289c2d11c7d097e6db825e8a2336e412f450f9b1a3682286cd8b1b41142e6c68da28a1335846ba400b80163542283c00b1a9d141665482ba846f141411b8c7e8a0b31ec64a42af9f0a0aba169cf83055d0b067c28f8885733e0c7c44219843234e2143c2191a6d002e10c800b1a75092e1438d1e8433141415c82d3058208641258ce88a0b0a1c6914503850e3482157cf87055d02867bc80a0804b3da401245019ece009222acf6508a913fe7b18454841b3cfc10644519e7a0832223cf3908a110de79b843685bb3b6c16e42db9db20b6a14eced7053a111c771429d853a3bba27ece9709f73a0c27cce7109ef396c227ce45089b110c71842d19c060b42167ce01059d0afe6ff82be889337ec15e4443851e11242268df908863822226c44d1c2d11262248e2484bf372412f42b59b8e0ad214dcdc505350b566e0828c851f13d416a844f1b7e0a3c6e7444f889e377227acda909e7364c278cd7d09df359c276cd5709d73504274cd2d05870acc68c42bb997e095a159c44509d20b0c15d8ce1197a0aca274cd091a151116653840b98f63242124cc0f04910b866068248855f0b8415784451f250abe1578f9a85c30b8420584451f21102e1578f98841b08347a9840b1e9108361068f5c88a311447a8840b1e8d11461068f5a886f10dc7a7840b1e8910de1068f5885bb0b742238ee685bb0a7477942db85b6111c77242db853a3bc216cc2d9088e3b8216cc29d1dd90b4616882d90886384216cc44d1c3d0b462248e2c859f0b3c16884431c1d0b462268e1c859f112471542bf857e0b3c2218e0c859f113470d42bf889238a215ec2bd057e110c70542bf889a386215ec4491c4d097e12f82bd051e375a15ec44f1bc90ad616e82b5051e375215ac44f1bc50a6e16d829b051e374a14dc44f1bc10a3616c828d051e3742146c44f1bbd0a1e14382d10432339415f42879a12343a12bc257059e0af415a8ce284af34246864249853610dc124828d04ae0a1c22844e78d062bf21c5cb070716264458243df9e9609047a643cb8b2e2bdc04e858f07bd06660cc83ca82a308140ba8150883f2c1c40c841e89cb0004424881f0ff102260f980c3013602221e0c20507810e9e00083a684df0014137412395ee00d4017812289c72bf43918b850e41047608e812086ff0dfc58240c1840e0302244c489161512062408b0a8917122c58544e18e922bfa26fc74515fd137638f8afc89b71c7457e44d78e462bf2268c74715fd130e3a18afe800f001c3f344c18d9a2be219dc33b160512fe00087f8897b26ec58244bb93ea2c1a25cc9fd160d12de4fb8b06896b27cc58344b38422138a077c0ef15e912c62fc8af4895f23bc581431f92ea0c7a142c09d05090b1600082c4895b23c458143b387662c12255c20502a10ce619c8b02867b0cf4581433f867e2c0a1a1c3431605129e10486aa894b07cc04440f381e62bd2076c0ed15e903c60788af4806f074c01b41d783ae2bea179c00505e50eee1dd8b04876f0edc58243b5876a2c121dcc3b91609070e0e18af880ef000c03b41c5838a2be20e3c1c715f1106e20d8b08882b1054584441988322c2220bc41716111286102866a847308e457f423b84762bfa11ec23d15fd12664de8b04892f26fc582448d8d922be2243c6c315f112163658af889071b1457c447593822c12238ca6b161511be5338b0a88db1e9458044698e362bf2233c9b71609118e5388b0a88a729b4585433594d22c2a08dc11b15ed046608c8af6856f120c585426984d22c02126c33516010116022853515f1086615b82191986331465d8cb9020e114c10c8cc3020e32e465d8cc50c6e2bdc6528ca91926093463b80d488a72bd40978af7194632a4649824d054731dc2ee421988a60a8c6528ca304320a8c651846708a6118c1268c9518f60a6c21b8249051a095c2288287181a2cac60744678546328c2298af5191e324c231824c8433323464982190499118e63b80c888bb3aa41ec8eaa8383070457c445b85ea0bdc0e4432d904a0cb222ccafb02ea096a22bcafb02e2077c0ed43898712) (ReplayFast.packedGroup 6 0xc5808033005a10640438af70bb10bf620f8b010c960ccc17e8afc883f2be4283843d160a0ecc1dd81550c790bf617e83b314fa0e9c1b78a72874f262c583436f954a2c1a17ec157160a29f458382fb93160a2e5528a72817f172c2ec85b915e902f657d805701562bda05bc811074d02ae58085d8810f090457e8afb03b60894150817915fe107c2be405981ba2bd457b8129109a005400780110a8200bc043828301560a2405e80588157213400a800f05062c5414480b700b1021e04381d880b30bf403b805905f500be06e802f017e024c58a828301660a2c08e812101560dba273cafd0666024457c8159076629f42a48649160d056657e815902ae139a076caf50f5e1ed457c804101d9193658085ca8c971bcc57e44e788d229f458241c38f5e1ed40e1415f82be139c58240c98192177457b4649954a29ca323c2531cc1190e2f381fb15fd1906553846e8c7f04ac0968b148c7b02c40e6410f96161254087439b96162a9c1cd435d86ba21041f4463b820e08343028ca28c73256c4be894c8be3024c04383268aff11b45ca454b82fe182425f43df87be17c2125c25d1a562bec57c8d170ba2092c6998d468a4b0f7c2bf42e18a96149216cc2e10a960b6221bc3df086d0a762a5829c8a07097428142d58b4e0b5215fc5a7057d136612e824909b236c2167c5a7059d144e2d38512850f0974143463784ba092a159c24904ba0aca10cc25d04310a3e12485a704ba0a3c74c428d849209742d3828c89df097412484ee88970974124844a889b092412e844c89d3097412484e88c6b092412e84d91b55102e12e824908150b0e12e82490585083612e82490419041e12e8249020d111612e8249088a3612284c00b0a1111461ef8450804b0f7c012450187be1402223c3df088d14c617085308a4f0b8429342db8a960b6a16ec54b1d9e0b72319c2e11df518c61708efc82ff20340bf8b028383070401981c68c5f09646b18d6c8c5b1dc43b681ce8c571d4c07a4629947a0eba257c0f1165203ba256c4af175612b2313cb0908820eba1a7c34f15f9189658586ff155211ba311ccbb0c6e32e2310cb01052609a230fc24904ba34ac2054619960209cc13546178dd61bcc57f81fb0c2b0a4c13546139c9638bc71b46119a7a174436c8af88c1f0f7c78f85ef0a7e1404223860b814213fc01d860a8c1b130c5cf82508c1320fc42181ca8bcf1bb457e45078f5e2bf2005c25d0a0e179c69485a90c12002a2f3c287001516a62e88d1485c32c2477a838b1ded097666e82e119ba337c2d4825d15f916a60af8af885c32c142738cde849309242f38af50a660b822d3c5a70b522c0a2a5ced31da2152c4b28af48c173e2c157460984960862303cb01018e0a642d7405580aa006401b43e39602031c1f14605997604bc65c456f8ba6175c0e541a18ade2bfa02fc05f0c0506760d0819d1229180e01f80368c0318045c1855e80a7006402980368abf2bf43a8855e8c032bf43a8867d08510f9e51883e7160917fe3e18266830b11a40c284dc831302c41a981cc809b01340c445fd960209cc13345fb961217e621384148bef0c240e7880710d116762ce88688b6322542d845f588422c520d3cb010526098a0b4c90b034e24540b481ce8be7165c48545f19e3e14fc2bf85ef9e5e3c4c78c41f19a7a07c469f45ed82fa13822f4cd2b0885126e24d837689b72bf43a98575046d095e24e84b2846f2bf426d8b9709b9041e11b810704ad166e139859b15f9179e17080450491179671b8e4a8bab34f436a8d3e8ba334f40f38d3e8b4b169457f45cd95f219e436a84848b8f3c1c78c45c385720b4a2ddcd651ad916e60948af68b6f0a6413345b58ffe12fa2d9c1f503ee07222d8c52d146e15e22d7cb0104e6099a2d6cafd0ea216622d5ce811d1116a66fa817f1bed152e768854b1da5169e6fa880d1bed16962c7891102ee13422d1c91502d2242a2d0c27704e22c522cfc66d094116363a7858c8b3b2dfc433456395fe1d442b1459b8cfe2be2211c27315f209e42118afc8b332bf413c8273085219e457c418b831610a22c8caf7053204622c6c755162d12967508eb68117022c252458b9d6e3b222c4c5950395161e580829904c50b7e16f82c4834f205c48a81a7111502e605c8b148b0b0c240e788171115160e78e8f2c8b0303e40e6457f88a2111c05084ff057200ec16943e3960209cc1f1457d8ea6073a2bdcd6d1b0515e64318bab10c915be3a9858f09a10b9e17781cf102e2452156cb0305ce0bbc2ba82ac8adb2c2421383e48acf159c58445698a5e28bc430456788820eba1f9ca9107e62c0a0b6c46902da10a210dc21b043e096a2b2c2410882220211dc239169a08ea2b1c68909c11516184875f0a890f161e28b068ac31abc35681ca87831ab41e041a3892e068c1f6455f8cfa136a140cb0301220a022aec98d131e072a2adc801097d15660898b9b09a10e264c683888aaf00cc01a80f08aab281450381ce81230244121c24315e90f5657d83d5064d0e2640184e4870f0e1c1c44553960e2a9c57f455183fe07f40e4454f82ea12aa2a6c1df03c6073224fc29304e609b21f9c3f3093e2c122a5c35d12c22c0a2a4c993132a072a2a3c6eb15f915161c087590611150e4c9881d097d0c9636086bd08d908464ab82110f7e0c922a0caf501e6))) (q (q (ReplayFast.packedGroup 6 0x97c6ce85131b66146415a82ab0c82147472786831cca14d473c86af0a490b5635a82d48ddb1ad415a45118d6a1442374c6b504bd0a3635a828c89272aa4375846e87bf3c4c58382d11e3a0f7c29f8f070a4a3c0c1f58f2c84c72c0414982628923124424986b08dc7124c25946e19602133c31046df95ea01042a0422f884e1062114c22f0452096a36dcb0b14fe11c236bcaf700c61642369cb0b159a11ba2ddcd9d04b20ac42dd423f861208fc296857887170e2c58446219602188459e81a68d9b34f436e8d3e8d97395c4518e588d93366c6b184ec8d8f2c1c25a8bc709751b164a9884107d11b0e35a8f13160e13ac6cc8daf053638dc7258e611cee3a2474e8eb3053a0b4478e853f09da13cc16a84f509ee13e427e8f091e323cbc22380250142170c01d8455086e14167948f2b07d63c0c28244679e4a3c9c50b84668d8313045bf848482bf057c57e46bf8f5a1ee458b46bd800a073a35cc07f07750e8656683a105f50e9e56683a68d6f026433646b59b7a09fc6dd4219843234ac69944679e4a0dbc79343ed960a19fc4058467178e0fb225ec64f049d125e58284bd175a125a359c6f515f91ac60f281e1162908de57e8a7f0dd608da06ac22101aa12aa357ce8d1e5a3a8478e8eb70d1e192a355cd17089e2be46a38d490ba234a42214265960209941334185830a073a354caff154e1bac2b1857d09c1143e112829309a10eae49083aa8a17143c2858d8f1b22361c6bd8b5b1af1199613182690cc918c65828a7d07d9185657e8a7d02d914c630a8b008a4f2bdc65182a3020d0b86170853085bb0b7429842bf85ba149a14dc29b057d0a1e1438d4a843308646a645318c6214c2168c6311e190b3e16785a705a23902353c2cf1c7919061678e3a85b73b2c16d45c18192170457b45dd8192177457b427f8c822bf43e1827f15e9190657c87c115f9176e06485db15ed179e57a81290c9e03c20cdcb0b0bce1902075c19b103e03ac5cd84b88d27257c349457f8afe2c0202cc06d00b11a965528b0680bf031402f427984e609e42cd84828c03180457e45ff8f6217fa127c00d049d1a0602e868086df100c1b7426984d22c02256c4ad16051a8e37786730d5a1282308c6111a7d113e281844e8d43114c34fc4d51611047e57b8099023d18363068afe88c72a94231469d94fe114a34dcaa908a51a6656683d88d2715dc34946978a56219a34ac0e905891a4e4058a8d11ed1a464128b068b9f2a9418b40cf87d2099c2e780cf15e91a3e76482da8d1b018401b46778cee12821c6cb07140a206c25b40d5871a0e3c0e440d181a2034c0e440c98192035457a468595ee047c59681208d070b842934681818a180a337c3eb160d19ae335829f160519b657b811f165e0d02319ceb3053b18cc762829c847708ec57f466b9d520d4c755458b8b160b6a334ce5716ca396227ec4fd05b100c642380308ccf018c57d447388e62bea269c4d315a62c021f9c3f315f919962e78af4895f12bc57a466395fe35e415886619b06366231dcaf5191e18ea32fcf2d088d19765c783788cb70c445834655929a2e3a2fac4250be909666cf82591af2360a134c269167a098a0fdc1f903f611ba329c0d3006d0f267928f2707f20f22316cd8f0c5a3642145c3110515057e0af868115f1193e06180c503910dbe2008b07039a28541b7464d9d6e3cb47648f1d05b6192e3188f0a88e7110412d402f805e133c23946498bc2177c0e545e396060b2c19e411b82322cec08d45b9813a242a2a9c95b12a60cfa273cb010bc111ce58085e10bbe0c44583434f92da242a017c477005e133c58082050bc2177c0e5845f069e0fc220fcaa914e50fc6424881d097d0d3e2f082050bbe072c2e58af502fe1ffc19ecb0306862ccc19e4243869e090a1ecc6f314fe29ca1d3c6ff154e29ca017c4cf160200bc5698b0312a60e521d2ca7f08d10dbe00181ce8663208425f42fd81ae073a11eca7d14e508e64c980aa83832bfc11e8b370471056e57d81d7165a0762055c8450ab500be01784cf16022b4c22f8477015602f41ca415992da0fc2076c821160d02f64ad8953067502ae0bf8b01040a2c1c2f085df0123072c1888821108a12fa02cc06b02a2154a017c4cf16022b4c0178059084e2c14580864b15fa29f41d3836f14e5016601784cf08be11cc23c8b0115f2141c199809107ce192c02c896d1602210400182050bbe0fa42f081cb06de2074055891514ae06141ec40ab95fa2be440e84bf122a21741d283d880b310f402c843d160a2bf40aa8681039a11a4583834d14a225b41f8405989560ed40588058810f1584236405980f2073201ac5d915ed00be1998091099e2c04569845f08e6192c17e84cf16020cc426284c908be11cc01784cf16022b4c32583310666024426284c908be11cc2088afd0c9a2bd42f185d90bc2177c57b812901da139c21e8b0507660eec035815700b200cc01681d6805f00bc2838af915fa1ec457a8041038600d407680c8805f2c043258333012200bc0ac83b3087a070404380df06e1021e0e281e315f500be580864b0666024457c843d160a0ecc0ad846914ae294405f833315f202f4048843d07662c140ad806b07762c042f1841f01220ccc57c843d07662c140ad84d700d60eec001801101562bdc017808703ad107e2e5854109ae) (ReplayFast.packedGroup 6 0x137c5d28afe8cf72c1433d8a070931164e2c9890a8cc335b433087208bd3113c2f4857c8f1f0c44198475795ee01cc3ab46b795ee049c35b459f8d0e167a3c4c441075d1d2e3a58f248ce3358c6b6867115f91e1e2298bcb0669047e57b8127023d1e0e5c8846c8f0336643764077825201da209c107041a32942098c8e831f12e45cd818e8ec719043b145598ab22bfa3bfc7c709c10b0e57a8c8f05851df6732848a8ef713cc1588afc8ef32bf427782b109e51dde1c2856c8eeb031c2fe44f79c86094c27b42499c86094c28c8e4f1cca122c28e868304911dce6b68662855f2c2c37586da81430284157477180ca15923b7c22104d91cbe18883a68aeb147439742498dfa0922256c57509591db675982da84db031c136476b8d4e393a044c1ff01111b8e13e86e282272e2c08947698aba02ac0e543bd99760ef465c46938d061a4a386c2ab0dfa1c32338c4eb0a4d107633884a085a72c1c552841c85730ae4169427b84f615023b3c6630e4109b6139826c8ecb041c22147639c9e1d8673286fc8d973a5427c46c38d02072227ac7350d861b2c27a862d09e51d7e71785108d8b25b43624745960e2acc41286c68dd33a8c75b45118892094c39a40d5802a004406a44bd8022004c25e42cf8a220b3a28dc6e9059d144e288851285831ba428940a181420b0215cc0a10571122e245851a8e17122c74746fd89163a32143c2870e15086610c870a8ddb36d4376457d9a9215f2378c745161516f60fc86f08a9f0e2c26a841a8a9704cc09a854a81d703ac583428384fe0a0a209c5bd16010e3e1c7841280df263c2a7405980de016237dc6fb131e1a2c1e0416582be05921efc0690df90106020812903c6015c03b42d587be0b523aec3fb07fa0bb2271caf70c7e138c58a4759914e22942c642c585ae0b123abc2ed04c11d1e3a3829c8c6b18d416a47318e623c923a5ca0d1e4d1c7e3418eb70e3d1d266d287208d67366427845278a4e1aca3a3ceb309b33a5474e429b89b20a6a397cea10e5d1d1624a82e3056d1d0e2aa84b88e1b147475086831d6e1a4e34784379e262c1c5828f0107d6160a177c2ef0d250f461e884ea87bf358c31a41c7888e10dc1ef403b888e00ea0cac195162d07160e38b290389092e125857c8d571aac2be46c39cc61c32305c22508d9149e3058d9888ab149c1068607191900ee012843701421154160803b055d183e58283bb16920ed2136c29904d917fe11285fe8c170ac46bd44339e4a3c9c1b58403080210ca122cd8f1b220914361453f9e3a183c29f8f071e060fac30546e785a23c722a7c6e70a9d0dbe50b836e8e67345c57c8afb1a56174439946478c8e1c323a0ce4b0e69097e1e8825e8e7336cc37647379a8e15f239ace610e191cce22183d084bf35bc12f47318e363c9a33ec689140e19f43a884a68e5f3adc341868f0b051936732851d09161a0c74685351d421932396c3d11add1cae1e884ec8e531a2450b83c48e4b0a7471b8eb31c963a742c5ce610e1a3a22124cea10b160922383cd6f0e0d193632685248e3b192c7b0871c8e0f35e43318d830e0d1c8e7838e9d0c651c866d7829a8e3f1a3c29a864b0e3b3c74305cf2d088e182a274c4e905a9160e29a864b0b06149238dc4010806073238cc52b10c5153e345867689c70a44130441383fa153a0c6c6790f5e03f42428529031a188c271431b88260c6a387c67909c513de27a84f6895b246c256411b82362bda21dcafd151a10ea37ccd8f048e3642361c24703990f7e012845507bd1ad60ba81c88b872c1c2aa84b9078a206434481ce8b4f15541e245058d120f1227fc207039d0ede00c83b6851b0a3427b448f951a18021efc0a10076170a16ccb071e263c6428242bd89fe00ea12ecb0b091e128c244425984b20f7a124c2591cde1b0a064ce6f01921be435a82d90b4e092412e82bd1d81097e737825904bd183e12c860e8c3f1be4064861e8a4b096429244f79cde13da26cc0c90df2136228dce6f0a350aae73782aa85670324159428f9cde032437c86b5051d0a3606486f9051913be06486f909dd112e06486f908951136064844c89d3032437c84e88c6b032437c86348817032437c840a820f032408343d18df20f42222c6f901921112284c6f90a11002e37c800b1ac235da050c259014100ee12c803a8e1b39bc73b470b8df2357a2bec6f91ab9122e7378e78883b209425c431b883a0c6c1c043b780a200da15bcb0b09162d5c15b40cd8ea215f205cc3b701720ecc06683b68c170964280860a8e0f366c6b284ec8e0b1be4064844d07a216a4205470189da13c6278829a8dfb02c404281cc8d3b2c2c34e46698cd2390a12ccb071ee62ad47ba41919b1209620c5c1910315091e3ab824715fd153e0ab854e8df3354c3218d548c5f2bfc6bd8d870c5d0d0e75983428caf192c78e412f825e195a279c4f305a91bde27c84fc8deb363c1228d908de30a5413980c7099e09b2364c64317522c0426a86208587032457b8ca50c0a0b0a31dc3e7082d0a8e0e584be841b0324106863a819331dc15180c915ed1ace6b78d830d91190e32186b316011bbe3208e4e8c471bbc37881ca841b0834083862319491b7e57a81290dbd1abe14d8d991b5d0d0e14e8f06830b10c40c242b582ae0eca033c33b00ce0d0a14dc6b50535097e35a850b1b12)) (q (ReplayFast.packedGroup 6 0x5ac14484c509922bec1fe805703e612f404680c5013a026c049803302220a0c077895b0729024e57d80570c9e2bf457c8b010a82179c141835902160424148809309c6076c31c817d0d4600c2088caff15f6042c08881090522138c0ed897d02fa067a1fecafb0392017400c85410be20a0a174c2e9067a0d345838aa502b10fde00c85e6874b133c11a82f900fa01fc03884cf07ee133c23c8afd160211dc22f808f12da0d7419f804f097a021c1d243f795ea2c042e543cf899e11e423b823505f201f403f807115fa2c042e585dd15ea25b41e7808b010d0f3e4b684cf1602172c57a85dd080e104403e807109a62bf40138af905f208d423b845f08f22dc401783cf039a0edc0e484bd018a02744858690810f2bd40478021099e2c04379802715f211dc22f846b08f2134c1ae833f009e01a457d823b010e008a1e7c6f305d20cf405883bb05f62c1a174c17f05960ba4318407f9602176203ec4cf16022bdc2ec4071899e2c041e7846b16e201c403f84cf004e2be457e847900fa2c04583845f03820e9c3d38a7d07ee101c3dc43f7877605fc05f43cf95ee1762043caa9099e2c042f0896d040a00bc1a983cd122220742c4402395ea0bb4580896d06ba193c0e480f101de008c00c827f039a013c1a985df06820f34112881d010d0e9658085ca874325c419b439784860dbe1d28afc85f3133c3628b00846b133c58086c505f208d41648b0514fa2bf211ac2f914b62944000802715f211dc22f846b08f2133c58085df0c921584250817d046a134c1b742358676090c283857f09ae08943938235013a25b44858825160d0be62678b0109a60be45398aa5160d0dbe4ad839485f31bcc57e42e9945e2c12013c02715f90a96203815a836f019444040bf8bc2177c01cc31103961392013c2e9004e05fc2678b010de602fc23b847909a625b42f08afb0bb22bdc2e585dd0bbe2bd436283951082255c4a88b0312b600e4582842705962c1c048828b0622081417c81b7160e2094552824106f6222c343836e836f056c0db817d00ba015c35181c9038a022c1d041b7960e2094552815b064e0f540be822515fe13841cb837b063e1d3c3888715036e0a921d0c7b903990dbe2d1830885f32bd40ef854d05da062604784ae8073177c379818900710ba657d896d06de009c26780bf08be11e426284c916e2134c1748b07088205fc58086f305f62c1421385d915ee0e8437982fb160a109c220820505f217842ef878f0c910e8632782f907d2256c4a98b0305960e842d2843c8743193c0318aa508820e841fb809d079e211419843f78c9e1a140968b010de60bec5828427154a0e84176869902ba2c0c1dc84bd07ee0ff42b845a5811a12f407f84ae8ae300a40e4443d88b615c21e7caf716021d5c11282a10c1a2bfc345864887432c044cd89990c910ad60ef82b486df133c57a82e99602172a15ac17103b1022e04b808a84f72c1421381c3856a2c120c4ca7d0a9229ca0bcc6f30f5e10f2062c2e9097900a657a80c5007e2c5431f827a804f133c58086c509a60624426865d15f62bd42698b71099e117c23b8189109a0dbc208840d16062c0437980bf12da17841bc85d906ba177c57b833b00ce090c046802f0a9a072422d815b004e00a40be81c300720c9c1ea8951044a2bfc2d2817909c20c243a78b0712da2094145831f111628e4116436f96021bcc32e8af5067a02c430782fb160d06265818afb099e2c0437980bf08ee117c5b884d312da2c1c17d8b05084e0ecc0ab85cb15ea0d742ec833b15ee023436140bf960e134c5b884cf08be11dc3e48afd07422c044b685cb15ea0cf43798b03154a209417d835d0b46242c48a8b0507de183c033809d02ba0dbc0c480010bba176432480bf15ee0f3c57d805706ca2bfa3e6c441045d0bee53e82fa8743133c57e87c916062c041d047cb8f9e0c7a1d0c2c9160a29f400085e107422c1a02dcafb0882016a3e4c4cf0d8a2c0201dcf131e123c6416c8f2f00751f160b6818b039d1d665668b0b09a62b3415b44dd95f6110403187b084af0d6c12b423f908208fa0c2cafd09ba1d640c2479d8a062bec6958d330f391f0e6b6862f1b1216ea0f5c1eb15f5149e10685031a661cdc6b784450a4e2bf234bc8950d2d18d66bd8634838b071457c47c187160e1423847bf859615323adcaf7194a1814226471f8eb6151227bce2f09ed156e40f855a83e334f469f8afb03e21c7a30dc09d0c3604623dcc07100f6056a369cb0b154a1b4a216c64304c6151c57f405b83c6016c1ea4257885a095a3dbc94d0f6b212432443ed87da2c121fac3f507f618fa35ccaf705da073404b866c80f301e41da807b00e207722c8c6b9076501e6041807903b905562c881548b9b1734193419f89be067c06647a1844a1e8201bc0c5006d1eb63d6825a8f6715340ee457180be072221dc57108751ec615084588c8b32ec3228cb8855b29fc15647ad82fa1b1a0c6c18d15f91ea602781cc87db2a341f647a78d161a8a1f6cb05145e0fb23c8ca7f0f0d1a6e58586ff0d351c7e0f581cc83d314b43c841d183d22c520b7ce3703a2394437e85151d42122c291871e82ab182c08c40d582aa05bc06a47a587ce10623d1c0790106056a3d0c17d04b51e7e3d78afc8f3b17a43cdc5a90e6d1e5679a84468f23089c20244c38986) (q (ReplayFast.packedGroup 6 0x3ee344818701f6294c0c54407904a22042208afa87fb2bec13182eb95fa0446120862907620bac23e811116090fc623e846e87bf17743c9826a879f19544a685dd12b606221dccaf90ac2120a1d9cb0905ee189a0eec2a100c607720c4caf505da06240e6415d95f205740ef81c4874b07f40ff845a872f2ad4583429b86120c62028c09d00a101a653e898b00d10a1e1438d3d043218dc68b8d1516a634fa097caf7025e2bd2023caf50a66011a0c6c18d15f103fe1cb829a81ef03dc07f43978816149a017c40b005d0dc63c48b08837f06fc38f4187830e2c1a198c7cd16110ad615a8afa85f326342ad4071931a01c2117c22f16110ba63d88afa81ab003c06a42d386b61b8a13ec4ad1605083e585820f09010226191808884af09f412b411395fe044c27042cd844a186a152c7831601017e17b805e833f067c754428f88c62c2a144c01d002e07c201ac2a100690a0e1c083e10631093e5858787160d08f64c5846284772acc2f942398412117211acbc908dd07ae5528914838305fc19d419f9d5619ac2c0410595fa29f43004101833e2bf207fc1270202041408180ff0109067e2b9843082f305f412d416b96162b3434d8bc90c49044653e847081a32c0411080d10b0d043634a81c881130234044410b8b361852084c96d154a20942d140ef95a62c02076caff0b1a1b942ac40c99d46148c341853508a2028415e8447018b3cb478e864b0d1e02de26c8eb8812f10ec57e409387ce1052045c3f314fa0ada043c34104c202744be8aa912150216039832702460732040c92312562c5a03fc125022e15ba038c801066101a632181f9062d016658586eb154e0c5a011c4cf1602008c2ec8af680670a3c27e80c9053e3a02011c02315f500be29387208047133c58080230d8a2c0a013c96d0799008e57e84cf1602008c2e58af508f21774127809d018a17840f9802715f200bc2f08311160d00be0388673039625b419b8b068047009c57c84cf1602008c0178069024e17842e585dd0bb2177c02c8afd040a133c580864900fe057c0198999160d01fe2678b010bbe178423c8b7102a22bfc58383110e5e1c5c038405995fa1bcc3d7805902be00cc52b846880b3133c58086f3005e007c00a847916e205442558aff160e05f402c83110e5e01c434c871309be0274342897d010d01a65808af50b9501464b680a88047133c011805116022c1c4cc899b0c91008e2678b010bc2177c034802306222c1a034c4cf1602009c57c86750c92207411c404f8b720d02011c071004e2be4011867315f9008e26984cf1602172c57a85d908be01fc0138af908ee11ac23c80850116024c040801f0042013c57e80690de6008c11d4081899e2c0422f847716e201c40af85cb15ea0204324409382120fc2045c4cf16021922042c0010c9101fe57d8b7108be01c40af802715f2133c580824315fa05e4339807f081a0ecc0bf83f10c9101fe5b8845f00e2057c0138af9099e2c041218371011a2bf40bc84770ce6023c017807e81032bec03f881d081a152c1d9407f8d8a17743248001103a07242a5805307660ed419e84070f4618f203aceb5053901c62678b0100a22bdc2ec405195f6133c0138b0115f202040388af515fa090c0bc808f005e0234019845f16e217740288b050482104420383b307720b240e483b70e360b4a028c84116e2117c019807115ea020404684cf16022bf40138af9048605e428386f309ae03bc03f8b05011e00bc23584c50992014403a808b16e2117c01984cf1602020457e802715f2090c0bc80751082141c37984d708d611e44be808500ca018c086823b085e025a042c84116e2117c019807115ea02042678b0115fa009c57c824302f21bcc03f8b050a0e11dc264808500e619241488093103e2c1a049c4bf0a96042416683b3016603742fa408b8f460ed41dc82cd06660b241f3842105e20ddc0e4863f00ba0214045405196e2117c23b802715f201c457a8081099e2c042838afd0de60e5c1748033011a090c0bc808f005e073402b80850c9200040e4805101260eca04bc319160d024e0bf83f08117047457f8649016e0332040c4cf16021b1422f84d308ee044422f8477004e2be4040840715fa133c58086f300e22bd4174884107ce177c2ee80ef08f21e7c0498b0515f60b24045817f099e2c040138af9165a021405f8b06811703b402b805d012e15843248485040a12840e4817d0116042c0ad40ed880e17742678b0108be009c57c879f08ee134c04287570c9218e419d817f01da12fa088c33b12b60e52085c1eb0399025e40e854a810b2c0435684a10f4215fa040c45f099e2c04019809316e20ecc042847708be02042a9893512a6256c2678b0108f2009c57c803300e22bd43cf8093160a2dc41d982c905960ee42ee8afd0de603bc57d846b0d5a12842bf817d044a025c02b83df03821e9c583409783b6020c2ab82ed039a0d0404b8086810b192440e854a8103134c1ca4075810a020403a82a5077104260bf87ff067903be58085d88127133c58084d315fa1a9403e405180320144206803680ff090c283846880fb1bcc11e4071899e2c042e54033899e2c040198af50b9500ce2678b010b96133c0138af909a611e422f8477046a0be403e807f074a01c457e8b010de60f3c17481cd00060bb4017864f02ca) (ReplayFast.packedGroup 6 0xe2c3698b0682f305e433b431b9cca1c32040c0811d550a5e37a82970c590c4e120841a861f07b458a4305862201a207fc61f1ac613b410685e90ce22bf427880ff0df218b400281f085e720945568a3b0971025e57e87af012d0bae5d6886285af1b4c58340519c961cd40288e58852b1be414a42cd973a121a14ac2b10c5a2bfc00186f503990a3e584845b0acd09e602e8afa84ef2c2c1cb8ab3091207e457f426b8b1e246c48b42679612116c1d74255904a12ea0fdcafb03b22cc40ed41d38b2e2acc1d041bb961612a458584cb03f212220d3c5d509fe07c20c7c18f160d066e3ae863e832f07e40cacafd1ac61dca0c9c277096505de0e5881d054505be22e8003033d051e1f38241083504fe09f8b0a82870684184414195fe35e41588700827f152453e83348223225418c410b8836090425a40fd960a0b241f740fb859603e419c40d98c1216d2062cf011d46148c05b869281273a2475185230d0614d40628524810f190c1f84069954a0a3c5d1846e80a31cd427a889d1cad0026425882512da2a9409281170bc22c046d3840d0b922bd46478605018e083428182190016014457f8d79161200241208afb1a561e7414c8d730a16361c2dd8739059e01a42b781430a8e329418c870500c61c1c2398073010e1c8409486a7033e024c5808afb0532018c0a28a3b147220944b68aa51276255c4a889531d0203645808afb05323cd475f830b1d2a03ec2678f5f08de262c4e28f031e263c9c717816e81f70bac33240d98dae027448b84df068e06ec0ca409386f22b3c134806d15fa024c0884069828e014457f85c9191e0834004879d1af2140c10c8d731b0e16ec005850b0bc2369c39c82cf04a621c47218519112a10345808afb053225b479a8d2b147628e457a80c70c0a3afc4258aa5024a045c2b781410a8e329438287070e421a9c7278e65091603642c7836b061203ec57f83090d1222445808299018e2b0c5678545027e1dd41338af904fe166457e867900d208b207dc94d12a6215c74080fd049a3d7c237898b1e063c4c18d40d9904a25b4552890a80d3065c260400992da2c240288aff081a178458085c915ea031c4258825154a051c004814712da2c2402885c915ea10342f0884b158e2b0c5678afb00d22c1457f8b01018e20945528299085a161c2d7826715f22bf413f8529021603641f381431102159403180fb07ca0c241ba87a10341042e446888b00ca14ec2208473076201b404940098bae25340a1814112ae25444a9888d11022c0c44a889710ae2bec14c856500c6021c095812d0216002418f807305da151c4858b01018e2a941e582cd06160c3c0ac80f901fa0934237838b1316106458282cb0bea0fec179410b96020a640318145027e2bd457f88251602031c14c8063154a1e84193810b0a8a05dc44983090a8a1b540cd81930d9e19e457e419b962e2844253867915f905de57c861907c6190c0cd84df0716262c1668b05061608ba07ec27f04e603f20a2c17d08e504fe44788950d522bf2085c89315fe25b42c7810b032e06fc0c984df080a190c13983de8217163c1d5891681b3224c57f840501fa0c242c781a1122e065c1d540938616116c02186d680d32c040638afb085a2c0406388250126262c57f8b01018e2094552889300d2163c48b81770756095426882670326042a034c89500d1024e446813f15f60a642d7826701262be2034c3090aaa1a244ff40519612178420685c915ea01a40288b01052a031c425882512da186457c852901b21354135894d04fe050c0a3888d10ae03f4084830881b3172457a85e1081a2c040638069034e2bea052c2cb05e50146034840d0bc22c0414a85c915ea031c425896d15f62c2429882630c3213542668af90bae25342948143028e02944a98b0304ee09fc1208051104a25b455280d915f60a54063866d0d6e018c36b8085061e0c140ac82cb06250366444885701fa042418440a5960a024e517827880d310342f08b01052a01442e48c8f041a140c10c8af5018e181475f8da704a6212c4b68aa503a6190c0fb81f50b6607e40348afd1ac63d7c5828f030a122c2479a83870126135426384cd0d42175c4a681fb0d3a32940a18147028225445818e811ae2142c3ce87c30e720b3c0528241147228ec4e28afb1a5608b47898f270e0a19c439086a70a2e0aac18d831908b6018c198841907ae2be41f386d907e90296164882512da2a944468881112e19b408481590612082417682d70625024e2f08b01081a031c13280a50bc21034580829516121dd406381d303ee2a940348b05070e0144425882512da09fc04985e116022c240e985b3109620944b682f51102050a049c3b10126036457c8529161203f40a2840681b30364084830881b3223444580650a7603621fac7bb08090c6e12988711c8638bc7278e371cca392c37e87351d120322189c0f907ea0bca06cc313023102962f08b0115fa103414a864316121dd457c82110a52031c0e981f7154a01a458283870b660144425882512da090451c8a3b07fa2bec17a80a504ce106c13f83e701b22bf457c82110c86224418d841502120c2206cc3190af2218c03281450a76256c1e183d7080a036436c801b0102245220ac27f15f219e42cc84870da208b2206caf70bad102e14e818b8d963ad2034c06915f9))))) (q (q (q (ReplayFast.packedGroup 6 0x122a1eece650e150f6e353847887b31a9c72843c78c8211e21d5c6411ca10e9e6cd86ec8703366c3904287850e35c2005c2870015086610c8d7086f308646b943738432002a1b8c61f09d50db630f84ec862b187c6b7420d841a113a182c20d0a05041e083844e85f30c1458540fb81f62c0a06cc13501b10bce24c8afa859b1ddc584423d847a2c2a153c5cb16010a5e3948b0684ef2a9413b406980d22c2a145c24106290a161b98b0a84f7263c1d5424985e62c1a0cec9710b25021e1c5808681f320fc17c40f79b4a083428182190f3a03e428d873901ee0672038c84500e107ce4c5805881ef34ac57d8af7194a181438240bf9b4a34ac1438aff1af202fc209851b0f3a03da0f5cd3302aa1cda0dec50b0379071622a8da701f235cc28d87391ac61f0a0e1c7390a3506f6241851a81ef03dc39c41b9820e140a0cecd731ade06420cccaff1af20ac420641558df20a24366829681f3002c6b9850a81ef35cc6c385ba81d72bdc6528605056502fe6bc8aff0016143428582b11aca35c205ec2cd15f1024656983b30de100462258010810b1b0457c407d84820dea002c0050b962bd201ec381162e28e4445402d909e21741f4400d84f610f2002cb0900462a942ed80bd070a001456685d912da05641a787b5017e1edc04e895b11be2c0c24a803d10ba176c05e80f70b962a940ac85d915ee001405f817f159a25b43db895b11be05540488d150c6e086421885e91ae6329464786050c3e35bc0c88b03092a002c28581b307b6067432487b5069e04242ef85e11d7e2c241c288250046003474a847f15fa1bcc03e828b1e0629dc53c802d0486023c1948d630ce23aa449886ed12660b3c1b6828510b60aa40cc87cb05623cd47178003044e190420284870f2e057c6d283b50e360f1c075817d0e7e09042558d7904ce092201ec8df160605fc412833d00ce03e41a4835115f62bdc429808507ca018c220803c810b2bdc445831904820c4c032803d854e0212016c8df160612540bf8af7070a03ec1ee833906920d4c0168591084a10844298afb054e00f40328063111100f657d8af7009e01cc21f863e805b2bdc0e682ed000603c40e7802d10b6013c0bd803d15f60894150811282ab1ebc57e410385da013a07bcaf9012302f45848427000a0e144128023001a2b342ec85df0bc225b432487b5017e2bdc188800102fe0c4c04886f315f90246048828b136a09ec21e888b10a60e52002cb09017a003455285db0bb22bec566896d133608141c28825004621041bc81c308b607ac1028acd12da05641a7809d070a008c4208709022e04c414581b3037a070c22d81b915ee266c08488250d5a167c0b48309147228ec18c86bf00ca05540e28103147609041898147084e03dc1958005014e12bc0e741eb95f2109c18981690d0e042a0e2c3c30c16013a0e1c385104a008c0e181c5070a008c31441c586e205a61f881688387266c1c280230d0e10b413a40bd959a2c1457e86f305f5013e130897d009d02461f9841c80231dec31a400d801a2c0c2f08aa503e60c4456683d915f90036420896d104a07cc2f083110bb22bdc0448aff074e0fcc584808d001a004417181c3154a242c0f5809d11ca06e425e847d15fa12ec58281c5098207cc048817f017a0fa20e2caff074e29e41f986ff0f960d7419d817f017e1a2c3d384a715f2071444544c195fe1e9c2b68af8838b109c18941c380462c220abcaf9160a055c0e187bf03890a9e14882a70be9063e3d184030482063a25fc86510c605fc05e44bb959a2bf437f82fa87c30e041f0888a89731eec00344b39a560a1c005824b1ae6142c647820d0e6635bc0c88739059e14642458e651c9e1a9c338872088db11b45ca44af8a5a10120c5ce8109f6062a1f8c3f1110112b62e88afa891b2c2426783ae80f701ec1bf42cd859a1232253caff037e1dfc1c044a186960d14358445584320a1c31b85031a52115468a41d995f6076c3b881d88933018c1df411595f2049408a8a2f0a520ee2244c397154a083a242c2b909aa0282239cafb00c611ca0eec331160906960d281dc89071f0c39c44819ac61f0a21dc2a1053210ea1b9c40916e20dca18ac065062a0df21fac3f515f508e611c819e81030204754434f904a0d3a03ec98b00f911e628a85170cd2393a00acd630f85004e00a83b30886004c0ca44439612110413343d3841a110a0a0c141020e32941068c8f0b7d05063558733028106fe4498891037e0f4c2a24015801e00540ca44758ea210bc23a4477861211d638c85f688df190428c8e4f05561932235cb05100e28141ba446995fe35ec0fc8d631b4a1982175c697112a14ac17541979602369c0cb8720832b08843a485510329118e699873688bf1ce437681971b490dd61ba8b048877198c3a4414195fa358c3388721028207e46d24431820e083465285bf191d10b612083ae82ef177c2f087b502ed0dde58a837714122c1a20ecaa514e5105665285bf191d10366c38d9c880f390c129874087fb03a42b341a78d9a069a18dce2f0c823c0472182531c9e146418d43f582e2077c0fd41118a7204420a2c66702890fc60a7888a87df073c066858f0e990f7e57c852f090d0b1616382c487571a1c20e43a183ce1b5457c438780ca090412d437588ea2e6424c43478cfe1b3a19ac0e9063f) (ReplayFast.packedGroup 6 0xc6a049c3d51e6a3d84107841b04ce08ac21381b1049500ae57a80ed01fe36945838f3504a613ac7b085d11d7e3a0458183eb1e26323c182837300ca00ac1c2839d073e3c042ec8af7194a03ac30280890c9e140c39b80e91c860de4301850b081e38bc28382c10a320aac0498af705422bd43028ca51ec2174458383eb1e26323c158867d04bd024e23c87390dde1d8404987351c9638dc0b18d2b089903fe2ed849e80572c1c79a882504a613ac7b085d101da3afc7408b03191e0c141b98af500ca122410784a309523a542ec8af701d60224150826d0e6e36941bc850b01fe090422084350d8e390c28a8d2b08ae078c3ad819f0e5a064439c851b0a320aac28e81a502c61dac3b08ea11d6e1a3c16e843704ae0f0411d863f0056013a07fc2a11e6a2c1c1f58f13083638bc2138f0101fe390c115846f087208e20d2cb07104a1b1c39f834e81ff106c0d2826681db03b41208aff160e03e43a2868b0c9103b657f8b0703a62bfc1588d791d02323c1828af50ba203b40a58539197634ac57b8ca501d61d6c13687370e5a36941bc81910ece070c26183db05562bfc75f8b0707d63c4c647841f01f23d8412483851e0203fc68b86fb0c91092679a85d11af22bfc7408b0707d63c4c20d8e2f084e38dc1a08f0107b2024c0a883830ef21d1468b81b10a5103b60768d17160e2bfc37d80f90c91074e57c87af0cfe1bec08a8aff12da209407c8ab30396165448540ff9e6a17446bc8aff1d021de471c83d902a103b657f8ebf1d022c1c1f58f1300ca107c4128ab31ec212ec69585551e6a074c1c583850b860f141248f0110de28e43d08689039e11ac1378a2d123e03b42cb80fe83a72bfc5838f351a56107c7b088251d7e3a041f58f130836109c78080d101ff323c182820d06f206641b98aff056235e428685d107a61cb46c18781059e38bc1e382ab15ea2bdc652860504da03fc2778da51c6e13cc0e944bb95fe1b942c7875309750d1e3d78a2f0ac20d1a298c63f009d132e5598595069d08ae115823104b5001e3d587c70e9e001a20fc841099614c420f40ab8f4e02aa298c9950c910a366b1828c892f0894292441f8dca29f4566841e81ff323c57a86051af203fa0d1c49703461f12296c0650482096a295cb0b154a1b6a294c06502fa075a1e8c3d10701149e699849884bf06e4159873706f20dcc74a8d2b08ae11340b7825e8a4b2bfc55985628a2f1634089451580ca05f40ed44e3960e2acc27180aa8a130904220888a89c71a2c1e243a7828e1612125ce431c5e34ac2e88aff160e2c141f58f011d2a3c4c68b824b0c6e11e423785131b4a0c6c0fc85db093e138c1d344ab83f2176c24f41a582ea0694255450780ca079c1ea4503811210f227fc6f31615058e6bd816289eb0c542d4872c89e306e423c83a70ba22be468a831505ad11be23c84310e7211ba156c2ad09e50e0e437887f070513b610d8d7a87830e141e044eb8de62b3417d44e5960e2094559890b0b461cfc2d344e3991a0f4a26bc3a705621e021d3c72d074d134e6c1844884ab1174759417b8162183a04fcaf90cf205ec04f848707420c9c583824104a912f632786b8870739641c144b788920c546c143a79af6360c15683a682cb1dac0b244498d5e05541c0431f9af60c7c57f43419c6e0d02187cea91d5608e41a88349061d058e3968162883b1cb41e843c1871e1bc20a6cb070b461d0a0a4c14d0292121a1d5cca50c3a328a1c1ce430e810d061ec84bc863f358c2bd829685af35ec6c18aff0f020e9c0aa82ad9ac61caa14bc38102aa1aba049ce81012508ee58483850bf1074e1ec8150837f28bc22a418f931e0f020c1caf70132049c1a0416792b625320b2c6130839058e6c1838082bb0e2c16b41519c5e1124288841d012504d61568b0282670e1418f412595f2109c0ae4103961211041d740d99c6e0eaa055c1cb104202aa007c00f0aa20542068c97b047501ae279815505a900e657d8039000a008c1c185dc807300140998999103e036457f8aa71092266440f84d715f6074c07c8b0309a604940998135007221244cc881f000225b45828023070a2c04189842715f2051c51d824115ee0a6457f8aa702fe03440be84b702061ee403581810306059c0b24103876a063c14b84010206214c0b18a611299058e580829915fe008c4298895061225340678a55158609fc0c281bf02c6137a081caf7111211540328af5018e040a068c24116020a6412d805d01a2177418144d7830e12ba0e9caff03a5134e24a80f91609134658080c70b6d132e40085428987181415984990e721e0422f8da51b0609b468a831489832bec21c81e3044a17b40ad41a7834e1caa25ec761083a0d8e3348e4a81870db4279409b95ee026c03182ed01860d8a25dc4d10f42130a0eec38b13160772106c20d0afa34ac1e943819ac62bf43578381056235ec395440987e629f420444af92da05a2256c4f303e21caa253cafb00c60a6403944998e6e16a4083448b85a214fa241c72b0b520db2239cafb053211ca23cc3790c5d11d61e9872a88ab14bc4ac8862889f360c3c04107820e15f4695876488970c5439684ad1a2906f628481bc83870dcc1bc850b0332070a218c37306f2142c31781c282f3263c0bc442d8ea611d2159c1b90565107673386fc8827399c38544059cce)) (q (ReplayFast.packedGroup 6 0x5e20ebcaf9160e1bec0388648827f075c193817d044a183201bc06305ee00da055cb9515f21ebc33f81150bbe04fc5ca85df0b962c2457c87af0cfe04545178b0700e2188c2b083b90492133c1528af90f5e19fc5ca88410bbe2c1c0388561022a188c5848a2f0b9615741dc81cb01562bfc12484cf1b4a25b4412814904f6117468a8c8f041a18dc1bc862f1af613ac7b08d2b07a60dcc28586c51d02094c7218f351d7e2bdc652860509e20b3c28c82ab1e2601ac076851f1c5e38dc2038e891d4602dc34782e10e8e122a09fcb0b0de604fa124c825108225b4061888910b20fa20a4c8950292222211fcaf70c0a32946b184e883b7056c0ed8241036d004e2e580128477133c3b741ff9d663a5474e41df95fe35e4158844e83a7108421a841a8327109424e835b0325069e1f3818c834b002c2858d63050d003e1cf800e83471de428841959c5e390c1298762831b254c11f416d834e13ca0a9c76702a338dc203414f994a34ac3b2414d88560b4a087cd2b005d01ae1828d3300d6113427a84d2813f1134241809e80571754366802a81ff0f741b1841281f332ec3288cb881db390c3b580c481d7004427b40c584a61d82061c013161629f43798acd049d02ee1568e38812f1914226401380261762035c79b041901461d7863b07620e2c235402b8d7a07c2009c02b194a323c57a830501d612641bc80131ac61f0c22f81f91b4a06f46b681ff15ee181479a8b090c86019405d805108820e940358af91a2a1ebc33f86c506e23a0414b83db1d7e0aac7178a2f1c6e05241ec8b071e260fac2758f61012e0e2c1c2846b1e0218b410d81511af6030a04bcb0908820eba035cb0900be0cd408140518056004c0fc80bb194a323c57a830501d612641bc8d630f86117c6d281bd1ada2bdc3028f351c86014457c8d150f5e19fc1b8829707b62c1c04b8e81055613ac7b08e2f04a6045471b83411c9634ac39a8e891d4602dc291810f1af60db403584f703160b6c16e80ed04b1025e583802b0c86014457c867f0f5e2a3404b838902da15844a98a2f031a08fa028ce430056004c0fc80bb194a323c57a830501d612641bc8d630f86117c6d281bd03fa2bdc03285d11c5e210412983c70dde1df43628b031d021d844b68b0709d601445838af70542087c559852d034901466bd81630e5638dc0288e891d7e3a8c29180b71ec22c1c4128b091e6a03143478385084e095c37882dd04b2106c189803f053a10d421f850907e23a5444b8e9d00ee3aca05dcc8f15ea34ac3ad4013829a323c1828ca515ea03ac24c837903320dcc285802b08be0b3c71783c701fe2bdc3028b0900be1b1474082ab00263afc5838aff09d63d847178e3707b23a041f58f13059a3c042e882b11af23cd40a88d2b0176345c37d80f90c91053657c87af0cfe0454583810f15fd004e5848013073a0652099cb0904060ff207fcaff01fe1ebc33f8b07029e32946478af5060a03ac24c8af70c0a34ac3ad84f5160e13ac3628e811c8600ac1bc819908be38bc37782530ec20dcc28582cf078e1df4420896d026638dc72587351d123afc0a6414f822a043a0a6cea30a4602dc5848f61160e209457f8f35018a1a3c1c2842705ba09641898e95053a1d141f88e9d0d120952099c5d11af2360c57f82b10d66358c395410f92da1bec4128ab3121616543b4407784720c3c03b40ff9c8600ac6528c8f15ea0c14075849906f2066422f81410ed6094c3628e810ec20dcc28582cf07b61df457c85d11a2e2bfc1588d7915ee181479a8ebf083e3d8469580bb1c72392c39a8e891d4602dc291868f05ba096414e84f7031503b675f829c8177358c274401586f2005422f409f89e613da049c68f1ec2160a045c72d1a561132015c02b161100b627a8d8280571b140158af9160e21043d78a2f0cfe04540768b0315ea0194275896d104a03e431185d915ee0a840168133021e0974244820f01fe0c8425483e9013e0f54174841b0c9e02ec0ef402d991e0c140158d15041a0de457a85d915ee18146528315032203b41508b0301122be433f87af022a2c1c07c8623145e052474a84eb1ec225b479a88411a560f4c1b9850b1d7e3a04032808b07160e741cf80e90c9e38bc289809307163a5458384eb1ec220944b68af91e6a1ebc517867f0292323c0328397029e00b4120814c805b0c141b98d15041a0de42858315032238bc2898d2b07a63afc58383d504b600b4118845d09e20c6a049c09306ba0fa4272895712a213c40a98b07104a2be422d82f3029e1a345568a99008a074a0a9c31b1d5208e419483f68117323c1828d15041a0de457a8af70c0a329418a819105422be433f87af022a2c1c07c86231d2a13ac7b0882512da210469583d306e6142c5178ebf0912083c07f808b06420fa41a7809d013e096c1188e2f09e2144c57b8f3507aa0ba4327831b024608e2045c08b056e0b940d1855d02a60d3a0efc4250a61074e0538486829f0194220887f0f59027e120850902d2216404f40ff888213740448266812710240d1402d95f21ebc1d0867b090e00b2015c5d101da3afc7408b03160e323c182837315ea01942758f6104a621044b688251e6a03fc6d2802b0006053c29c85091a560f5457b80eb0eb6077c04482e90e6e1cb40cf83790322142c39c851b01260e141ce85031d2a) (q (ReplayFast.packedGroup 6 0x144c28c82ab10820fa44ab89511d2a1b9475f8b0b1e06130c0ca822f0d0614d4038896d10820fa44ab895115fe2acc0ac8e95104a168c3728ebf15963cd40db82b9035e111c79686570d1e1294754892b004e00f4292845d01560384003407182a61e2c14c8525012a02b4257817d147628e403842f78e720652152c5a908c5054e4b6882515ee18146528da51a563cd4152875b1d12112c0a942e99e062c1474e823b0d1e0a5c32b8f070a7a18cc0db8eab057224b40d784670cbd0a9657f8ab31d2a0b4c23385a283671a3c15240278f8e1f3c4b68825004e0fa40d9892b00790ace56982b285cf0c3c00181d085cb1294155868f0a3e195c170824b05a10b6e0db82ac845706bc15c41a39d022c0c74a8027045e1a0c29a81b7014206bc2238f2d0cae1a3c252822b1d523a741a68e8903e2068a16bcd791b062bfc1588af70c0a32943598d6309050b4e1178e9d0d0608ec16940c9820e16a406442d38a6a1a3c38e401b960624542d1804f01ea006c16942d59e0e0a5a00dcb03011e0d4c00d42d380ca22241848209039a0d342f140938a3a1294341809285a306dc163cf2d055b0ab415c425f8a7a097a0b4c5a302d20b9c2d88312857b3c0c72182531c5e06e40838379044e11e42898519055614743418b050e6214d40db82b9035e111c79686570d1e12940ca82d71a561d9215ac65f035d0ace05082ad888e06ba152c343052d0a7625284070d1e3a2414dc723052f3c0c12485ef088e06bc15c8025804a14f4789414b8c66111c78385ee800f052c003428d9d3a111c3198f2d1e0e092213dce4304a61462137c6571a7a0a2434784a503a33aa4755819f06a20d240e840359c5e00d2136c6830d1e14d432b825f83f63cb415c8259888e076a12bc8e711d2167212ac2d10a6d093e1688f1e8497192c29b42498c963c7a11dcea31d7108be750852084573a8475c422986e61432005c00b0a19089e1b9850a83ff002c28541fb9ebe11420f3cf5f0a01076e7af82bc836f3d8422841b19ec214020d7cf61057902465668090823f1adc08f41a983f6076a09fc3d5027d04ce5ac813283270c7c57e415d870a05720c7c151088905ee2638192829b13140a6417988da2c0202ac2f700a905ae1b88151841a0c5208fc11f030625f40db4143994a34540838af9191e0b0c25b410d95fe05bc0cf8751098103d657b812900ae013a079c17b0bc503867548eab08ba24ac11340c985661cda061ce2f02a102ee3af8e88816f34ac3b240ad86320e1c44540a38ae603d204acaff156614940a1407195fe1b9428b406f88820e3c22d822e8027004c57b85d880b7133c25540359c6e05aa009cb09045200d406182a1160e13ac58580890026016c1fa844100be1374179845b087a03a417182c5039a0bb404785cb083206b40d480f30bb9004e01a80c3160e13ac58585bd1b4a02247b0807107d60a845ca8d2b0ba23afc72182530b9625b43628841104a323c7408f35060a34cc39b806f1af611e421887390a320aac78985d90bb619243ad820502c603b404a82410aca0a2c28483f10026115c0c18897111e18b4208804101761a040e6840705c607241638e89021a03240568f01092a0cf204ac03501862c1c2758b0b0b7a369403785d11a562e542e58c8f060a34cc39b85d90eb6058c0388649040a21042ef85e10aba188c65285db01123c4c3628e81104a25b47b082a10c0a3afc15a8439033e02dc68b8a2f0ac2167c0c7817902fa019413c815b06320df405580e90392079c0f281b1035e06ac44b89cd040e0d1c20c841b0a82153442a809501461324262863f06ea128425183fb01c2126a05bce4304a60c142e88d2b1a661cdc2188519055611e439c80ed0a3e35ec79a82d51c72101c7448ea3016e1a3c170848b03fe0a72114c6c5160508562ec85db0d6d05ae2038e8880df2c1c41285df09d62c2c038803501860a843728ab30bb2176c2f086490aba01bc34584e3096a0e343c28a0704820fbc09b80ab00ca004c2968183065608ac11484c9098a08542a681e503c20d94250812d09220dda061c0c315ee1762061c0c315fe05ac01a8b0900be08ec7898aff056234ac0058d790a1a2e542e58c8f060a00d42e88d330e6e0de40cc816b01862c1c0388e2f0a262c241f586c51d02107c75f8da504921ce468b83c707a60aac3968767068238dc2ec8d171e6a3d8474085d1047e1d7c7448ea3016e0324291868f1e020b8424583850662049414e83010082067c7598e951d3908ee267823b04da0bd409940c384962e542e58c8f060a00d42e88d2b1a661cdc1bc81990d8a3a0457f841f04a6390c0b582b11af23afc0618b07161201c42678da5017e1ce428c82ab0492345c1e9872d0ece03b405d84071d123a8c05b85230d1e0b840c58ca50bb1092e57b85d88317323c18285d11a5634cc39b837903321ce47408d1707a61cb43b380ed15fe0ac46bc80bb080e3a2475180b70d1e3cd43028f6104a6075c0c5829d09163c4a124c6fb0c91075e6478e430519030e2e58aff108225b437280c3160e01c418c842f0c9201bc3458785022504564ac8476818b3d8475f86c51d02031474a8574815725b4420829a806b092c57c8b0700e200d43568648806b2be458480ab03ae2bfc3d7867f022a2c1c0388623006a0924324424b95ee1762124c0630882) (ReplayFast.packedGroup 6 0x3c0c039819f1e260312013c09d05f900366bc8aff0c0a2c2c5828385160612547408f03033e073425282cb0d1e00341258d15036e1de4050875f035e3a24146401d80262c1456982cd15962b1457f8ab30dca018c22087af0bb61e643c6814501aa1734128811307961d540f4400195fe2c1c3728af7000e2c2465280131d7e1ebc00e8225053205e43568f35172a177c3248031000220847178da515fe2acc0d0802b0c0a06e46958463054e323c04587671c6e3a041bc81990e720d040e183c705562c142338b0b070a2c0c24a8095004e0c9435d8865097e05fc046800c804f345400a401d960e2bfc559801d104a176c07a401d95fe2c245858b0715662bdc00380630882004c5828b03092a01cc0e685e3069a056200dc0191d1214442798d630e550066374868f049606dc05081af088e3cb41248f070c663a5474e40159e062bfc7178d2b1af2068c789400f95a63cd4156400796122c2c57b8b03000e003c190896d06ba0a847898b07104a32940098b05070a3afc78185cb1082323c1f48015002e007c0108207011e1be40938067003202640938b03011e19ac00b8e2f037218140648379044e094c4208e95054225b44128e4316163a045698f350912083c0ac83530182358c10982170f8602b46bd85130986225428c819508660b9200cc5db079e047c0c180f10482019402e8045063202ac17188570cf205d403880bc802b2c2c5848af7160e20944b6800710820fa47178ca50372181400985cb191e03241bc822704a63a541508f131c863afc7408f03172a176c79a8015003a0a24094805701ea0d945598d7b08f2144c28c82ab0032133c6d28739032a006c420896d104a272c4e389d311161a8c429817680373c9c1698e89080e38dc695806a803332940dc8c8f01920de44208af7054225b44128b0b160a0e1458184951d02009c244801b043a34542a681d8802b21045ca8b0700262c145858b09000e2bdc1508f35104a25b465286050b96323c06482531d2a3c4c72181b91d7e3a047818731003200542678da501ee1464155851d0d0614d40db802901410056583896d000e2bdc1508b0916162c0c420801900262c1439887af1e6a176c65286050b96323c06482531d2a0d74789882503720e1475f84951d023c0c0e98e2f002a01ec02d81f902f61e4c0dd82771a2a097431f85a302b2054402780fb057a019412182a9015501ee74a88251c8632940dc8af70c0a369407b8519055614743418535036e00a415c40718daa056a033caf7054207f42a8864f00ba060a014c1af088e3cb432b868f094a065439c847901662acc2d1802a8037390c1298ca50372089c7178da5058214641558c8f02a2064400d401586f2089c1298e95104a390c5858e8116063c0c0e68245041205c405683090b462acc244847908d2005428980ed0ed638dc13d84a50efa101c347851d1d120b8414d40278bb609dc027401b9c5e3c0c6d28739032a08bc341801b1c6e101c74482e91d3a3aa411d81b2803736940874019904a067c11c8171112a02b2007caf7001e049c0098b0516062c2c24a8b09000e2104150896d160e209400c82c90bb6060c02e8551050a0e5c1ae801a80332c0c0078b0b00262c1424a896d00ce0d72007ce2f1d02390c1298b091616001c0098b05160612541c282b7099e1d642e58c8f01ee14641558ca503722bdc30280c906f2369426284c91e262c1c75f8f031d2a3cd40078421084e3454161815103221ce40ca80191e4a1cc40cd8057010602c406e8070803308bc3418da51d022c0c16985351d1206dc20380a11c6e06bc22484471a563cb4137818e801f004c5818b09160e001c57b8b05161612541c28f351d023c4c00782c9067a0eec2c880b101ba0734176805700e1003e0098b031612001c57b82a1160a2c2c24a83850eb2022415b84c91e6a3a547178e811c86094c26785cb191e03dc28c82ab194a18140648da5098a3c4c75f8f030bb6003c57b8013160a2c0c585849516120e140038b0701123cd42e58f131d02009c165832f06662104150896d104a004c2ed807b039a0bb42ab80f103b2006435a40279616004c582838515ee0eec2c880b101ba0734176805700e1003e754833d0bc614740f8868301661ce40ca84a50d1e195c29e81b7014206bc2238f2d0bde3c9479383f90e623c1c1d483ff0336015c319800f06ca098474e81c9004e3a246bd84071c6e050c02080b50051020e1d1833c80f705c40ec808300f502ce0dc837901160642038c1f11d2a38bc72182531616004c5828385056e133c3ac85cb191e03dc28c82ab194a06e457b860501920de46d284c905423afc7818d2b0eb6112c0c88739032a176c1b282610166009c1b3816306d238dc15d840706aa3a24496846705a5009e11182330509001e5838aff16123a541588ca5037235e41148f131c862bdc3028ebf1d02004c78182530b96323c0648379033238bc28985190556001c335851d0d0634ac3ad844b05ae077c0768e37094a101c3478e890cae3a7429e86331e0e17bc0d88f3505660a5a003ce4304a632940dc8af70c0a03241bc819915fe0ac46bc82291c5e144c28c82ab1d7e2c2c0098f03160a001c56984cf1b4a0bdc0a9400780262c14412896d15fe2acc2d184671c86094c65281b915ee1814064837903320ac46bc82291c5e)))) (q (q (ReplayFast.packedGroup 6 0x2c0c24a8af9004200640ab82e280372b4c2b6401996062c1416580f2800b17645838019159a002400240198002345c31b8ca5020e0de457b860500262c145818af910822c2479a8b07104a25b472185d11d023c0c5858019029a016c1508ebf1b4a3a5412985cb1ac6323c1618d6d0f860f440de873901da1dac1ed877d045e1a0c00e8ad30992006c18c888b0a12019469583d7087200440f281d11e2638e427b84a5070613e43478e8909fa195c74e853d0c6600ea00ecb0b160a2c240a684271e6a209478181d30626106c1e08e2f07e2222c21f828b007e38dc44b80770539006600e8b0b1d7e2c1c57f82b10002345c31b8ca5020e0de40cc8d7900262c141138af70c0a2be458484271e6a20944b68e430ba23a045628acb15a6210420d85cb0a12323c161815109860b5c167827b01da34ac155823f1c72392c3238e8915a62bfc15886e51af23c0c129809511261e343e38da50102075c28f86e9003100765858ebf160e2bfc55986e50002345c31b8ca5020e0de40cc8b0915f2004c5828af70c0a04942138f35104a25b472185d11d023c0c789801d0b963a040008d170c6e329408383790332089c57b8605191e05440ef82cf04f60aac16182d701da3afc57f82b11af22be458385d100263c0c5828897112a01046958433047e38e42038e891d2a0b4a00ece59111614242e58d2b0626043464782c3031e133c0a882d709ae369407684b30a3e1a0c0c5401b9e6a225c44a8041086608e4252868f049606dc05081af088e3cb41248f070c6600d474e401989f61a0c0d940158942178a007c01f00420f3a000c001159a2c1c00480058bbe001417c400d8cd600aa000c0010bb1001e41280d080032bdc00380010542085400a8013160a2c0c58584951612001c2208af700c600041508385056e133c006821b04b608c4142400d9b4a13142648089001a3a5465281b91d7e3a047818d2b08b201cc17981a51e26116c3d28f3500de106468a8e2f0842041c0a782c105ce11e439c83c705561474341800f058a0bb40f881cd02c607b41a084a50d1e195c29e81b7014206bc2238f2d07920d7c08e85dc802b2c2c581832100262c145848af7000e0004044800d1d2a0a840318441160e32940dc8605070a3afc7408f031a5611640398f1305c6116c327850312da014c68a8e2f033e1cc408385cb06f2323c11381510322144c79a848d1b4a1ce41e382ab0a3a1a0c29a81b7014206bc2238f2d0cae1a3c2528341028600bc6bd802b104a2acc2d1400f88b62c0c582864f039200dc0298045039a0b2c2f180b106960d141da85f502be07bc05e400d870a1374048400192da2bfc1588b0715661b946bc8ca503722bdc3028b0b00262c1475f8b03092a1ebc7408f030002005c00f80210cd6023c093800d001e089414c8179054e369427380bf0d5a34ac2ef8c8f0062192479a80c90eb6059c1e788211c5e0de42258d150332077c21d83c7068238dc155851f0d060cdc1e6809d06a6030419c824702fe13846b182a313920db479384f301760062007cb0b1612001c0008af7024e081c010801f002e018c5838b03002a0c8400783be802b2bfc0008b0b1612001c57b8127040e008400f801700c62c1c0098b05070a2c0c24a801505ea0b2416f833d06a60f3200acaf705e6003e57f8ab30dca2bdc3d785df0bba1ae4336804f013a206c41080d7039e158432486dd040a19cc21e8084801b000457f82b1194a06e46bc8229160e2c24003844115ee18145858013160a3afc7408ad3059a0ec47178d15109a041c1bc81990a26003414c8da51a561ce41e383e905562564647815108760d0471b8e95001e3c4a006cb0b00262c145848385000e38bc57f82b1194a06e46bc822915a60b3468a810706f20664289844107620bd4426841b07ce000457b8b070c0a3afc740800d07d225444ac801d191e36940a884c31a561d9c1e38f13068238dc1558e95001f3cd4569866b040e3c0c11784a50d061a3c14b86571e0e14f431981b71d3a003c7448f2d0a220dac366823e801b008400f801715ee12f4221400195fe0ac45838ab30dca35e457b800700c62c242208ca5037218145858013160a3afc3d78e8116063c0c000832306423a5425d802b08ce2e542ef85cb191e03241bc8199004e089414c852502f2369404580bf0ac234ac39c87671e6a20843ad83db1c5e0aac1a08e37045e1a0c006800308ba006a006cf031d2a08bc3418d2b0c0a2c2c5828385160600343dc87a306fe109c68a8014804f32940dc8af70c0a00047408b09160e001c5858b0306463a541908aff1566018c22084bb0056004c5828467172a172c64780c906f206642ee86e51d7e3c0c01484cf1b4a022c05f87390ece34ac03982f307b60aac79a8e2f068238dc1178683001a000c07a81231036009a014c0011d022c24583800716162c0c191832115fe2acc57b8063088212ec0158013160a119c2ee86e5070a00a40bd81450f16094404e83c3023604b409583610766106c0e983b1088608842fa819b060e0bfc06a820f0196029417640299af2329457b81b90c0a172c64780c906f206645858aff0562130c0098b050bba2acc0318441070a369404587671e6a0b342218d15040a00a4324882101e900a67178e3707b22bfc1588ca5037235e4114810706f2066428983c70556) (ReplayFast.packedGroup 6 0x7e457f8b590c8628bc33f8afb07be11040998b0700c22acc028804715ee165c09f80d70dba073c06680a2808f2bec030844108e6129c32980d3076e060402680468093020c02182010406116c5ac8afb08820214074806100922bdc14c865305e606b420b40858086020c57d8b590402080c22d810280932bd42df404395ea010c58085ca80872bd44ac804300c60e52021c091010a2bec57b8441010611cc036829900ae0ec4024804300b5024e585898b0b9d02465858afd160a29f40418643160e262c5528316811f174423a401d9d020072046cb0b1552018c11a804081072bd404185ca81172c1c1de81d51472061a041caf501062bec4ac85c10b0e018c1ca40898b920be2042caf50b7d020e57a8af70b7d013e34782dd009e0fac0124081961629f40f9407d95ea172a03dc10515fd0076037801c80f313cc03bc4f700e500763418e89003a01d6038868e80e713ec205407189b208ea037ce95045d01ae5838a070a09004e27d868f0a3e0b7429a801280cf0ef41b640638d3e03ba02bcb090882015a02fc219044d017609887030735015e22d83b0803f007c3358056803f3c0c34786570d062c14136801f0276119a02acf131e0603fc11780930d06015202dc30d0616046202acf13160e3aa4335829f0b560ba2017cf07049e015401781b71e2a0ae41f582b4803b2c1c789801c80af1a3c781851f0c660afc0124055849614f41f58f14804b3c0c783824f0bde111c0ed80250909014e74a822f1d3a08ec136404f8d1e0b7412a86e703f63cb412c8484808b2c2c249404196162aa4350403f96162aa4229403b820e1054106403987a610543b24037860a10540dc403583b61212019c29502d9007e29e825f03f63c9479382b90806007c0ed4031960207d4131402f8a3e18cc3418f070a7a3c6479782da80472acc011402b89b60632014c2a50419009e6bd847903d61032001c00300022c240138aff160e001a013cb0103f21b82010c1b10455007632b83eb0039000e58380210006000457b83e315f22c0414c80c716120c0c26785870882080c133838507d900860008b010042133c5844023904a25b41354021960e00045808af7018e0a6400183e315f220945848587049a0e44321827f15fe006c55983ed070a25b4420816880371d443874013836e18cc00d400380022bdc5808299018e2c2418184cf0b0e080c001847d051e2c240018b07007200045808af70532031c267839115fe2a9c65283e31a2a041c2c381971d0206e41bc848108be03b4232847d08fe07141ed82ab056235e4126827f1ac62be43028da71d2a0424265800912da209411781cb062219cc345810b1e6a34ac03e83e70eca0ebc0108e2f109a323c12981491c6e3afc1b5802b0052101c2528e890d1e3a7416e801304aa3c2412785ef038e0b62001cb0900022c04267800315ee031c2c3820305320c0c22d8441049a159c099846108f600dc02a80df01b6039419d833f0cda129c05787a8800732940008af707c634540838b091602031c2678587032e3a040dc83790902117c07681c507b60aac74a822f160e209414c896d004e2c141c288411e060e4479a8e2f1c6e101c7448e9d04760afc001814707e23afc01580308007009c7818ca500022bdc1f18d15020e2c2458080c7099e161c0cb8e8103720de4240845f01da07141ed82ab1d2a08bc14c8b05160e38bc71b84071d123a7411d82bf070a074c79a88251606210424a8391049a2be40178ea91d5619ac011802b125a0d3421f813900060bc405581cd02fe019403c40318d1e18cc00c402f8eda006475f863280572bfc559800116022bdc14c80c7047203d2013cb07104a00045808af70532031c584824d04fe0f8c57c8a2f099e161c4b6867f1082052401382531e6a329468a8107032e3a040dc83790902117c07681c507b60aac74a822f07222bfc1f582b11af2190c6b186051b4e38bc75f8e37080e3a2474e823b00261a3c16e8255036e12140d784471e5a093c7838f091e0234ac0148c8f12b215a421689b5084500a67178e951c860db401984f3051213dc11c86f6804f345465280b680473aa4755834906a21682010c0e701c607041d6401d8a6a0b4200dc6e7058d006678182d480273a04581863300ea3aa4755866b09f20d3425684f680031b1400040058e761cf4485400180262c140008b0902ba0e1427f40018bb200740008af900262c140028b0715ee2c24213805f0036006457b82a1042900660108019161601a44cc899b0c910086002800115f22c240098b05024a007404d8af708820a8403187b302ea116c198401f82de052a00ec5d900022bfc58386e515f2004c5828005003a2c242b680230da6266c4cc8648803b00040028af715f2004c5828b0b1612109c02f801b00323cd42b684c9003a1774581800115f22bdc00b8b0b00262c142e5812503120d6475f8f03160e2bfc55986e5088204347408d170c6e3294083837903321814647815103be35e41588229059e0b0c16b83db055638bc1a0851f0d0638dc0a680630ba234ac11f875f1d121ba43478f130cae14f40db80a1035e111c79683c9052207841df401d961200140098b0500022be4585842715ee017c00c833105ea04941768441160612540318b0715fe2acc0e6854d02ae010432782ff0242027409f4019960a)) (q (ReplayFast.packedGroup 6 0x3c9c2008a150065006e138827f00062c2c108884101022a9c584817b0dd629fc00d869d12a6136c01584710f822b1c18481a71456095c2ce854f06de08dc0bf843f02be163410580b880571bac53f802a80bf116c0ee405d94fa024a02dc5c501110156585896d001202a40b082f880a725b4054809d00b5013e1298e431d7e00ec347857b009e00a2021cb090dde05942f28253004d00fe2f286ef004d00ae2d6802a805f254c1ca4027804e1a0c2c58075005d00d672184490bca00d2017c657049600ba01ac2530b1500be017803f006900a678986e70a7a00a415c81db005e010c2e3866f1e05014614381fe809b10741c04023894a01c414f804c8043358c02f4013860a004c1bc80210b52008a027c6af0e490136740858a805b004c01640279d2a009a024cb0b022e0172023cafb0372149a021cf2f0f2900fe79681e6805f3cb43ca40299e6a07ea013c405045d0096155822e804705440c840218e5a064200bc56d0045003e00b800e803b009c57f401b80362bf200ccb0b14fe1bac01f401381922bea008caf50b963cd457e8083160200440fc8aff00261d4409d8139005e094c7218da71c5e32341828d6300be0b0428c821903321ce4377877d056235e45ac864315ea2bec6958029032e38dc06180ff004238bc0178e431b4e2bf40418b01002207e464683051ac608640cc87390dde2bec6958029032e030c71b80ff16123cd4009813b0272094c02f82c10a321df457f8b590c862bd4583868915660dac06b85951d7e006457f8ab300f6123c300806b003a26ac7804019960a0e14213831300323a5402a402195f234543de85d50cf2006c1e984291d021cac0378e8909e601c427b8b0706d63afc420868f00e60b7412a8f130dce3cb4223802114aa197200cc00906f5004e01780130612004400c8b09070a020c5808b5915ea21044b6802315f211540a38393160d008e4b6884106122c24213841b0482222c4128b0680272c04041801115fa07e457f8af50ae6163c0098af90a5e1ef44ac896d160e12c44128ab302e6245a009c0111602020c0fc8aff0026008c583401395ea020c3218afd005e00445808b5903f20064012813d03aa04dc22e8aff0b1e1d4c10382531c86369c7178c8d060a358c02f82c10a3208640cc87390dde1df41588e81032a2c044b68b09070a2d64213841b1d7e17ec4268f3503f235e457f8d631b4e190c1828afb1a5600a45838f13032e209455985590186159426f850f1d120eac28a8071089a120c0f184f30e6213dc009402592b22bfc5548395034229542e0804680332c04041801115fa07e43218af5160a00644208024803321047408019009a00bc6d38afd01062c0400881f9191a0c146b1821903321ce40ca8f3515ea2c1478082531c8638bc02f82c10a321bbc3be830916b206fc0a080c31d7e0072012c95f15fe0bac0214019809a00bc1298e431b4e38bc64683051602020c0088d6300be0b0428c8afd03f208640cc87390dde1df457a8b05032a3c0457f82b11af22d643218137009211743de8af91a2e05040618e89003213dc01284f280333cd475f8018804b3234012401980e21a3c03782bf09f601cc00c404d960a00bc041801108fa2c0457e81f915ea2d64321804f10820132027caff155201240d0827f044a09342e0404d92b225b408a82eb074d01262b9862a808f17fc080402595f634ac047401195ea0044031801f92b20e52008c01116162bd457e80830c8617142e4865b0a562c1a008c0830c862bf4017884115ea256458585c5160e2a9400480471e060c4418e8f3516120e545618ac7104a16fc6528ebf1d02369c58082531c8632341828afb1a5600a46b183790f8606f439c8519032a0aac0378683003e004400f8e81005e094c7218c8d060a2bec695802906f22bd45858b090b7e2bdc6b18da7037a14641558b030f861ce40ca806f1ada2c044b6895910820a640678b07154a020c32185c500120c4418b83f315fa011c781831d1e6a0e545618ac7194a3afc2e88f13004a2bec14c882512da21040d581b5035203f40be85b304ea09e419540259a2e0f4c1e880c31d1201c4029804f0e9601cc1de80ea80232be468a852f07320f4c1de816b0892030c74480710d1e009403984f7002218440aa828307c213cc032824109da120a00fcebf0106190c57e802f10822bd44ac8b0b0b8a2c1c5528009008e3c0c74082531c8632341828afb1a5600a41bc8b090b7e358c6d381bd0a320aac3e18739032a01bc3418d6d06220c7479a839515862b1c6528b0115fe35e43b382b101863a24038868f004a01cc27b84f300922bf457f82b11b4e00bc7408af516162c242df8afb1ac632341828d2b005235b43b380c31d123afc041864312b217145838aa50012011c5808f351e06094c7218379037a146415587c30e720654037868300e21a3c012807309ee13cc6bc8311063a0e545618ac7104a32942e8872b1e26113400f813d0115012657c8d150a5e0e640334047961629f42a48316803f01c4740802f04a6390c6d38e2f191a0c1411482c10a320aac0378f0316022bd4029801f06d613ec07c809e808715dc546855f05dd00be0218b08803300bc00c404380862c0403e40438086020c5ac82030402116c0248047160a0e142b38afa808f2bf457a8af90f7a020c100820308b6) (q (ReplayFast.packedGroup 5 0x369c16082530a3225dc420811105262a94003882500123c0c69580470c5e1ce400d8e81032a3a54084819d004a0dac1888683063a006413985d1019e3c4c4a88043007a025c0b1401b96162a9436d85d3062100660dc8d63043234ac023862f0e7206547218e2f0dde35ec2bd8ebf00420b04129851916122be468a876500663c4c01a85e500e2009c347802b00ee00a2007cb09000a00040068af70006003c26a80158bae174c17c400f96121104007401380062c2c553800515ee165c1a7400f8c420ec40fa81f708b500360028af715fe165c0018b0b154e0d3a005cb0b154e0abc2e9807f062100160058005160a2c1c003c003161629f4584800d0d9208f2002cb0700162c2406380010532001430c81f703ea181c26a8003161609cc30b85d11ac6369c17d803b00d23c0c740805f12da390c585899b13323afc1398d2b00a20a1c0638b091c5e00dc1298841003e15bc16084630a32323c36f800f1e261f0c3ad87310e7201340ca803e800b2c1c002800300a90016583800b1612000c58586c9001a3c0c001800b16122c2c3648009154a004c00180011b4e0a640058b0909aa2c2c13480c7006200146958f1303ee015c53f8e811d2a0424003401388e20c441a78160801b017458540079ac6014471782c104a6390c28c828715f2345431b801d0e7206540128d7b1d7e00cc34185e50086008c23386f90019001600580c700022c2426a8031053209a40fb8057104a000c5858009108225b4268827f0d922b1c57c8211043e006c05681d91122224c0098a77045a029c2178891112a132c0848007000a0c2425c82a90bd604bc14083570cb1004e44a827f161601642d68185062215ac184400b960e34ac57f82b11af2002c0008da71c5e0b04584803900062c2c3758607011a2c1426a80191d0201041f98f03008a2aa406382990c32021c75f84c7099a09cc30280491332016c2b78c8f0dbe32943ad8013005a1ce435783c70682036402780c705322c2422084a708e60bcc198806d08b6012c00a86b8809f390c4b682531082179400787311e26009a01cc00315fe014c57f80030072013c5834053960a0204583404f9616132c00482f880732c2426a8b070002369c6958d63050e066439c84d115fe0ac46bc800b1c5e0b040298e4304a6146474a8d1515f2000c58580810212001c00d8f03194a3a0408381950af6009435785e500460afc006ce2f1a2a2be401c800d009d014e57f82991612000c0638441160e2c2c5848055000e135402983b08073094c7178e430c6e118c2bd86af0bca162c75f80390d1e1cac03c802880772c2c3c84033807200ec0c9402b9e4a) (ReplayFast.packedGroup 3 0xafd0022000c580800115f5000e57d800516062c2400184d5005d000e583800316160014581800715fe0004310864312da14ac19681610011001e001800701022c1a004c0090621001e0018b0b0dd600145818a7f00820014581895300062c2c58286eb14fe2c240008aa904fa1f0442085dd001a2be4583800b15ee13442d68007026900360018b0b000a2c0c53f827d000209cc2fe801704ca125c583400792da16c4412831306120f944454005960e0034002800716090016001800515ee0054717800f000a2bdc0018b0b0b7e323c75f8ca303720034584800109aa358c10c86c9158e2b0c72180130042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000884a000000040000800000000000040044010000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000884a000000040000800000000000040044010000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000884a000000040000800000000000040044010000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 76, 86, 90, 102, 155, 174, 205, 207, 210, 215, 219, 234] 0x4000884a000000040000800000000000040044010000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
